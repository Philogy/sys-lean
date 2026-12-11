import Freigen.Ast.JoinPoints
import SysLean.Lang.Ast

open Freigen
open SysLean.Lang

namespace SysLean.Compiler.Zig

structure EmitState where
  nextVar : Nat := 0
  nextBlk : Nat := 0
  nextStruct : Nat := 0
  nextSum : Nat := 0
  rodata : Array ByteArray := #[]
  types : Array (Lang.language.Tp × String) := #[]
  typeDecls : Array String := #[]

abbrev EmitM := ExceptT String (StateM EmitState)

structure ScopeEnv where
  locals : List (String × Lang.language.Tp) := []
  closures : List String := []
  captured : List String := []
  structs : List (String × List String) := []
  paramProjs : List (String × List String) := []
  unpackedFns : List (String × Nat) := []

def ScopeEnv.ref (env : ScopeEnv) (v : String) : String :=
  if env.captured.contains v then s!"self.{v}" else v

def indent (n : Nat) : String :=
  "".pushn ' ' (n * 4)

def isNoreturn : Lang.language.Tp → Bool
  | .base .empty => true
  | .sum [] => true
  | _ => false

def isVoid : Lang.language.Tp → Bool
  | .struct [] => true
  | _ => false

def isUnpackedStructOp : (γ : Scope) → Lang.language.Op γ → Bool
  | .main, .free => true
  | .main, .store => true
  | .main, .read => true
  | .main, .write => true
  | .main, .openFile => true
  | _, _ => false

mutual
partial def tpToZig : Lang.language.Tp → EmitM String
  | .base .empty => return "rt.Empty"
  | .int n => return s!"u{n}"
  | .bool => return "bool"
  | .array _ => throw "zig: `Array` is not supported in SysLean"
  | .vec n a => return s!"[{n}]{← tpToZig a}"
  | .struct [] => return "void"
  | .struct [t] => tpToZig t
  | .struct ts => internStruct ts
  | .sum [] => return "rt.Empty"
  | .sum ts => internSum ts
  | .fn i o => return s!"*const fn ({← tpToZig i}) {← retTpToZig o}"

partial def retTpToZig (tp : Lang.language.Tp) : EmitM String :=
  if isNoreturn tp then return "noreturn" else tpToZig tp

partial def internStruct (ts : List Lang.language.Tp) : EmitM String := do
  let key : Lang.language.Tp := .struct ts
  let st ← get
  for (tp, name) in st.types do
    if tp == key then
      return name
  let fieldTps ← ts.mapM tpToZig
  let st ← get
  let idx := st.nextStruct
  let name := s!"S{idx}"
  let fields := fieldTps.zipIdx.map fun (t, i) => s!"_{i}: {t}"
  let decl := s!"const {name} = struct \{ " ++ ", ".intercalate fields ++ " };"
  set { st with
    nextStruct := idx + 1
    types := st.types.push (key, name)
    typeDecls := st.typeDecls.push decl }
  return name

partial def internSum (ts : List Lang.language.Tp) : EmitM String := do
  let key : Lang.language.Tp := .sum ts
  let st ← get
  for (tp, name) in st.types do
    if tp == key then
      return name
  let fieldTps ← ts.mapM tpToZig
  let st ← get
  let idx := st.nextSum
  let name := s!"U{idx}"
  let fields := fieldTps.zipIdx.map fun (t, i) => s!"_{i}: {t}"
  let decl := s!"const {name} = union(enum) \{ " ++ ", ".intercalate fields ++ " };"
  set { st with
    nextSum := idx + 1
    types := st.types.push (key, name)
    typeDecls := st.typeDecls.push decl }
  return name
end

mutual
def emitLit : (tp : Lang.language.Tp) → tp.Lit → EmitM String
  | .base _, v => nomatch v
  | .int _, v => return toString v.toNat
  | .bool, v => return if v then "true" else "false"
  | .array _, _ => throw "zig: `Array` literals are not supported in SysLean"
  | .vec _ a, xs => do
      let ys ← xs.toList.mapM (emitLit a)
      return ".{ " ++ ", ".intercalate ys ++ " }"
  | .struct [], _ => return "{}"
  | .struct [t], v => emitLit t v
  | .struct (t :: t' :: ts), v => do
      let name ← internStruct (t :: t' :: ts)
      let fields ← emitStructLitFields (t :: t' :: ts) v
      let inits := fields.zipIdx.map fun (val, i) => s!"._{i} = {val}"
      return s!"{name}\{ " ++ ", ".intercalate inits ++ " }"
  | .sum [], ⟨i, _⟩ => nomatch i
  | .sum (t :: ts), ⟨i, v⟩ => do
      let name ← internSum (t :: ts)
      let val ← emitSumLitAt (t :: ts) i v
      return s!"{name}\{ ._{i.val} = {val} }"
  | .fn _ _, r => return s!"f{show Nat from r}"

def emitStructLitFields :
    (ts : List Lang.language.Tp) → Ast.Tp.denoteStruct (fun _ => Empty) ts → EmitM (List String)
  | [], _ => return []
  | [t], v => return [← emitLit t v]
  | t :: t' :: ts, (v, vs) => return (← emitLit t v) :: (← emitStructLitFields (t' :: ts) vs)

def emitSumLitAt :
    (ts : List Lang.language.Tp) → (i : Fin ts.length) →
    Ast.Tp.denoteAt (fun _ => Empty) ts i → EmitM String
  | t :: _, ⟨0, _⟩, v => emitLit t v
  | _ :: ts, ⟨i + 1, h⟩, v => emitSumLitAt ts ⟨i, Nat.lt_of_succ_lt_succ h⟩ v
end

def hlistVars : HList (fun _ : Lang.language.Tp => String) ts → List String
  | .nil => []
  | .cons x xs => x :: hlistVars xs

mutual
def usesVar (unpackedFns : List String) (target : String) (ignoreRet : Bool := false)
    (ignoreUnpackedStructs : Bool := false) (depth : Nat := 0) :
    Ast.Expr Lang.language (fun _ => String) γ tp → Bool
  | .ret v => !ignoreRet && !isNoreturn tp && v == target
  | .lit _ _ k => usesVar unpackedFns target ignoreRet ignoreUnpackedStructs (depth + 1) (k "")
  | .builtin b args k =>
      let sentinel := s!"__chk_{depth}__"
      let isMultiStruct : Bool := match b with
        | .mkStruct (ts := _ :: _ :: _) => true
        | _ => false
      let selfLive :=
        if isMultiStruct then
          usesVar unpackedFns sentinel ignoreRet true (depth + 1) (k sentinel)
        else
          usesVar unpackedFns sentinel ignoreRet ignoreUnpackedStructs (depth + 1) (k sentinel)
      let argCheck :=
        if isMultiStruct then
          if ignoreUnpackedStructs then
            selfLive && (hlistVars args).contains target
          else
            let anyUse := usesVar unpackedFns sentinel ignoreRet false (depth + 1) (k sentinel)
            anyUse && (hlistVars args).contains target
        else
          selfLive && (hlistVars args).contains target
      argCheck || usesVar unpackedFns target ignoreRet ignoreUnpackedStructs (depth + 1) (k "")
  | .lam f k =>
      let sentinel := s!"__chk_{depth}__"
      let selfLive := usesVar unpackedFns sentinel ignoreRet false (depth + 1) (k sentinel)
      (selfLive && usesVar unpackedFns target false false (depth + 1) (f "")) ||
        usesVar unpackedFns target ignoreRet ignoreUnpackedStructs (depth + 1) (k "")
  | .app (out := o) f x k =>
      let xUsed :=
        if ignoreUnpackedStructs && unpackedFns.contains f then false
        else x == target
      let contUsed :=
        if isNoreturn o then false
        else usesVar unpackedFns target ignoreRet ignoreUnpackedStructs (depth + 1) (k "")
      f == target || xUsed || contUsed
  | .ite (out := o) c t e k =>
      let sentinel := s!"__chk_{depth}__"
      let used := usesVar unpackedFns sentinel ignoreRet false (depth + 1) (k sentinel)
      let branchDrop := isNoreturn o || (isVoid o && !used)
      let contUsed :=
        if isNoreturn o then false
        else usesVar unpackedFns target ignoreRet ignoreUnpackedStructs (depth + 1) (k "")
      c == target ||
        usesVar unpackedFns target branchDrop false (depth + 1) t ||
        usesVar unpackedFns target branchDrop false (depth + 1) e ||
        contUsed
  | .match (ts := ts) (out := o) s bs k =>
      match ts with
      | [] => s == target
      | _ :: _ =>
          let sentinel := s!"__chk_{depth}__"
          let used := usesVar unpackedFns sentinel ignoreRet false (depth + 1) (k sentinel)
          let branchDrop := isNoreturn o || (isVoid o && !used)
          let contUsed :=
            if isNoreturn o then false
            else usesVar unpackedFns target ignoreRet ignoreUnpackedStructs (depth + 1) (k "")
          s == target ||
            usesVarBranches unpackedFns target branchDrop (depth + 1) bs ||
            contUsed
  | .loop body init k =>
      init == target ||
        usesVar unpackedFns target false false (depth + 1) (body "") ||
        usesVar unpackedFns target ignoreRet ignoreUnpackedStructs (depth + 1) (k "")
  | .op (γ := γ) e inp _ k =>
      let o := (Lang.language.output γ e).val
      let inpUsed := match γ, e with
        | .main, .staticAlloc _ => false
        | _, _ =>
            if ignoreUnpackedStructs && isUnpackedStructOp γ e then false
            else inp == target
      let contUsed :=
        if isNoreturn o then false
        else usesVar unpackedFns target ignoreRet ignoreUnpackedStructs (depth + 1) (k "")
      inpUsed || contUsed

def usesVarBranches (unpackedFns : List String) (target : String) (branchDrop : Bool)
    (depth : Nat) :
    Ast.Branches Lang.language (fun _ => String) γ out ts → Bool
  | .nil => false
  | .cons b bs =>
      usesVar unpackedFns target branchDrop false depth (b "") ||
        usesVarBranches unpackedFns target branchDrop depth bs
end

mutual
def usesParamWhole (unpackedFns : List String) (param : String) (depth : Nat := 0) :
    Ast.Expr Lang.language (fun _ => String) γ tp → Bool
  | .ret v => !isNoreturn tp && v == param
  | .lit _ _ k => usesParamWhole unpackedFns param (depth + 1) (k "")
  | .builtin b args k =>
      let argUsed := match b, hlistVars args with
        | .proj _, [s] => if s == param then false else (hlistVars args).contains param
        | _, vs => vs.contains param
      argUsed || usesParamWhole unpackedFns param (depth + 1) (k "")
  | .lam f k =>
      usesVar unpackedFns param false false (depth + 1) (f "") ||
        usesParamWhole unpackedFns param (depth + 1) (k "")
  | .app (out := o) f x k =>
      f == param || x == param ||
        (!isNoreturn o && usesParamWhole unpackedFns param (depth + 1) (k ""))
  | .ite (out := o) c t e k =>
      c == param ||
        usesParamWhole unpackedFns param (depth + 1) t ||
        usesParamWhole unpackedFns param (depth + 1) e ||
        (!isNoreturn o && usesParamWhole unpackedFns param (depth + 1) (k ""))
  | .match (ts := ts) (out := o) s bs k =>
      match ts with
      | [] => s == param
      | _ :: _ =>
          s == param ||
            usesParamWholeBranches unpackedFns param (depth + 1) bs ||
            (!isNoreturn o && usesParamWhole unpackedFns param (depth + 1) (k ""))
  | .loop body init k =>
      init == param ||
        usesParamWhole unpackedFns param (depth + 1) (body "") ||
        usesParamWhole unpackedFns param (depth + 1) (k "")
  | .op (γ := γ) e inp _ k =>
      let o := (Lang.language.output γ e).val
      let inpUsed := match γ, e with
        | .main, .staticAlloc _ => false
        | _, _ => inp == param
      inpUsed || (!isNoreturn o && usesParamWhole unpackedFns param (depth + 1) (k ""))

def usesParamWholeBranches (unpackedFns : List String) (param : String) (depth : Nat) :
    Ast.Branches Lang.language (fun _ => String) γ out ts → Bool
  | .nil => false
  | .cons b bs =>
      usesParamWhole unpackedFns param depth (b "") ||
        usesParamWholeBranches unpackedFns param depth bs
end

mutual
def usesParamField (unpackedFns : List String) (param : String) (idx : Nat)
    (ignoreRet : Bool := false) (depth : Nat := 0) :
    Ast.Expr Lang.language (fun _ => String) γ tp → Bool
  | .ret _ => false
  | .lit _ _ k => usesParamField unpackedFns param idx ignoreRet (depth + 1) (k "")
  | .builtin b args k =>
      let hit := match b, hlistVars args with
        | .proj i, [s] =>
            if s == param && i.val == idx then
              let sentinel := s!"__pf_{depth}__"
              usesVar unpackedFns sentinel ignoreRet false (depth + 1) (k sentinel)
            else
              false
        | _, _ => false
      hit || usesParamField unpackedFns param idx ignoreRet (depth + 1) (k "")
  | .lam f k =>
      let sentinel := s!"__chk_{depth}__"
      let selfLive := usesVar unpackedFns sentinel ignoreRet false (depth + 1) (k sentinel)
      (selfLive && usesParamField unpackedFns param idx false (depth + 1) (f "")) ||
        usesParamField unpackedFns param idx ignoreRet (depth + 1) (k "")
  | .app (out := o) _ _ k =>
      !isNoreturn o && usesParamField unpackedFns param idx ignoreRet (depth + 1) (k "")
  | .ite (out := o) _ t e k =>
      let sentinel := s!"__chk_{depth}__"
      let used := usesVar unpackedFns sentinel ignoreRet false (depth + 1) (k sentinel)
      let branchDrop := isNoreturn o || (isVoid o && !used)
      usesParamField unpackedFns param idx branchDrop (depth + 1) t ||
        usesParamField unpackedFns param idx branchDrop (depth + 1) e ||
        (!isNoreturn o && usesParamField unpackedFns param idx ignoreRet (depth + 1) (k ""))
  | .match (ts := ts) (out := o) _ bs k =>
      match ts with
      | [] => false
      | _ :: _ =>
          let sentinel := s!"__chk_{depth}__"
          let used := usesVar unpackedFns sentinel ignoreRet false (depth + 1) (k sentinel)
          let branchDrop := isNoreturn o || (isVoid o && !used)
          usesParamFieldBranches unpackedFns param idx branchDrop (depth + 1) bs ||
            (!isNoreturn o && usesParamField unpackedFns param idx ignoreRet (depth + 1) (k ""))
  | .loop body _ k =>
      usesParamField unpackedFns param idx false (depth + 1) (body "") ||
        usesParamField unpackedFns param idx ignoreRet (depth + 1) (k "")
  | .op (γ := γ) e _ _ k =>
      let o := (Lang.language.output γ e).val
      !isNoreturn o && usesParamField unpackedFns param idx ignoreRet (depth + 1) (k "")

def usesParamFieldBranches (unpackedFns : List String) (param : String) (idx : Nat)
    (branchDrop : Bool) (depth : Nat) :
    Ast.Branches Lang.language (fun _ => String) γ out ts → Bool
  | .nil => false
  | .cons b bs =>
      usesParamField unpackedFns param idx branchDrop depth (b "") ||
        usesParamFieldBranches unpackedFns param idx branchDrop depth bs
end

mutual
def fnEscapesExpr (f : String) (depth : Nat := 0) :
    Ast.Expr Lang.language (fun _ => String) γ tp → Bool
  | .ret v => v == f
  | .lit _ _ k => fnEscapesExpr f (depth + 1) (k "")
  | .builtin _ args k =>
      (hlistVars args).contains f || fnEscapesExpr f (depth + 1) (k "")
  | .lam body k =>
      fnEscapesExpr f (depth + 1) (body "") || fnEscapesExpr f (depth + 1) (k "")
  | .app _ arg k =>
      arg == f || fnEscapesExpr f (depth + 1) (k "")
  | .ite c t e k =>
      c == f || fnEscapesExpr f (depth + 1) t || fnEscapesExpr f (depth + 1) e ||
        fnEscapesExpr f (depth + 1) (k "")
  | .match s bs k =>
      s == f || fnEscapesBranches f (depth + 1) bs || fnEscapesExpr f (depth + 1) (k "")
  | .loop body init k =>
      init == f || fnEscapesExpr f (depth + 1) (body "") || fnEscapesExpr f (depth + 1) (k "")
  | .op _ inp _ k =>
      inp == f || fnEscapesExpr f (depth + 1) (k "")

def fnEscapesBranches (f : String) (depth : Nat) :
    Ast.Branches Lang.language (fun _ => String) γ out ts → Bool
  | .nil => false
  | .cons b bs => fnEscapesExpr f depth (b "") || fnEscapesBranches f depth bs
end

def fnEscapesProgram (f : String) :
    Ast.Program Lang.language γ iT oT (fun _ => String) → Bool
  | .define body k => fnEscapesExpr f 0 (body "" "") || fnEscapesProgram f (k "")
  | .main body => fnEscapesExpr f 0 (body "")

def emitBuiltin {inp : List Lang.language.Tp} {out : Lang.language.Tp}
    (b : Ast.Builtin Lang.language inp out) (args : List String) : EmitM String :=
  match b, args with
  | .bv .add _, [a, b] => return s!"{a} +% {b}"
  | .bv .sub _, [a, b] => return s!"{a} -% {b}"
  | .bv .mul _, [a, b] => return s!"{a} *% {b}"
  | .bv .udiv n, [a, b] => return s!"rt.bvUDiv({n}, {a}, {b})"
  | .bv .umod n, [a, b] => return s!"rt.bvUMod({n}, {a}, {b})"
  | .bv .sdiv n, [a, b] => return s!"rt.bvSDiv({n}, {a}, {b})"
  | .bv .srem n, [a, b] => return s!"rt.bvSRem({n}, {a}, {b})"
  | .bv .smod n, [a, b] => return s!"rt.bvSMod({n}, {a}, {b})"
  | .bv .shl n, [a, b] => return s!"rt.bvShl({n}, {a}, {b})"
  | .bv .ushr n, [a, b] => return s!"rt.bvUShr({n}, {a}, {b})"
  | .bv .sshr n, [a, b] => return s!"rt.bvSShr({n}, {a}, {b})"
  | .bneg _, [a] => return s!"0 -% {a}"
  | .ule _, [a, b] => return s!"{a} <= {b}"
  | .sle n, [a, b] => return s!"rt.bvSLe({n}, {a}, {b})"
  | .arith .uAdd _, [a, b] => return s!"{a} + {b}"
  | .arith .uSub _, [a, b] => return s!"{a} - {b}"
  | .arith .uMul _, [a, b] => return s!"{a} * {b}"
  | .arith .uDiv _, [a, b] => return s!"{a} / {b}"
  | .arith .uRem _, [a, b] => return s!"{a} % {b}"
  | .arith .sAdd n, [a, b] => return s!"@bitCast(@as(i{n}, @bitCast({a})) + @as(i{n}, @bitCast({b})))"
  | .arith .sSub n, [a, b] => return s!"@bitCast(@as(i{n}, @bitCast({a})) - @as(i{n}, @bitCast({b})))"
  | .arith .sMul n, [a, b] => return s!"@bitCast(@as(i{n}, @bitCast({a})) * @as(i{n}, @bitCast({b})))"
  | .arith .sDiv n, [a, b] => return s!"@bitCast(@divTrunc(@as(i{n}, @bitCast({a})), @as(i{n}, @bitCast({b}))))"
  | .arith .sRem n, [a, b] => return s!"@bitCast(@rem(@as(i{n}, @bitCast({a})), @as(i{n}, @bitCast({b}))))"
  | .arith .and _, [a, b] => return s!"{a} & {b}"
  | .arith .or _, [a, b] => return s!"{a} | {b}"
  | .arith .xor _, [a, b] => return s!"{a} ^ {b}"
  | .arith .shl _, [a, b] => return s!"{a} << @intCast({b})"
  | .arith .uShr _, [a, b] => return s!"{a} >> @intCast({b})"
  | .arith .sShr n, [a, b] => return s!"@bitCast(@as(i{n}, @bitCast({a})) >> @intCast({b}))"
  | .cmp .eq _, [a, b] => return s!"{a} == {b}"
  | .cmp .uLt _, [a, b] => return s!"{a} < {b}"
  | .cmp .sLt n, [a, b] => return s!"rt.bvSLt({n}, {a}, {b})"
  | .cast n m, [a] => return s!"rt.bvCast({n}, {m}, {a})"
  | .sext n m, [a] => return s!"rt.bvSExt({n}, {m}, {a})"
  | .bnot _, [a] => return s!"~{a}"
  | .not, [a] => return s!"!{a}"
  | .and, [a, b] => return s!"{a} and {b}"
  | .or, [a, b] => return s!"{a} or {b}"
  | .bEq, [a, b] => return s!"{a} == {b}"
  | .mkStruct (ts := []), [] => return "{}"
  | .mkStruct (ts := [_]), [a] => return a
  | .mkStruct (ts := ts), args => do
      let name ← internStruct ts
      let inits := args.zipIdx.map fun (a, i) => s!"._{i} = {a}"
      return s!"{name}\{ " ++ ", ".intercalate inits ++ " }"
  | .proj (ts := [_]) _, [s] => return s
  | .proj i, [s] => return s!"{s}._{i.val}"
  | .inj (ts := ts) i, [a] => do
      let name ← internSum ts
      return s!"{name}\{ ._{i.val} = {a} }"
  | .arrEmpty, _ => throw "zig: `Array` is not supported in SysLean"
  | .arrPush, _ => throw "zig: `Array` is not supported in SysLean"
  | .arrGet, _ => throw "zig: `Array` is not supported in SysLean"
  | .arrSet, _ => throw "zig: `Array` is not supported in SysLean"
  | .arrLen, _ => throw "zig: `Array` is not supported in SysLean"
  | .vecLit _, xs => return ".{ " ++ ", ".intercalate xs ++ " }"
  | .vecGet _, [v, i] => return s!"{v}[@as(usize, {i})]"
  | .vecSet _, _ => throw "zig: `Vector.set` is not supported in SysLean"
  | .prim p, _ => nomatch p
  | _, _ => throw "zig: unsupported builtin"

def freshVar (tp : Lang.language.Tp) : EmitM String := do
  let st ← get
  set { st with nextVar := st.nextVar + 1 }
  let prefix_ := match tp with | .fn _ _ => "f" | _ => "v"
  return s!"{prefix_}{st.nextVar}"

def freshBlk : EmitM String := do
  let st ← get
  set { st with nextBlk := st.nextBlk + 1 }
  return s!"blk_{st.nextBlk}"

def internRodata (bytes : ByteArray) : EmitM String := do
  let st ← get
  for i in [:st.rodata.size] do
    if st.rodata[i]! == bytes then
      return s!"rodata_{i}"
  let idx := st.rodata.size
  set { st with rodata := st.rodata.push bytes }
  return s!"rodata_{idx}"

def unpackN (env : ScopeEnv) (v : String) (n : Nat) : List String :=
  match env.structs.lookup v with
  | some elems => elems.map env.ref
  | none => (List.range n).map fun i => s!"{env.ref v}._{i}"

def emitOpRhs (env : ScopeEnv) : (γ : Scope) → (e : Lang.language.Op γ) → String → EmitM String
  | .main, .alloc, inp => return s!"rt.alloc({env.ref inp})"
  | .main, .free, inp =>
      match unpackN env inp 2 with
      | [ptr, size] => return s!"rt.free({ptr}, {size})"
      | _ => throw "zig: bad arity for free"
  | .main, .load, inp => return s!"rt.load({env.ref inp})"
  | .main, .store, inp =>
      match unpackN env inp 2 with
      | [ptr, val] => return s!"rt.store({ptr}, {val})"
      | _ => throw "zig: bad arity for store"
  | .main, .staticAlloc bytes, _ => do
      let sym ← internRodata bytes
      return s!"@intFromPtr(&{sym})"
  | .main, .read, inp =>
      match unpackN env inp 3 with
      | [fd, buf, len] => return s!"rt.read({fd}, {buf}, {len})"
      | _ => throw "zig: bad arity for read"
  | .main, .write, inp =>
      match unpackN env inp 3 with
      | [fd, buf, len] => return s!"rt.write({fd}, {buf}, {len})"
      | _ => throw "zig: bad arity for write"
  | .main, .exit, inp => return s!"rt.exit({env.ref inp})"
  | .main, .openFile, inp =>
      match unpackN env inp 3 with
      | [path, flags, mode] => return s!"rt.open({path}, {flags}, {mode})"
      | _ => throw "zig: bad arity for open"
  | .main, .close, inp => return s!"rt.close({env.ref inp})"

def projIdx? {inp : List Lang.language.Tp} {out : Lang.language.Tp} :
    Ast.Builtin Lang.language inp out → Option Nat
  | .proj i => some i.val
  | _ => none

def isMultiStructBuiltin {inp : List Lang.language.Tp} {out : Lang.language.Tp} :
    Ast.Builtin Lang.language inp out → Bool
  | .mkStruct (ts := _ :: _ :: _) => true
  | _ => false

def emitBindStmt (ind : Nat) (x : String) (tp : Lang.language.Tp) (rhs : String)
    (used : Bool) (pureRhs : Bool) : EmitM (List String) := do
  let pad := indent ind
  if isNoreturn tp then
    return [s!"{pad}{rhs};"]
  else if !used then
    if pureRhs then return []
    else if isVoid tp then return [s!"{pad}{rhs};"]
    else return [s!"{pad}_ = {rhs};"]
  else
    return [s!"{pad}const {x}: {← tpToZig tp} = {rhs};"]

def emitBlock (ind : Nat) (blk : String) (lines : List String) : String :=
  let pad := indent ind
  s!"{blk}: \{\n" ++ "\n".intercalate lines ++ s!"\n{pad}}"

mutual
def emitExpr {γ : Scope} {tp : Lang.language.Tp}
    (env : ScopeEnv) (ind : Nat) (retPrefix : String) (dropRet : Bool := false) :
    Ast.Expr Lang.language (fun _ => String) γ tp → EmitM (List String)
  | .ret v =>
      if dropRet || isNoreturn tp then
        return []
      else
        return [s!"{indent ind}{retPrefix}{env.ref v};"]
  | .lit t v k => do
      let ufns := env.unpackedFns.map Prod.fst
      let x ← freshVar t.val
      let rest := k x
      let used := usesVar ufns x dropRet false 0 rest
      let lhs ← if used then emitBindStmt ind x t.val (← emitLit t.val v) true true else pure []
      let env' := if used then { env with locals := env.locals ++ [(x, t.val)] } else env
      let ks ← emitExpr env' ind retPrefix dropRet rest
      return lhs ++ ks
  | .builtin (out := o) b args k => do
      let ufns := env.unpackedFns.map Prod.fst
      let rawArgs := hlistVars args
      let projAlias := match projIdx? b, rawArgs with
        | some idx, [s] => (env.paramProjs.lookup s).bind fun ps => ps[idx]?
        | _, _ => none
      match projAlias with
      | some p => emitExpr env ind retPrefix dropRet (k p)
      | none =>
          let x ← freshVar o
          let rest := k x
          let isMultiStruct := isMultiStructBuiltin b
          let envWithStruct :=
            if isMultiStruct then { env with structs := (x, rawArgs) :: env.structs } else env
          let used :=
            if isMultiStruct then usesVar ufns x dropRet true 0 rest
            else usesVar ufns x dropRet false 0 rest
          let rhs ← if used then emitBuiltin b (rawArgs.map env.ref) else pure ""
          let lhs ← emitBindStmt ind x o rhs used true
          let env' :=
            if used then { envWithStruct with locals := envWithStruct.locals ++ [(x, o)] }
            else envWithStruct
          let ks ← emitExpr env' ind retPrefix dropRet rest
          return lhs ++ ks
  | .lam (inp := i) (out := o) f k => do
      let ufns := env.unpackedFns.map Prod.fst
      let fnName ← freshVar (.fn i o)
      let param ← freshVar i
      let bodyExpr := f param
      let bodyUsed := usesVar ufns param false false 0 bodyExpr
      let caps := env.locals.filter fun (v, _) => usesVar ufns v false false 0 bodyExpr
      let capNames := caps.map Prod.fst
      let capClosures := env.closures.filter fun v => usesVar ufns v false false 0 bodyExpr
      let bodyEnv : ScopeEnv :=
        { locals := caps ++ [(param, i)]
          closures := capClosures
          captured := capNames
          unpackedFns := env.unpackedFns }
      let bodyLines ← emitExpr bodyEnv (ind + 2) "return " false bodyExpr
      let pad := indent ind
      let pad1 := indent (ind + 1)
      let pad2 := indent (ind + 2)
      let rest := k fnName
      let used := usesVar ufns fnName dropRet false 0 rest
      let fnDecl ←
        if !used then
          pure []
        else do
          let fields ← caps.mapM fun (v, t) => return s!"{pad1}{v}: {← tpToZig t},"
          let selfDiscard := if caps.isEmpty then [s!"{pad2}_ = self;"] else []
          let paramDiscard := if bodyUsed then [] else [s!"{pad2}_ = {param};"]
          let inits := ", ".intercalate (caps.map fun (v, _) => s!".{v} = {env.ref v}")
          let initExpr := if caps.isEmpty then ".{}" else s!".\{ {inits} }"
          let header :=
            s!"{pad}const {fnName}_T = struct \{\n" ++
            (if fields.isEmpty then "" else "\n".intercalate fields ++ "\n") ++
            s!"{pad1}fn call(self: @This(), {param}: {← tpToZig i}) {← retTpToZig o} \{\n" ++
            "\n".intercalate (selfDiscard ++ paramDiscard ++ bodyLines) ++
            s!"\n{pad1}}\n{pad}};\n{pad}const {fnName}: {fnName}_T = {initExpr};"
          pure [header]
      let env' := if used then { env with closures := fnName :: env.closures } else env
      let ks ← emitExpr env' ind retPrefix dropRet rest
      return fnDecl ++ ks
  | .app (out := o) f y k => do
      let ufns := env.unpackedFns.map Prod.fst
      let x ← freshVar o
      let rest := k x
      let used := usesVar ufns x dropRet false 0 rest
      let rhs :=
        match env.unpackedFns.lookup f with
        | some n => s!"{env.ref f}(" ++ ", ".intercalate (unpackN env y n) ++ ")"
        | none =>
            if env.closures.contains f then s!"{env.ref f}.call({env.ref y})"
            else s!"{env.ref f}({env.ref y})"
      let lhs ← emitBindStmt ind x o rhs used false
      if isNoreturn o then
        return lhs
      else
        let env' := if used then { env with locals := env.locals ++ [(x, o)] } else env
        let ks ← emitExpr env' ind retPrefix dropRet rest
        return lhs ++ ks
  | .ite (out := o) c t e k => do
      let ufns := env.unpackedFns.map Prod.fst
      let x ← freshVar o
      let rest := k x
      let used := usesVar ufns x dropRet false 0 rest
      let pad := indent ind
      if isNoreturn o then
        let tLines ← emitExpr env (ind + 1) "" true t
        let eLines ← emitExpr env (ind + 1) "" true e
        let stmt :=
          s!"{pad}if ({env.ref c}) \{\n" ++ "\n".intercalate tLines ++
          s!"\n{pad}} else \{\n" ++ "\n".intercalate eLines ++ s!"\n{pad}}"
        return [stmt]
      else if isVoid o && !used then
        let tLines ← emitExpr env (ind + 1) "" true t
        let eLines ← emitExpr env (ind + 1) "" true e
        let stmt :=
          if eLines.isEmpty then
            s!"{pad}if ({env.ref c}) \{\n" ++ "\n".intercalate tLines ++ s!"\n{pad}}"
          else
            s!"{pad}if ({env.ref c}) \{\n" ++ "\n".intercalate tLines ++
            s!"\n{pad}} else \{\n" ++ "\n".intercalate eLines ++ s!"\n{pad}}"
        let ks ← emitExpr env ind retPrefix dropRet rest
        return stmt :: ks
      else
        let tBlk ← freshBlk
        let eBlk ← freshBlk
        let tLines ← emitExpr env (ind + 1) s!"break :{tBlk} " false t
        let eLines ← emitExpr env (ind + 1) s!"break :{eBlk} " false e
        let tStr := emitBlock ind tBlk tLines
        let eStr := emitBlock ind eBlk eLines
        let rhs := s!"if ({env.ref c}) {tStr} else {eStr}"
        let lhs ← emitBindStmt ind x o rhs used false
        let env' := if used then { env with locals := env.locals ++ [(x, o)] } else env
        let ks ← emitExpr env' ind retPrefix dropRet rest
        return lhs ++ ks
  | .match (ts := ts) (out := o) s bs k => do
      let pad := indent ind
      match ts with
      | [] =>
          return [s!"{pad}switch ({env.ref s}) \{}"]
      | _ :: _ =>
          let ufns := env.unpackedFns.map Prod.fst
          let x ← freshVar o
          let rest := k x
          let used := usesVar ufns x dropRet false 0 rest
          if isNoreturn o then
            let arms ← emitMatchArms env (ind + 1) 0 true bs
            let stmt := s!"{pad}switch ({env.ref s}) \{\n" ++ "\n".intercalate arms ++ s!"\n{pad}}"
            return [stmt]
          else if isVoid o && !used then
            let arms ← emitMatchArms env (ind + 1) 0 true bs
            let stmt := s!"{pad}switch ({env.ref s}) \{\n" ++ "\n".intercalate arms ++ s!"\n{pad}}"
            let ks ← emitExpr env ind retPrefix dropRet rest
            return stmt :: ks
          else
            let arms ← emitMatchArms env (ind + 1) 0 false bs
            let rhs := s!"switch ({env.ref s}) \{\n" ++ "\n".intercalate arms ++ s!"\n{pad}}"
            let lhs ← emitBindStmt ind x o rhs used false
            let env' := if used then { env with locals := env.locals ++ [(x, o)] } else env
            let ks ← emitExpr env' ind retPrefix dropRet rest
            return lhs ++ ks
  | .loop (c := c) body init k => do
      let ufns := env.unpackedFns.map Prod.fst
      let x ← freshVar c
      let rest := k x
      let used := usesVar ufns x dropRet false 0 rest
      let blk ← freshBlk
      let stateVar := s!"state_{blk}"
      let stepBlk ← freshBlk
      let param ← freshVar c
      let bodyExpr := body param
      let bodyUsed := usesVar ufns param false false 0 bodyExpr
      let bodyEnv :=
        if bodyUsed then { env with locals := env.locals ++ [(param, c)] } else env
      let bodyLines ← emitExpr bodyEnv (ind + 3) s!"break :{stepBlk} " false bodyExpr
      let pad := indent ind
      let pad1 := indent (ind + 1)
      let pad2 := indent (ind + 2)
      let cTp ← tpToZig c
      let paramBind :=
        if bodyUsed then [s!"{pad2}const {param}: {cTp} = {stateVar};"]
        else []
      let stepStr :=
        s!"{pad2}const step = {stepBlk}: \{\n" ++ "\n".intercalate bodyLines ++ s!"\n{pad2}};"
      let loopRhs :=
        s!"{blk}: \{\n" ++
        s!"{pad1}var {stateVar}: {cTp} = {env.ref init};\n" ++
        s!"{pad1}while (true) \{\n" ++
        "\n".intercalate (paramBind ++ [stepStr,
          s!"{pad2}{stateVar} = step._0;",
          s!"{pad2}if (!step._1) break :{blk} {stateVar};"]) ++
        s!"\n{pad1}}\n{pad}}"
      let lhs ← emitBindStmt ind x c loopRhs used false
      let env' := if used then { env with locals := env.locals ++ [(x, c)] } else env
      let ks ← emitExpr env' ind retPrefix dropRet rest
      return lhs ++ ks
  | .op (γ := γ) e inp _ k => do
      let ufns := env.unpackedFns.map Prod.fst
      let o := (Lang.language.output γ e).val
      let x ← freshVar o
      let rest := k x
      let used := usesVar ufns x dropRet false 0 rest
      let rhs ← emitOpRhs env γ e inp
      let lhs ← emitBindStmt ind x o rhs used false
      if isNoreturn o then
        return lhs
      else
        let env' := if used then { env with locals := env.locals ++ [(x, o)] } else env
        let ks ← emitExpr env' ind retPrefix dropRet rest
        return lhs ++ ks

def emitMatchArms {γ : Scope} {out : Lang.language.Tp}
    (env : ScopeEnv) (ind : Nat) (tag : Nat) (stmtMode : Bool) :
    {ts : List Lang.language.Tp} → Ast.Branches Lang.language (fun _ => String) γ out ts →
    EmitM (List String)
  | [], .nil => return []
  | t :: _, .cons b bs => do
      let ufns := env.unpackedFns.map Prod.fst
      let v ← freshVar t
      let bExpr := b v
      let vUsed := usesVar ufns v stmtMode false 0 bExpr
      let bEnv := if vUsed then { env with locals := env.locals ++ [(v, t)] } else env
      let pad := indent ind
      let cap := if vUsed then s!" |{v}|" else ""
      let arm ←
        if stmtMode then do
          let bLines ← emitExpr bEnv (ind + 1) "" true bExpr
          if bLines.isEmpty then
            pure s!"{pad}._{tag} =>{cap} \{},"
          else
            pure (s!"{pad}._{tag} =>{cap} \{\n" ++ "\n".intercalate bLines ++ s!"\n{pad}},")
        else do
          let blk ← freshBlk
          let bLines ← emitExpr bEnv (ind + 1) s!"break :{blk} " false bExpr
          pure s!"{pad}._{tag} =>{cap} {emitBlock ind blk bLines},"
      let rest ← emitMatchArms env ind (tag + 1) stmtMode bs
      return arm :: rest
end

def emitRodataDecl (idx : Nat) (bytes : ByteArray) : String :=
  let elems := ", ".intercalate (bytes.toList.map fun b => toString b.toNat)
  s!"const rodata_{idx} = [_]u8\{ {elems} };"

def emitFnDef {γ : Scope} {o : Lang.language.Tp} (i : Lang.language.Tp)
    (unpackedFns : List (String × Nat)) (headerPrefix : String) (name : String)
    (unpackSelf : Bool) (body : String → Ast.Expr Lang.language (fun _ => String) γ o) :
    EmitM String := do
  let ufns := unpackedFns.map Prod.fst
  match i, unpackSelf with
  | .struct ts@(_ :: _ :: _), true => do
      let param ← freshVar i
      let bodyExpr := body param
      let params ← ts.mapM fun t => return (← freshVar t, t)
      let paramDecls ← params.mapM fun (p, t) => return s!"{p}: {← tpToZig t}"
      let ps := params.map Prod.fst
      if usesParamWhole ufns param 0 bodyExpr then
        let structName ← internStruct ts
        let inits := ps.zipIdx.map fun (p, k) => s!"._{k} = {p}"
        let initLine := s!"{indent 1}const {param}: {structName} = {structName}\{ " ++
          ", ".intercalate inits ++ " };"
        let env : ScopeEnv :=
          { locals := [(param, i)]
            unpackedFns := unpackedFns }
        let bodyLines ← emitExpr env 1 "return " false bodyExpr
        return s!"{headerPrefix}fn {name}(" ++ ", ".intercalate paramDecls ++
          s!") {← retTpToZig o} \{\n" ++
          "\n".intercalate (initLine :: bodyLines) ++ "\n}"
      else
        let discards := (ps.zipIdx).filterMap fun (p, k) =>
          if usesParamField ufns param k false 0 bodyExpr then none
          else some s!"{indent 1}_ = {p};"
        let env : ScopeEnv :=
          { locals := params
            paramProjs := [(param, ps)]
            unpackedFns := unpackedFns }
        let bodyLines ← emitExpr env 1 "return " false bodyExpr
        return s!"{headerPrefix}fn {name}(" ++ ", ".intercalate paramDecls ++
          s!") {← retTpToZig o} \{\n" ++
          "\n".intercalate (discards ++ bodyLines) ++ "\n}"
  | _, _ => do
      let param ← freshVar i
      let bodyExpr := body param
      let used := usesVar ufns param false false 0 bodyExpr
      let discard := if used then [] else [s!"{indent 1}_ = {param};"]
      let env : ScopeEnv :=
        { locals := if used then [(param, i)] else []
          unpackedFns := unpackedFns }
      let bodyLines ← emitExpr env 1 "return " false bodyExpr
      return s!"{headerPrefix}fn {name}({param}: {← tpToZig i}) {← retTpToZig o} \{\n" ++
        "\n".intercalate (discard ++ bodyLines) ++ "\n}"

def emitProgram {γ : Scope} {iT oT : Ast.DataTp Lang.Base}
    (unpackedFns : List (String × Nat) := []) :
    Ast.Program Lang.language γ iT oT (fun _ => String) → EmitM (List String)
  | .define (inp := i) (out := o) body k => do
      let f ← freshVar (.fn i o)
      let unpackSelf := match i with
        | .struct (_ :: _ :: _) =>
            !(fnEscapesExpr f 0 (body f "") || fnEscapesProgram f (k f))
        | _ => false
      let unpackedFns' := match i, unpackSelf with
        | .struct ts, true => (f, ts.length) :: unpackedFns
        | _, _ => unpackedFns
      let fnStr ← emitFnDef i unpackedFns' "" f unpackSelf (body f)
      let rest ← emitProgram unpackedFns' (k f)
      return fnStr :: rest
  | .main body => do
      let unpackMain := match iT.val with
        | .struct (_ :: _ :: _) => true
        | _ => false
      let mainStr ← emitFnDef iT.val unpackedFns "pub " "syslean_main" unpackMain body
      let entryWrapper :=
        if iT.val == .struct [] && (isNoreturn oT.val || isVoid oT.val) then
          ["pub fn main() void {\n    syslean_main({});\n}"]
        else
          []
      return mainStr :: entryWrapper

def emit {γ : Scope} {iT oT : Ast.DataTp Lang.Base}
    (p : ∀ {V : Lang.language.Tp → Type}, Ast.Program Lang.language γ iT oT V) :
    Except String String :=
  let opt := Ast.Program.joinPoints p (V := fun _ => String)
  let (res, st) := (emitProgram [] opt).run.run {}
  match res with
  | .error e => .error e
  | .ok decls =>
      let typeDecls := st.typeDecls.toList
      let rodataDecls := (List.range st.rodata.size).map fun i => emitRodataDecl i st.rodata[i]!
      .ok ("\n\n".intercalate (typeDecls ++ rodataDecls ++ decls))

def runtimeSource : String :=
  include_str "rt.zig"

def emitModule {γ : Scope} {iT oT : Ast.DataTp Lang.Base}
    (p : ∀ {V : Lang.language.Tp → Type}, Ast.Program Lang.language γ iT oT V) :
    Except String String := do
  let body ← emit p
  return "const rt = @import(\"rt.zig\");\n\n" ++ body ++ "\n"

end SysLean.Compiler.Zig
