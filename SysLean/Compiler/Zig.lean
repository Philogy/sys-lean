import Freigen.Ast.JoinPoints
import SysLean.Lang.Ast

open Freigen
open SysLean.Lang

namespace SysLean.Compiler.Zig

structure EmitState where
  nextVar : Nat := 0
  nextBlk : Nat := 0
  rodata : Array ByteArray := #[]

abbrev EmitM := ExceptT String (StateM EmitState)

structure ScopeEnv where
  locals : List (String × Lang.language.Tp) := []
  closures : List String := []
  captured : List String := []
  pairs : List (String × (String × String)) := []

def ScopeEnv.ref (env : ScopeEnv) (v : String) : String :=
  if env.captured.contains v then s!"self.{v}" else v

def indent (n : Nat) : String :=
  "".pushn ' ' (n * 4)

def tpToZig : Lang.language.Tp → EmitM String
  | .base .empty => return "noreturn"
  | .int n => return s!"u{n}"
  | .bool => return "bool"
  | .unit => return "void"
  | .array _ => throw "zig: `Array` is not supported in SysLean"
  | .vec n a => return s!"[{n}]{← tpToZig a}"
  | .prod a b => return s!"rt.Pair({← tpToZig a}, {← tpToZig b})"
  | .fn i o => return s!"*const fn ({← tpToZig i}) {← tpToZig o}"

def isNoreturn : Lang.language.Tp → Bool
  | .base .empty => true
  | _ => false

def isVoid : Lang.language.Tp → Bool
  | .unit => true
  | _ => false

def isUnpackedPairOp : (γ : Scope) → Lang.language.Op γ → Bool
  | .main, .free => true
  | .main, .store => true
  | .main, .read => true
  | .main, .write => true
  | .main, .openFile => true
  | _, _ => false

def emitLit : (tp : Lang.language.Tp) → tp.Lit → EmitM String
  | .base _, v => nomatch v
  | .int _, v => return toString v.toNat
  | .bool, v => return if v then "true" else "false"
  | .unit, _ => return "{}"
  | .array _, _ => throw "zig: `Array` literals are not supported in SysLean"
  | .vec _ a, xs => do
      let ys ← xs.toList.mapM (emitLit a)
      return ".{ " ++ ", ".intercalate ys ++ " }"
  | .prod a b, (x, y) => return s!".\{ ._0 = {← emitLit a x}, ._1 = {← emitLit b y} }"
  | .fn _ _, r => return s!"f{show Nat from r}"

def hlistVars : HList (fun _ : Lang.language.Tp => String) ts → List String
  | .nil => []
  | .cons x xs => x :: hlistVars xs

def usesVar (target : String) (ignoreRet : Bool := false) (ignoreUnpackedPairs : Bool := false)
    (depth : Nat := 0) :
    Ast.Expr Lang.language (fun _ => String) γ tp → Bool
  | .ret v => !ignoreRet && v == target
  | .lit _ _ k => usesVar target ignoreRet ignoreUnpackedPairs (depth + 1) (k "")
  | .builtin b args k =>
      let sentinel := s!"__chk_{depth}__"
      let selfLive := match b with
        | .pair =>
            usesVar sentinel ignoreRet true (depth + 1) (k sentinel)
        | _ =>
            usesVar sentinel ignoreRet ignoreUnpackedPairs (depth + 1) (k sentinel)
      let argCheck := match b with
        | .pair =>
            if ignoreUnpackedPairs then
              selfLive && (hlistVars args).contains target
            else
              let anyUse := usesVar sentinel ignoreRet false (depth + 1) (k sentinel)
              anyUse && (hlistVars args).contains target
        | _ => selfLive && (hlistVars args).contains target
      argCheck || usesVar target ignoreRet ignoreUnpackedPairs (depth + 1) (k "")
  | .lam f k =>
      let sentinel := s!"__chk_{depth}__"
      let selfLive := usesVar sentinel ignoreRet false (depth + 1) (k sentinel)
      (selfLive && usesVar target false false (depth + 1) (f "")) ||
        usesVar target ignoreRet ignoreUnpackedPairs (depth + 1) (k "")
  | .app f x k =>
      f == target || x == target ||
        usesVar target ignoreRet ignoreUnpackedPairs (depth + 1) (k "")
  | .ite c t e k =>
      c == target ||
        usesVar target false false (depth + 1) t ||
        usesVar target false false (depth + 1) e ||
        usesVar target ignoreRet ignoreUnpackedPairs (depth + 1) (k "")
  | .loop body init k =>
      init == target ||
        usesVar target false false (depth + 1) (body "") ||
        usesVar target ignoreRet ignoreUnpackedPairs (depth + 1) (k "")
  | .op (γ := γ) e inp _ k =>
      let inpUsed := match γ, e with
        | .main, .staticAlloc _ => false
        | _, _ =>
            if ignoreUnpackedPairs && isUnpackedPairOp γ e then false
            else inp == target
      inpUsed || usesVar target ignoreRet ignoreUnpackedPairs (depth + 1) (k "")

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
  | .pair, [a, b] => return s!".\{ ._0 = {a}, ._1 = {b} }"
  | .fst, [p] => return s!"{p}._0"
  | .snd, [p] => return s!"{p}._1"
  | .arrEmpty, _ => throw "zig: `Array` is not supported in SysLean"
  | .arrPush, _ => throw "zig: `Array` is not supported in SysLean"
  | .arrGet, _ => throw "zig: `Array` is not supported in SysLean"
  | .arrSet, _ => throw "zig: `Array` is not supported in SysLean"
  | .arrLen, _ => throw "zig: `Array` is not supported in SysLean"
  | .vecLit _, xs => return ".{ " ++ ", ".intercalate xs ++ " }"
  | .vecGet _ i _, [v] => return s!"{v}[{i}]"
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

def unpack2 (env : ScopeEnv) (v : String) : String × String :=
  match env.pairs.lookup v with
  | some (a, b) => (env.ref a, env.ref b)
  | none => (s!"{env.ref v}._0", s!"{env.ref v}._1")

def unpack3 (env : ScopeEnv) (v : String) : String × String × String :=
  match env.pairs.lookup v with
  | some (a, bc) =>
      let (b, c) := unpack2 env bc
      (env.ref a, b, c)
  | none => (s!"{env.ref v}._0", s!"{env.ref v}._1._0", s!"{env.ref v}._1._1")

def emitOpRhs (env : ScopeEnv) : (γ : Scope) → (e : Lang.language.Op γ) → String → EmitM String
  | .main, .alloc, inp => return s!"rt.alloc({env.ref inp})"
  | .main, .free, inp =>
      let (ptr, size) := unpack2 env inp
      return s!"rt.free({ptr}, {size})"
  | .main, .load, inp => return s!"rt.load({env.ref inp})"
  | .main, .store, inp =>
      let (ptr, val) := unpack2 env inp
      return s!"rt.store({ptr}, {val})"
  | .main, .staticAlloc bytes, _ => do
      let sym ← internRodata bytes
      return s!"@intFromPtr(&{sym})"
  | .main, .read, inp =>
      let (fd, buf, len) := unpack3 env inp
      return s!"rt.read({fd}, {buf}, {len})"
  | .main, .write, inp =>
      let (fd, buf, len) := unpack3 env inp
      return s!"rt.write({fd}, {buf}, {len})"
  | .main, .exit, inp => return s!"rt.exit({env.ref inp})"
  | .main, .openFile, inp =>
      let (path, flags, mode) := unpack3 env inp
      return s!"rt.open({path}, {flags}, {mode})"
  | .main, .close, inp => return s!"rt.close({env.ref inp})"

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

def emitExpr {γ : Scope} {tp : Lang.language.Tp}
    (env : ScopeEnv) (ind : Nat) (retPrefix : String) (dropRet : Bool := false) :
    Ast.Expr Lang.language (fun _ => String) γ tp → EmitM (List String)
  | .ret v =>
      if dropRet || isNoreturn tp then
        return []
      else
        return [s!"{indent ind}{retPrefix}{env.ref v};"]
  | .lit t v k => do
      let x ← freshVar t.val
      let rest := k x
      let used := usesVar x dropRet false 0 rest
      let lhs ← if used then emitBindStmt ind x t.val (← emitLit t.val v) true true else pure []
      let env' := if used then { env with locals := env.locals ++ [(x, t.val)] } else env
      let ks ← emitExpr env' ind retPrefix dropRet rest
      return lhs ++ ks
  | .builtin (out := o) b args k => do
      let x ← freshVar o
      let rest := k x
      let envWithPair := match b, hlistVars args with
        | .pair, [a, c] => { env with pairs := (x, (a, c)) :: env.pairs }
        | _, _ => env
      let used := match b with
        | .pair => usesVar x dropRet true 0 rest
        | _ => usesVar x dropRet false 0 rest
      let rhs ← emitBuiltin b ((hlistVars args).map env.ref)
      let lhs ← emitBindStmt ind x o rhs used true
      let env' := if used then { envWithPair with locals := envWithPair.locals ++ [(x, o)] } else envWithPair
      let ks ← emitExpr env' ind retPrefix dropRet rest
      return lhs ++ ks
  | .lam (inp := i) (out := o) f k => do
      let fnName ← freshVar (.fn i o)
      let param ← freshVar i
      let bodyExpr := f param
      let bodyUsed := usesVar param false false 0 bodyExpr
      let caps := env.locals.filter fun (v, _) => usesVar v false false 0 bodyExpr
      let capNames := caps.map Prod.fst
      let capClosures := env.closures.filter fun v => usesVar v false false 0 bodyExpr
      let bodyEnv : ScopeEnv :=
        { locals := caps ++ [(param, i)], closures := capClosures, captured := capNames }
      let bodyLines ← emitExpr bodyEnv (ind + 2) "return " false bodyExpr
      let pad := indent ind
      let pad1 := indent (ind + 1)
      let pad2 := indent (ind + 2)
      let rest := k fnName
      let used := usesVar fnName dropRet false 0 rest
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
            s!"{pad1}fn call(self: @This(), {param}: {← tpToZig i}) {← tpToZig o} \{\n" ++
            "\n".intercalate (selfDiscard ++ paramDiscard ++ bodyLines) ++
            s!"\n{pad1}}\n{pad}};\n{pad}const {fnName}: {fnName}_T = {initExpr};"
          pure [header]
      let env' := if used then { env with closures := fnName :: env.closures } else env
      let ks ← emitExpr env' ind retPrefix dropRet rest
      return fnDecl ++ ks
  | .app (out := o) f y k => do
      let x ← freshVar o
      let rest := k x
      let used := usesVar x dropRet false 0 rest
      let rhs := if env.closures.contains f then s!"{env.ref f}.call({env.ref y})" else s!"{env.ref f}({env.ref y})"
      let lhs ← emitBindStmt ind x o rhs used false
      if isNoreturn o then
        return lhs
      else
        let env' := if used then { env with locals := env.locals ++ [(x, o)] } else env
        let ks ← emitExpr env' ind retPrefix dropRet rest
        return lhs ++ ks
  | .ite (out := o) c t e k => do
      let x ← freshVar o
      let rest := k x
      let used := usesVar x dropRet false 0 rest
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
  | .loop (c := c) body init k => do
      let x ← freshVar c
      let rest := k x
      let used := usesVar x dropRet false 0 rest
      let blk ← freshBlk
      let stateVar := s!"state_{blk}"
      let stepBlk ← freshBlk
      let param ← freshVar c
      let bodyExpr := body param
      let bodyUsed := usesVar param false false 0 bodyExpr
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
      let o := (Lang.language.output γ e).val
      let x ← freshVar o
      let rest := k x
      let used := usesVar x dropRet false 0 rest
      let rhs ← emitOpRhs env γ e inp
      let lhs ← emitBindStmt ind x o rhs used false
      if isNoreturn o then
        return lhs
      else
        let env' := if used then { env with locals := env.locals ++ [(x, o)] } else env
        let ks ← emitExpr env' ind retPrefix dropRet rest
        return lhs ++ ks

def emitRodataDecl (idx : Nat) (bytes : ByteArray) : String :=
  let elems := ", ".intercalate (bytes.toList.map fun b => toString b.toNat)
  s!"const rodata_{idx} = [_]u8\{ {elems} };"

def emitProgram {γ : Scope} {iT oT : Ast.DataTp Lang.Base} :
    Ast.Program Lang.language γ iT oT (fun _ => String) → EmitM (List String)
  | .define (inp := i) (out := o) body k => do
      let f ← freshVar (.fn i o)
      let param ← freshVar i
      let bodyExpr := body f param
      let used := usesVar param false false 0 bodyExpr
      let discard := if used then [] else [s!"{indent 1}_ = {param};"]
      let env : ScopeEnv := if used then { locals := [(param, i)] } else {}
      let bodyLines ← emitExpr env 1 "return " false bodyExpr
      let fnStr :=
        s!"fn {f}({param}: {← tpToZig i}) {← tpToZig o} \{\n" ++
        "\n".intercalate (discard ++ bodyLines) ++ "\n}"
      let rest ← emitProgram (k f)
      return fnStr :: rest
  | .main body => do
      let param ← freshVar iT.val
      let bodyExpr := body param
      let used := usesVar param false false 0 bodyExpr
      let discard := if used then [] else [s!"{indent 1}_ = {param};"]
      let env : ScopeEnv := if used then { locals := [(param, iT.val)] } else {}
      let bodyLines ← emitExpr env 1 "return " false bodyExpr
      let mainStr :=
        s!"pub fn syslean_main({param}: {← tpToZig iT.val}) {← tpToZig oT.val} \{\n" ++
        "\n".intercalate (discard ++ bodyLines) ++ "\n}"
      let entryWrapper :=
        if iT.val == .unit && (oT.val == .base .empty || oT.val == .unit) then
          ["pub fn main() void {\n    syslean_main({});\n}"]
        else
          []
      return mainStr :: entryWrapper

def emit {γ : Scope} {iT oT : Ast.DataTp Lang.Base}
    (p : ∀ {V : Lang.language.Tp → Type}, Ast.Program Lang.language γ iT oT V) :
    Except String String :=
  let opt := Ast.Program.joinPoints p (V := fun _ => String)
  let (res, st) := (emitProgram opt).run.run {}
  match res with
  | .error e => .error e
  | .ok decls =>
      let rodataDecls := (List.range st.rodata.size).map fun i => emitRodataDecl i st.rodata[i]!
      .ok ("\n\n".intercalate (rodataDecls ++ decls))

def runtimeSource : String :=
  include_str "rt.zig"

def emitModule {γ : Scope} {iT oT : Ast.DataTp Lang.Base}
    (p : ∀ {V : Lang.language.Tp → Type}, Ast.Program Lang.language γ iT oT V) :
    Except String String := do
  let body ← emit p
  return "const rt = @import(\"rt.zig\");\n\n" ++ body ++ "\n"

end SysLean.Compiler.Zig
