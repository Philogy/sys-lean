import SysLean

open Freigen
open SysLean

namespace Tests.Features

def progDefCount {L : Ast.Language} {γ : L.Ctx} {iT oT : L.DataTp}
    (p : Ast.Program L γ iT oT (fun _ => Unit)) : Nat :=
  match p with
  | .define _ k => 1 + progDefCount (k ())
  | .main _ => 0

mutual
def exprCallCount {L : Ast.Language} {γ : L.Ctx} {tp : L.Tp} :
    Ast.Expr L (fun _ => Unit) γ tp → Nat
  | .ret _ => 0
  | .lit _ _ k => exprCallCount (k ())
  | .builtin _ _ k => exprCallCount (k ())
  | .lam f k => exprCallCount (f ()) + exprCallCount (k ())
  | .app _ _ k => 1 + exprCallCount (k ())
  | .ite _ t e k => exprCallCount t + exprCallCount e + exprCallCount (k ())
  | .match _ bs k => branchesCallCount bs + exprCallCount (k ())
  | .loop b _ k => exprCallCount (b ()) + exprCallCount (k ())
  | .op _ _ _ k => exprCallCount (k ())

def branchesCallCount {L : Ast.Language} {γ : L.Ctx} {out : L.Tp} :
    {ts : List L.Tp} → Ast.Branches L (fun _ => Unit) γ out ts → Nat
  | [], .nil => 0
  | _ :: _, .cons b bs => exprCallCount (b ()) + branchesCallCount bs
end

def progCallCount {L : Ast.Language} {γ : L.Ctx} {iT oT : L.DataTp}
    (p : Ast.Program L γ iT oT (fun _ => Unit)) : Nat :=
  match p with
  | .define b k => exprCallCount (b () ()) + progCallCount (k ())
  | .main b => exprCallCount (b ())

structure SliceU8 where
  ptr : Ptr
  len : SysLean.USize

def utf8Len (comptime s : String) : SysLean.USize :=
  BitVec.ofNat 64 s.toUTF8.size

def staticSlice (comptime s : String) (_ : Unit) : SysM SliceU8 := do
  let ptr ← Sys.staticAlloc s.toUTF8
  pure ⟨ptr, utf8Len s⟩

def helloWithSlice (_ : Unit) : SysM Empty := do
  let msg ← staticSlice "hello world\n" ()
  let res ← Sys.write stdoutFd msg.ptr msg.len
  if res.slt 0 then
    Sys.exit ((-res).setWidth 32)
  else
    Sys.exit 0

lift_program liftedHelloWithSlice := helloWithSlice via Lang.lift using [staticSlice, utf8Len]

example : progDefCount liftedHelloWithSlice.ast = 1 := rfl
example : progCallCount liftedHelloWithSlice.ast = 1 := rfl

/-- info: 'Tests.Features.liftedHelloWithSlice.cert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms liftedHelloWithSlice.cert

def writeBanner (comptime tag : String) (fd : Fd) : SysM SysLean.ISize := do
  let ptr ← Sys.staticAlloc tag.toUTF8
  Sys.write fd ptr (utf8Len tag)

def monomorphDemo (fd : Fd) : SysM SysLean.ISize := do
  let a ← writeBanner "ok\n" fd
  let b ← writeBanner "ok\n" fd
  let c ← writeBanner "err\n" fd
  pure (a + b + c)

lift_program liftedMonomorphDemo := monomorphDemo via Lang.lift using [writeBanner, utf8Len]

example : progDefCount liftedMonomorphDemo.ast = 2 := rfl
example : progCallCount liftedMonomorphDemo.ast = 3 := rfl

/-- info: 'Tests.Features.liftedMonomorphDemo.cert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms liftedMonomorphDemo.cert

structure NonZeroU8 where
  val : U8
  nonzero : val ≠ 0

def bumpNonZero (x : NonZeroU8) : SysM U8 :=
  pure (x.val + 1)

lift_program liftedBumpNonZero := bumpNonZero via Lang.lift

example : progDefCount liftedBumpNonZero.ast = 0 := rfl

/-- info: 'Tests.Features.liftedBumpNonZero.cert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms liftedBumpNonZero.cert

def openOrErr (flags : OpenFlags) : SysM (Except I32 Fd) := do
  let path ← Sys.staticAlloc ("input.txt".toUTF8.push 0)
  let fd ← Sys.openFile path flags 0
  if fd.slt 0 then
    pure (Except.error (-fd))
  else
    pure (Except.ok fd)

def readFirstByte (flags : OpenFlags) : SysM (Option U8) := do
  match (← openOrErr flags) with
  | Except.error _ => pure Option.none
  | Except.ok fd =>
      let buf ← Sys.alloc 1
      let n ← Sys.read fd buf 1
      let _ ← Sys.close fd
      if n.slt 1 then
        Sys.free buf 1
        pure Option.none
      else
        let b ← Sys.load .b8 buf
        Sys.free buf 1
        pure (Option.some b)

lift_program liftedReadFirstByte := readFirstByte via Lang.lift using [openOrErr]

example : progDefCount liftedReadFirstByte.ast = 1 := rfl

/-- info: 'Tests.Features.liftedReadFirstByte.cert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms liftedReadFirstByte.cert

def badComptimeCapture (x : U8) : SysM Ptr :=
  Sys.staticAlloc ⟨#[x.toNat.toUInt8]⟩

/-- error: lift: comptime parameter `bytes` of `SysLean.Sys.staticAlloc` cannot depend on runtime variable `x`
  { data := #[(BitVec.toNat x).toUInt8] } -/
#guard_msgs in
lift_program liftedBadComptimeCapture := badComptimeCapture via Lang.lift

structure TripleArgs where
  a : U64
  b : U32
  c : U8

def mixTriple (t : TripleArgs) : SysM U64 :=
  pure (t.a + t.b.setWidth 64 + t.c.setWidth 64)

def callMixTriple (t : TripleArgs) : SysM U64 := do
  let r ← mixTriple ⟨t.a, t.b, t.c⟩
  pure (r + 1)

lift_program liftedCallMixTriple := callMixTriple via Lang.lift using [mixTriple]

example : progDefCount liftedCallMixTriple.ast = 1 := rfl

inductive Never where

def absurdU64 (n : Never) : SysM U64 :=
  nomatch n

lift_program liftedAbsurdU64 := absurdU64 via Lang.lift

def maybeFree (p : Option Ptr) : SysM Unit := do
  match p with
  | Option.none => pure ()
  | Option.some ptr => Sys.free ptr 8

lift_program liftedMaybeFree := maybeFree via Lang.lift

def add4 (a : U64) (b : U32) (c : U16) (d : U8) : SysM U64 :=
  pure (a + b.setWidth 64 + c.setWidth 64 + d.setWidth 64)

def entryAdd4 (a : U64) (b : U32) (c : U16) (d : U8) : SysM U64 := do
  let r ← add4 a b c d
  pure (r + 1)

lift_program liftedEntryAdd4 := entryAdd4 via Lang.lift using [add4]

example : progDefCount liftedEntryAdd4.ast = 1 := rfl
example : progCallCount liftedEntryAdd4.ast = 1 := rfl

/-- info: 'Tests.Features.liftedEntryAdd4.cert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms liftedEntryAdd4.cert

def writeSlice (fd : Fd) (s : SliceU8) : SysM SysLean.ISize :=
  Sys.write fd s.ptr s.len

def writePairOfSlices (comptime header : String) (fd : Fd) (body : SliceU8) : SysM SysLean.ISize := do
  let hdr ← staticSlice header ()
  let a ← writeSlice fd hdr
  let b ← writeSlice fd body
  pure (a + b)

def sendTwo (fd : Fd) (body : SliceU8) : SysM SysLean.ISize := do
  let x ← writePairOfSlices ">> " fd body
  let y ← writePairOfSlices ">> " fd body
  pure (x + y)

lift_program liftedSendTwo := sendTwo via Lang.lift using [writePairOfSlices, staticSlice, utf8Len, writeSlice]

example : progDefCount liftedSendTwo.ast = 3 := rfl
example : progCallCount liftedSendTwo.ast = 5 := rfl

/-- info: 'Tests.Features.liftedSendTwo.cert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms liftedSendTwo.cert

def exitEarly (x : U64) : SysM U64 := do
  if x == 0 then
    nomatch ← Sys.exit 3
  pure (x + 1)

lift_program liftedExitEarly := exitEarly via Lang.lift

/-- info: 'Tests.Features.liftedExitEarly.cert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms liftedExitEarly.cert

end Tests.Features
