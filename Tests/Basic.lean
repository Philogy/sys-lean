import SysLean

open Freigen
open SysLean

namespace Tests.Basic

def memRoundtrip (x : U8) : SysM U8 := do
  let ptr ← Sys.alloc 1
  Sys.store .b8 ptr x
  let v ← Sys.load .b8 ptr
  Sys.free ptr 1
  pure v

lift_program liftedMemRoundtrip := memRoundtrip via Lang.lift

def helloWorld (_ : Unit) : SysM Empty := do
  let ptr ← Sys.staticAlloc "hello world\n".toUTF8
  let res ← Sys.write stdoutFd ptr 12
  if res.slt 0 then
    Sys.exit ((-res).setWidth 32)
  else
    Sys.exit 0

lift_program liftedHelloWorld := helloWorld via Lang.lift

def openReadClose (flags : OpenFlags) : SysM SysLean.ISize := do
  let path ← Sys.staticAlloc ("input.txt".toUTF8.push 0)
  let fd ← Sys.openFile path flags 0
  if fd.slt 0 then
    pure (fd.signExtend 64)
  else
    let buf ← Sys.alloc 64
    let n ← Sys.read fd buf 64
    let _ ← Sys.close fd
    Sys.free buf 64
    pure n

lift_program liftedOpenReadClose := openReadClose via Lang.lift

def badArray (x : U8) : SysM U32 :=
  pure (BitVec.ofNat 32 ((#[] : Array U8).push x).size)

lift_program liftedBadArray := badArray via Lang.lift

/-- error: zig: `Array` is not supported in SysLean -/
#guard_msgs in #zig liftedBadArray.ast

/-- info: 'Tests.Basic.liftedMemRoundtrip.cert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms liftedMemRoundtrip.cert

/-- info: 'Tests.Basic.liftedHelloWorld.cert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms liftedHelloWorld.cert

/-- info: 'Tests.Basic.liftedOpenReadClose.cert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms liftedOpenReadClose.cert

end Tests.Basic
