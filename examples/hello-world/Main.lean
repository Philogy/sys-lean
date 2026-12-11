import SysLean.Lang
import SysLean.Compiler

open Freigen
open SysLean

structure SliceU8 where
  ptr : Ptr
  len : SysLean.USize

def utf8Len (comptime s : String) : SysLean.USize :=
  s.toByteArray.size

def staticSlice (comptime s : String) : SysM SliceU8 := do
  let ptr ← Sys.staticAlloc s.toUTF8
  pure ⟨ptr, utf8Len s⟩

def writeSlice (fd : Fd) (s : SliceU8) : SysM SysLean.ISize :=
  Sys.write fd s.ptr s.len

def helloWorld (_ : Unit) : SysM Empty := do
  let msg ← staticSlice "Hello World!\n"
  let res ← writeSlice stdoutFd msg
  if res.slt 0 then
    Sys.exit ((-res).setWidth 32)
  else
    Sys.exit 0

lift_program liftedHelloWorld := helloWorld via Lang.lift using [staticSlice, utf8Len, writeSlice]

def main (args : List String) : IO UInt32 :=
  SysLean.Compiler.buildZig liftedHelloWorld.ast args
