import SysLean.Lang
import SysLean.Compiler

open Freigen
open SysLean

def helloWorld (_ : Unit) : SysM Empty := do
  let ptr ← Sys.staticAlloc "hello world\n".toUTF8
  let res ← Sys.write stdoutFd ptr 12
  if res.slt 0 then
    Sys.exit ((-res).setWidth 32)
  else
    Sys.exit 0

lift_program liftedHelloWorld := helloWorld via Lang.lift

def main (args : List String) : IO UInt32 :=
  SysLean.Compiler.buildZig liftedHelloWorld.ast args
