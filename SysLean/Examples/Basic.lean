import SysLean.Lang
import SysLean.Compiler

open Freigen
open SysLean

namespace SysLean.Examples

def memRoundtrip (x : U8) : SysM U8 := do
  let ptr ← Sys.alloc 1
  Sys.store ptr x
  let v ← Sys.load ptr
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

def openReadClose (flags : OpenFlags) : SysM ISize := do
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

/-- info: 'SysLean.Examples.liftedMemRoundtrip.cert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms liftedMemRoundtrip.cert

/-- info: 'SysLean.Examples.liftedHelloWorld.cert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms liftedHelloWorld.cert

/-- info: 'SysLean.Examples.liftedOpenReadClose.cert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms liftedOpenReadClose.cert

/--
info: pub fn syslean_main(v0: u8) u8 {
    const v1: u64 = 1;
    const v2: u64 = rt.alloc(v1);
    rt.store(v2, v0);
    const v5: u8 = rt.load(v2);
    const v6: u64 = 1;
    rt.free(v2, v6);
    return v5;
}
-/
#guard_msgs in #zig liftedMemRoundtrip.ast

/--
info: const rodata_0 = [_]u8{ 104, 101, 108, 108, 111, 32, 119, 111, 114, 108, 100, 10 };

pub fn syslean_main(v0: void) noreturn {
    _ = v0;
    const v2: u64 = @intFromPtr(&rodata_0);
    const v3: u32 = 1;
    const v4: u64 = 12;
    const v7: u64 = rt.write(v3, v2, v4);
    const v8: u64 = 0;
    const v9: bool = rt.bvSLt(64, v7, v8);
    if (v9) {
        const v11: u64 = 0 -% v7;
        const v12: u32 = rt.bvCast(64, 32, v11);
        rt.exit(v12);
    } else {
        const v14: u32 = 0;
        rt.exit(v14);
    }
}

pub fn main() void {
    syslean_main({});
}
-/
#guard_msgs in #zig liftedHelloWorld.ast

/--
info: const rodata_0 = [_]u8{ 105, 110, 112, 117, 116, 46, 116, 120, 116, 0 };

pub fn syslean_main(v0: u32) u64 {
    const v2: u64 = @intFromPtr(&rodata_0);
    const v3: u32 = 0;
    const v6: u32 = rt.open(v2, v0, v3);
    const v7: u32 = 0;
    const v8: bool = rt.bvSLt(32, v6, v7);
    const v9: u64 = if (v8) blk_0: {
        const v10: u64 = rt.bvSExt(32, 64, v6);
        break :blk_0 v10;
    } else blk_1: {
        const v11: u64 = 64;
        const v12: u64 = rt.alloc(v11);
        const v13: u64 = 64;
        const v16: u64 = rt.read(v6, v12, v13);
        _ = rt.close(v6);
        const v18: u64 = 64;
        rt.free(v12, v18);
        break :blk_1 v16;
    };
    return v9;
}
-/
#guard_msgs in #zig liftedOpenReadClose.ast

end SysLean.Examples
