import SysLean.Lang
import SysLean.Compiler

open Freigen
open SysLean

namespace SysLean.Examples.Features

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
  len : USize

def utf8Len (comptime s : String) : USize :=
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

/-- info: 'SysLean.Examples.Features.liftedHelloWithSlice.cert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms liftedHelloWithSlice.cert

def writeBanner (comptime tag : String) (fd : Fd) : SysM ISize := do
  let ptr ← Sys.staticAlloc tag.toUTF8
  Sys.write fd ptr (utf8Len tag)

def monomorphDemo (fd : Fd) : SysM ISize := do
  let a ← writeBanner "ok\n" fd
  let b ← writeBanner "ok\n" fd
  let c ← writeBanner "err\n" fd
  pure (a + b + c)

lift_program liftedMonomorphDemo := monomorphDemo via Lang.lift using [writeBanner, utf8Len]

example : progDefCount liftedMonomorphDemo.ast = 2 := rfl
example : progCallCount liftedMonomorphDemo.ast = 3 := rfl

/-- info: 'SysLean.Examples.Features.liftedMonomorphDemo.cert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms liftedMonomorphDemo.cert

structure NonZeroU8 where
  val : U8
  nonzero : val ≠ 0

def bumpNonZero (x : NonZeroU8) : SysM U8 :=
  pure (x.val + 1)

lift_program liftedBumpNonZero := bumpNonZero via Lang.lift

example : progDefCount liftedBumpNonZero.ast = 0 := rfl

/-- info: 'SysLean.Examples.Features.liftedBumpNonZero.cert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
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
        let b ← Sys.load buf
        Sys.free buf 1
        pure (Option.some b)

lift_program liftedReadFirstByte := readFirstByte via Lang.lift using [openOrErr]

example : progDefCount liftedReadFirstByte.ast = 1 := rfl

/-- info: 'SysLean.Examples.Features.liftedReadFirstByte.cert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms liftedReadFirstByte.cert

def badComptimeCapture (x : U8) : SysM Ptr :=
  Sys.staticAlloc ⟨#[x.toNat.toUInt8]⟩

/-- error: lift: comptime parameter `bytes` of `SysLean.Sys.staticAlloc` cannot depend on runtime variable `x`
  { data := #[(BitVec.toNat x).toUInt8] } -/
#guard_msgs in
lift_program liftedBadComptimeCapture := badComptimeCapture via Lang.lift

/--
info: const S0 = struct { _0: u64, _1: u64 };

const rodata_0 = [_]u8{ 104, 101, 108, 108, 111, 32, 119, 111, 114, 108, 100, 10 };

fn f0(v1: void) S0 {
    _ = v1;
    const v3: u64 = @intFromPtr(&rodata_0);
    const v4: u64 = 12;
    const v5: S0 = S0{ ._0 = v3, ._1 = v4 };
    return v5;
}

pub fn syslean_main(v6: void) noreturn {
    _ = v6;
    const v7: void = {};
    const v8: S0 = f0(v7);
    const v9: u32 = 1;
    const v10: u64 = v8._0;
    const v11: u64 = v8._1;
    const v13: u64 = rt.write(v9, v10, v11);
    const v14: u64 = 0;
    const v15: bool = rt.bvSLt(64, v13, v14);
    if (v15) {
        const v17: u64 = 0 -% v13;
        const v18: u32 = rt.bvCast(64, 32, v17);
        rt.exit(v18);
    } else {
        const v20: u32 = 0;
        rt.exit(v20);
    }
}

pub fn main() void {
    syslean_main({});
}
-/
#guard_msgs in #zig liftedHelloWithSlice.ast

/--
info: const rodata_0 = [_]u8{ 111, 107, 10 };

const rodata_1 = [_]u8{ 101, 114, 114, 10 };

fn f0(v1: u32) u64 {
    const v3: u64 = @intFromPtr(&rodata_0);
    const v4: u64 = 3;
    const v6: u64 = rt.write(v1, v3, v4);
    return v6;
}

fn f7(v8: u32) u64 {
    const v10: u64 = @intFromPtr(&rodata_1);
    const v11: u64 = 4;
    const v13: u64 = rt.write(v8, v10, v11);
    return v13;
}

pub fn syslean_main(v14: u32) u64 {
    const v15: u64 = f0(v14);
    const v16: u64 = f0(v14);
    const v17: u64 = f7(v14);
    const v18: u64 = v15 +% v16;
    const v19: u64 = v18 +% v17;
    return v19;
}
-/
#guard_msgs in #zig liftedMonomorphDemo.ast

/--
info: pub fn syslean_main(v0: u8) u8 {
    const v1: u8 = v0;
    const v2: u8 = 1;
    const v3: u8 = v1 +% v2;
    return v3;
}
-/
#guard_msgs in #zig liftedBumpNonZero.ast

/--
info: const U0 = union(enum) { _0: u32, _1: u32 };

const U1 = union(enum) { _0: void, _1: u8 };

const rodata_0 = [_]u8{ 105, 110, 112, 117, 116, 46, 116, 120, 116, 0 };

fn f0(v1: u32) U0 {
    const v3: u64 = @intFromPtr(&rodata_0);
    const v4: u32 = 0;
    const v6: u32 = rt.open(v3, v1, v4);
    const v7: u32 = 0;
    const v8: bool = rt.bvSLt(32, v6, v7);
    const v9: U0 = if (v8) blk_0: {
        const v10: u32 = 0 -% v6;
        const v11: U0 = U0{ ._0 = v10 };
        break :blk_0 v11;
    } else blk_1: {
        const v12: U0 = U0{ ._1 = v6 };
        break :blk_1 v12;
    };
    return v9;
}

pub fn syslean_main(v13: u32) U1 {
    const v14: U0 = f0(v13);
    const v15: U1 = switch (v14) {
        ._0 => blk_2: {
            const v17: void = {};
            const v18: U1 = U1{ ._0 = v17 };
            break :blk_2 v18;
        },
        ._1 => |v19| blk_3: {
            const v20: u64 = 1;
            const v21: u64 = rt.alloc(v20);
            const v22: u64 = 1;
            const v24: u64 = rt.read(v19, v21, v22);
            _ = rt.close(v19);
            const v26: u64 = 1;
            const v27: bool = rt.bvSLt(64, v24, v26);
            const v28: U1 = if (v27) blk_4: {
                const v29: u64 = 1;
                rt.free(v21, v29);
                const v32: void = {};
                const v33: U1 = U1{ ._0 = v32 };
                break :blk_4 v33;
            } else blk_5: {
                const v34: u8 = rt.load(v21);
                const v35: u64 = 1;
                rt.free(v21, v35);
                const v38: U1 = U1{ ._1 = v34 };
                break :blk_5 v38;
            };
            break :blk_3 v28;
        },
    };
    return v15;
}
-/
#guard_msgs in #zig liftedReadFirstByte.ast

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

inductive Never where

def absurdU64 (n : Never) : SysM U64 :=
  nomatch n

lift_program liftedAbsurdU64 := absurdU64 via Lang.lift

def maybeFree (p : Option Ptr) : SysM Unit := do
  match p with
  | Option.none => pure ()
  | Option.some ptr => Sys.free ptr 8

lift_program liftedMaybeFree := maybeFree via Lang.lift

/--
info: fn f0(v2: u64, v3: u32, v4: u8) u64 {
    const v5: u64 = rt.bvCast(32, 64, v3);
    const v6: u64 = v2 +% v5;
    const v7: u64 = rt.bvCast(8, 64, v4);
    const v8: u64 = v6 +% v7;
    return v8;
}

pub fn syslean_main(v10: u64, v11: u32, v12: u8) u64 {
    const v14: u64 = f0(v10, v11, v12);
    const v15: u64 = 1;
    const v16: u64 = v14 +% v15;
    return v16;
}
-/
#guard_msgs in #zig liftedCallMixTriple.ast

/--
info: pub fn syslean_main(v0: rt.Empty) u64 {
    switch (v0) {}
}
-/
#guard_msgs in #zig liftedAbsurdU64.ast

/--
info: const U0 = union(enum) { _0: void, _1: u64 };

pub fn syslean_main(v0: U0) void {
    const v1: void = switch (v0) {
        ._0 => blk_0: {
            const v3: void = {};
            break :blk_0 v3;
        },
        ._1 => |v4| blk_1: {
            const v5: u64 = 8;
            const v7: void = rt.free(v4, v5);
            break :blk_1 v7;
        },
    };
    return v1;
}
-/
#guard_msgs in #zig liftedMaybeFree.ast

def add4 (a : U64) (b : U32) (c : U16) (d : U8) : SysM U64 :=
  pure (a + b.setWidth 64 + c.setWidth 64 + d.setWidth 64)

def entryAdd4 (a : U64) (b : U32) (c : U16) (d : U8) : SysM U64 := do
  let r ← add4 a b c d
  pure (r + 1)

lift_program liftedEntryAdd4 := entryAdd4 via Lang.lift using [add4]

example : progDefCount liftedEntryAdd4.ast = 1 := rfl
example : progCallCount liftedEntryAdd4.ast = 1 := rfl

/-- info: 'SysLean.Examples.Features.liftedEntryAdd4.cert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms liftedEntryAdd4.cert

def writeSlice (fd : Fd) (s : SliceU8) : SysM ISize :=
  Sys.write fd s.ptr s.len

def writePairOfSlices (comptime header : String) (fd : Fd) (body : SliceU8) : SysM ISize := do
  let hdr ← staticSlice header ()
  let a ← writeSlice fd hdr
  let b ← writeSlice fd body
  pure (a + b)

def sendTwo (fd : Fd) (body : SliceU8) : SysM ISize := do
  let x ← writePairOfSlices ">> " fd body
  let y ← writePairOfSlices ">> " fd body
  pure (x + y)

lift_program liftedSendTwo := sendTwo via Lang.lift using [writePairOfSlices, staticSlice, utf8Len, writeSlice]

example : progDefCount liftedSendTwo.ast = 3 := rfl

/-- info: 'SysLean.Examples.Features.liftedSendTwo.cert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms liftedSendTwo.cert

/--
info: fn f0(v2: u64, v3: u32, v4: u16, v5: u8) u64 {
    const v6: u64 = rt.bvCast(32, 64, v3);
    const v7: u64 = v2 +% v6;
    const v8: u64 = rt.bvCast(16, 64, v4);
    const v9: u64 = v7 +% v8;
    const v10: u64 = rt.bvCast(8, 64, v5);
    const v11: u64 = v9 +% v10;
    return v11;
}

pub fn syslean_main(v13: u64, v14: u32, v15: u16, v16: u8) u64 {
    const v18: u64 = f0(v13, v14, v15, v16);
    const v19: u64 = 1;
    const v20: u64 = v18 +% v19;
    return v20;
}
-/
#guard_msgs in #zig liftedEntryAdd4.ast

/--
info: const S0 = struct { _0: u64, _1: u64 };

const rodata_0 = [_]u8{ 62, 62, 32 };

fn f0(v2: u32, v3: S0) u64 {
    const v4: u64 = v3._0;
    const v5: u64 = v3._1;
    const v7: u64 = rt.write(v2, v4, v5);
    return v7;
}

fn f8(v9: void) S0 {
    _ = v9;
    const v11: u64 = @intFromPtr(&rodata_0);
    const v12: u64 = 3;
    const v13: S0 = S0{ ._0 = v11, ._1 = v12 };
    return v13;
}

fn f14(v16: u32, v17: S0) u64 {
    const v18: void = {};
    const v19: S0 = f8(v18);
    const v21: u64 = f0(v16, v19);
    const v23: u64 = f0(v16, v17);
    const v24: u64 = v21 +% v23;
    return v24;
}

pub fn syslean_main(v26: u32, v27: S0) u64 {
    const v29: u64 = f14(v26, v27);
    const v31: u64 = f14(v26, v27);
    const v32: u64 = v29 +% v31;
    return v32;
}
-/
#guard_msgs in #zig liftedSendTwo.ast

end SysLean.Examples.Features
