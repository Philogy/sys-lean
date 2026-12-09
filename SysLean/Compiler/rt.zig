const std = @import("std");

pub fn Pair(comptime A: type, comptime B: type) type {
    return struct { _0: A, _1: B };
}

pub fn bvUDiv(comptime n: u16, a: @Int(.unsigned, n), b: @Int(.unsigned, n)) @Int(.unsigned, n) {
    if (b == 0) return 0;
    return a / b;
}

pub fn bvUMod(comptime n: u16, a: @Int(.unsigned, n), b: @Int(.unsigned, n)) @Int(.unsigned, n) {
    if (b == 0) return a;
    return a % b;
}

pub fn bvSDiv(comptime n: u16, a: @Int(.unsigned, n), b: @Int(.unsigned, n)) @Int(.unsigned, n) {
    if (b == 0) return 0;
    const S = @Int(.signed, n);
    const sa: S = @bitCast(a);
    const sb: S = @bitCast(b);
    if (sa == std.math.minInt(S) and sb == -1) return @bitCast(sa);
    return @bitCast(@divTrunc(sa, sb));
}

pub fn bvSRem(comptime n: u16, a: @Int(.unsigned, n), b: @Int(.unsigned, n)) @Int(.unsigned, n) {
    if (b == 0) return a;
    const S = @Int(.signed, n);
    const sa: S = @bitCast(a);
    const sb: S = @bitCast(b);
    if (sa == std.math.minInt(S) and sb == -1) return 0;
    return @bitCast(@rem(sa, sb));
}

pub fn bvSMod(comptime n: u16, a: @Int(.unsigned, n), b: @Int(.unsigned, n)) @Int(.unsigned, n) {
    if (b == 0) return a;
    const S = @Int(.signed, n);
    const sa: S = @bitCast(a);
    const sb: S = @bitCast(b);
    if (sa == std.math.minInt(S) and sb == -1) return 0;
    if (sb > 0) return @bitCast(@mod(sa, sb));
    const r = @rem(sa, sb);
    if (r == 0 or r < 0) return @bitCast(r);
    return @bitCast(r + sb);
}

pub fn bvShl(comptime n: u16, a: @Int(.unsigned, n), b: @Int(.unsigned, n)) @Int(.unsigned, n) {
    if (b >= n) return 0;
    return a << @intCast(b);
}

pub fn bvUShr(comptime n: u16, a: @Int(.unsigned, n), b: @Int(.unsigned, n)) @Int(.unsigned, n) {
    if (b >= n) return 0;
    return a >> @intCast(b);
}

pub fn bvSShr(comptime n: u16, a: @Int(.unsigned, n), b: @Int(.unsigned, n)) @Int(.unsigned, n) {
    const S = @Int(.signed, n);
    const sa: S = @bitCast(a);
    if (b >= n) return if (sa < 0) ~@as(@Int(.unsigned, n), 0) else 0;
    return @bitCast(sa >> @intCast(b));
}

pub fn bvSLt(comptime n: u16, a: @Int(.unsigned, n), b: @Int(.unsigned, n)) bool {
    const S = @Int(.signed, n);
    return @as(S, @bitCast(a)) < @as(S, @bitCast(b));
}

pub fn bvSLe(comptime n: u16, a: @Int(.unsigned, n), b: @Int(.unsigned, n)) bool {
    const S = @Int(.signed, n);
    return @as(S, @bitCast(a)) <= @as(S, @bitCast(b));
}

pub fn bvCast(comptime n: u16, comptime m: u16, a: @Int(.unsigned, n)) @Int(.unsigned, m) {
    if (m <= n) return @truncate(a);
    return @as(@Int(.unsigned, m), a);
}

pub fn bvSExt(comptime n: u16, comptime m: u16, a: @Int(.unsigned, n)) @Int(.unsigned, m) {
    const Sn = @Int(.signed, n);
    const Sm = @Int(.signed, m);
    const sa: Sn = @bitCast(a);
    if (m <= n) return @bitCast(@as(Sm, @truncate(sa)));
    return @bitCast(@as(Sm, sa));
}

pub fn alloc(size: u64) u64 {
    const ptr = std.c.malloc(@intCast(size)) orelse return 0;
    return @intFromPtr(ptr);
}

pub fn free(ptr: u64, size: u64) void {
    _ = size;
    if (ptr == 0) return;
    std.c.free(@ptrFromInt(ptr));
}

pub fn load(ptr: u64) u8 {
    return @as(*const u8, @ptrFromInt(ptr)).*;
}

pub fn store(ptr: u64, val: u8) void {
    @as(*u8, @ptrFromInt(ptr)).* = val;
}

pub fn read(fd: u32, buf: u64, len: u64) u64 {
    const rc = std.posix.system.read(@bitCast(fd), @ptrFromInt(buf), @intCast(len));
    const err = std.c.errno(rc);
    if (err != .SUCCESS) return @bitCast(-@as(i64, @intFromEnum(err)));
    return @intCast(rc);
}

pub fn write(fd: u32, buf: u64, len: u64) u64 {
    const rc = std.posix.system.write(@bitCast(fd), @ptrFromInt(buf), @intCast(len));
    const err = std.c.errno(rc);
    if (err != .SUCCESS) return @bitCast(-@as(i64, @intFromEnum(err)));
    return @intCast(rc);
}

pub fn open(path: u64, flags: u32, mode: u32) u32 {
    const path_z: [*:0]const u8 = @ptrFromInt(path);
    const o_flags: std.posix.O = @bitCast(flags);
    const rc = std.posix.system.open(path_z, o_flags, @intCast(mode));
    const err = std.c.errno(rc);
    if (err != .SUCCESS) return @bitCast(-@as(i32, @intFromEnum(err)));
    return @intCast(rc);
}

pub fn close(fd: u32) u32 {
    const rc = std.posix.system.close(@bitCast(fd));
    const err = std.c.errno(rc);
    if (err != .SUCCESS) return @bitCast(-@as(i32, @intFromEnum(err)));
    return 0;
}

pub fn exit(code: u32) noreturn {
    std.c._exit(@bitCast(code));
}
