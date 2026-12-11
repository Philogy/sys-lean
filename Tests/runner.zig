const std = @import("std");
const entryAdd4 = @import("entryAdd4.zig");
const bumpNonZero = @import("bumpNonZero.zig");
const memRoundtrip = @import("memRoundtrip.zig");
const callMixTriple = @import("callMixTriple.zig");
const refProgram = @import("refProgram.zig");
const structProgram = @import("structProgram.zig");
const vecProgram = @import("vecProgram.zig");
const vecStructProgram = @import("vecStructProgram.zig");
const reallocProgram = @import("reallocProgram.zig");

test "multi-arg register call and wrapping" {
    try std.testing.expectEqual(@as(u64, 1235), entryAdd4.syslean_main(1000, 200, 30, 4));
    try std.testing.expectEqual(@as(u64, 0), entryAdd4.syslean_main(std.math.maxInt(u64), 0, 0, 0));
}

test "Prop-erased 1-field struct" {
    try std.testing.expectEqual(@as(u8, 42), bumpNonZero.syslean_main(41));
    try std.testing.expectEqual(@as(u8, 0), bumpNonZero.syslean_main(255));
}

test "unpacked 3-field struct register call" {
    try std.testing.expectEqual(@as(u64, 136), callMixTriple.syslean_main(100, 25, 10));
}

test "heap alloc/store/load/free roundtrip" {
    try std.testing.expectEqual(@as(u8, 0xAB), memRoundtrip.syslean_main(0xAB));
}

test "SysLib Ref load/store/offset, Ref of Ref, Bool and pair layouts" {
    try std.testing.expectEqual(@as(u64, 66), refProgram.syslean_main(10));
    const big: u64 = std.math.maxInt(u64) - 1;
    try std.testing.expectEqual(big *% 5 +% 16, refProgram.syslean_main(big));
}

test "SysLib derived struct layouts and field refs" {
    try std.testing.expectEqual(@as(u64, 4 * 1000 + 94), structProgram.syslean_main(1000));
    const big: u64 = 0x0123456789abcdef;
    try std.testing.expectEqual(big *% 4 +% 94, structProgram.syslean_main(big));
}

test "SysLib Vec push grows past its capacity, get and set" {
    try std.testing.expectEqual(@as(u64, 100002), vecProgram.syslean_main(2));
    try std.testing.expectEqual(@as(u64, 106004), vecProgram.syslean_main(3));
    try std.testing.expectEqual(@as(u64, 232016), vecProgram.syslean_main(10));
    var sum: u64 = 100;
    var i: u64 = 2;
    while (i < 1000) : (i += 1) sum += i * 3;
    try std.testing.expectEqual(sum * 1000 + 1024, vecProgram.syslean_main(1000));
}

test "SysLib Vec of derived structs: push from empty, get, pop" {
    try std.testing.expectEqual(@as(u64, 2 * 50 + 1021), vecStructProgram.syslean_main(50));
}

test "SysLib realloc, copyBytes and fillBytes" {
    try std.testing.expectEqual(@as(u64, 2 * 13 + 26), reallocProgram.syslean_main(13));
    try std.testing.expectEqual(@as(u64, 2 * 100 + 26), reallocProgram.syslean_main(100));
    try std.testing.expectEqual(@as(u64, 2 * 300 + 26), reallocProgram.syslean_main(300));
}
