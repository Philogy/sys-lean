const std = @import("std");
const entryAdd4 = @import("entryAdd4.zig");
const bumpNonZero = @import("bumpNonZero.zig");
const memRoundtrip = @import("memRoundtrip.zig");
const callMixTriple = @import("callMixTriple.zig");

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
