import Lake
open Lake DSL

package "sys-lean" where
  version := v!"0.1.0"

require freigen from "../temp-introspect/freigen"

input_file rtZig where
  path := "SysLean/Compiler/rt.zig"

input_file runnerZig where
  path := "Tests/runner.zig"

@[default_target]
lean_lib «SysLean» where
  needs := #[rtZig]

lean_lib «Tests» where
  needs := #[runnerZig]

@[test_driver]
lean_exe «tests» where
  root := `Tests.Zig
  needs := #[runnerZig]
