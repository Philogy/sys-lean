import Lake
open Lake DSL

package "sys-lean" where
  version := v!"0.1.0"

require freigen from git
  "https://github.com/reilabs/freigen" @ "main"

input_file rtZig where
  path := "SysLean/Compiler/rt.zig"

@[default_target]
lean_lib «SysLean» where
  needs := #[rtZig]
