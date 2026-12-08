import Lake
open Lake DSL

package "sys-lean" where
  version := v!"0.1.0"

@[default_target]
lean_lib «SysLean» where
  -- add library configuration options here
