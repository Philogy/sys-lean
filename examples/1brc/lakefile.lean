import Lake
open Lake DSL

package "1brc" where
  version := v!"0.1.0"

require "sys-lean" from "../.."

lean_lib «OneBrc»

@[default_target]
lean_exe "1brc" where
  root := `Main
