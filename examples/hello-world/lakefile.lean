import Lake
open Lake DSL

package "hello-world" where
  version := v!"0.1.0"

require "sys-lean" from "../.."

@[default_target]
lean_exe "hello-world" where
  root := `Main
