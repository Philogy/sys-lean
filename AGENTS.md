# Guidelines

- **No comments**: Do not write any comments in code (`--`, `/- ... -/`, `/-! ... -/`, `/-- ... -/`), unless explicitly asked.
- **Native Lean types and names**: Use native Lean types and names directly (e.g., `Except` rather than a `Result` wrapper). Do not add unnecessary wrapper types or aliases.
- **Minimal foundational primitives**: Base effects should model the simplest accurate low-level OS/hardware contract with no hidden runtime shims (e.g. no hidden allocations or copies in syscalls); build higher-level abstractions in SysLean user space.
- **Exact semantic preservation**: Generated Zig must preserve Lean's exact operational semantics (including total/wrapping `BitVec` behavior).
- **Transparent lowering**: The Freigen → Zig translation must be simple and predictable for a systems programmer; flag or reject anything non-trivial or with surprising performance implications instead of silently working around it.
