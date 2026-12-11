import Tests.Basic
import Tests.Features
import Tests.SysLib

def emitAndCompile (dir : System.FilePath) (name : String)
    {γ : SysLean.Scope} {iT oT : Freigen.Ast.DataTp SysLean.Lang.Base}
    (p : ∀ {V : SysLean.Lang.language.Tp → Type},
      Freigen.Ast.Program SysLean.Lang.language γ iT oT V) : IO Unit := do
  let zigPath := dir / s!"{name}.zig"
  SysLean.Compiler.writeZigFile zigPath p
  let out ← IO.Process.output {
    cmd := "zig"
    args := #["build-obj", "-femit-bin=" ++ (dir / s!"{name}.o").toString, zigPath.toString]
  }
  if out.exitCode != 0 then
    throw (IO.userError s!"zig build-obj failed for {name}:\n{out.stderr}")

def assertContains (name : String) (code : String) (needle : String) : IO Unit := do
  if !(code.splitOn needle).length.blt 2 then
    return
  throw (IO.userError s!"{name}: expected generated Zig to contain `{needle}`")

def assertNotContains (name : String) (code : String) (needle : String) : IO Unit := do
  if (code.splitOn needle).length < 2 then
    return
  throw (IO.userError s!"{name}: expected generated Zig not to contain `{needle}`")

def checkZigText (name : String)
    {γ : SysLean.Scope} {iT oT : Freigen.Ast.DataTp SysLean.Lang.Base}
    (p : ∀ {V : SysLean.Lang.language.Tp → Type},
      Freigen.Ast.Program SysLean.Lang.language γ iT oT V)
    (mustHave : List String) (mustNotHave : List String := []) : IO Unit := do
  match SysLean.Compiler.Zig.emit p with
  | .error e => throw (IO.userError s!"emit failed for {name}: {e}")
  | .ok code =>
      for s in mustHave do assertContains name code s
      for s in mustNotHave do assertNotContains name code s

def runnerSource : String :=
  include_str "runner.zig"

def main : IO Unit := do
  let dir : System.FilePath := ".lake/build/test-zig"
  emitAndCompile dir "memRoundtrip" Tests.Basic.liftedMemRoundtrip.ast
  emitAndCompile dir "helloWorld" Tests.Basic.liftedHelloWorld.ast
  emitAndCompile dir "openReadClose" Tests.Basic.liftedOpenReadClose.ast
  emitAndCompile dir "helloWithSlice" Tests.Features.liftedHelloWithSlice.ast
  emitAndCompile dir "monomorphDemo" Tests.Features.liftedMonomorphDemo.ast
  emitAndCompile dir "bumpNonZero" Tests.Features.liftedBumpNonZero.ast
  emitAndCompile dir "readFirstByte" Tests.Features.liftedReadFirstByte.ast
  emitAndCompile dir "callMixTriple" Tests.Features.liftedCallMixTriple.ast
  emitAndCompile dir "absurdU64" Tests.Features.liftedAbsurdU64.ast
  emitAndCompile dir "maybeFree" Tests.Features.liftedMaybeFree.ast
  emitAndCompile dir "entryAdd4" Tests.Features.liftedEntryAdd4.ast
  emitAndCompile dir "sendTwo" Tests.Features.liftedSendTwo.ast
  emitAndCompile dir "exitEarly" Tests.Features.liftedExitEarly.ast
  emitAndCompile dir "refProgram" Tests.SysLib.liftedRefProgram.ast
  emitAndCompile dir "structProgram" Tests.SysLib.liftedStructProgram.ast
  emitAndCompile dir "vecProgram" Tests.SysLib.liftedVecProgram.ast
  emitAndCompile dir "vecStructProgram" Tests.SysLib.liftedVecStructProgram.ast
  emitAndCompile dir "reallocProgram" Tests.SysLib.liftedReallocProgram.ast

  checkZigText "entryAdd4" Tests.Features.liftedEntryAdd4.ast
    ["u64, ", "u32, ", "u16, ", "u8) u64"] ["struct {"]
  checkZigText "callMixTriple" Tests.Features.liftedCallMixTriple.ast
    ["u64, ", "u32, ", "u8) u64"] ["struct {"]
  checkZigText "bumpNonZero" Tests.Features.liftedBumpNonZero.ast
    ["(v0: u8) u8"] ["struct {"]
  checkZigText "absurdU64" Tests.Features.liftedAbsurdU64.ast
    ["rt.Empty", "switch (v0) {}"] []
  checkZigText "readFirstByte" Tests.Features.liftedReadFirstByte.ast
    ["union(enum)", "switch ("] []

  let runnerPath := dir / "runner.zig"
  IO.FS.writeFile runnerPath runnerSource
  let out ← IO.Process.output {
    cmd := "zig"
    args := #["test", runnerPath.toString]
  }
  if out.exitCode != 0 then
    throw (IO.userError s!"zig test failed:\n{out.stderr}")
  IO.println "All SysLean tests passed."
