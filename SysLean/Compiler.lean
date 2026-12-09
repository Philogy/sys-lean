import Lean
import SysLean.Compiler.Zig

namespace SysLean.Compiler

def writeZigFile {γ : Scope} {iT oT : Freigen.Ast.DataTp Lang.Base}
    (path : System.FilePath)
    (p : ∀ {V : Lang.language.Tp → Type}, Freigen.Ast.Program Lang.language γ iT oT V) : IO Unit := do
  match Zig.emitModule p with
  | .error e => throw (IO.userError e)
  | .ok code =>
      let dir := path.parent.getD "."
      IO.FS.createDirAll dir
      IO.FS.writeFile (dir / "rt.zig") Zig.runtimeSource
      IO.FS.writeFile path code

def buildZig {γ : Scope} {iT oT : Freigen.Ast.DataTp Lang.Base}
    (p : ∀ {V : Lang.language.Tp → Type}, Freigen.Ast.Program Lang.language γ iT oT V)
    (zigArgs : List String)
    (outDir : System.FilePath := ".lake/build/zig") : IO UInt32 := do
  writeZigFile (outDir / "main.zig") p
  let child ← IO.Process.spawn {
    cmd := "zig"
    args := ("build" :: zigArgs).toArray
    stdin := .inherit
    stdout := .inherit
    stderr := .inherit
  }
  child.wait

end SysLean.Compiler

open Lean Elab Command Meta in
elab "#zig " t:term : command => do
  liftTermElabM do
    let e ← Term.elabTerm (← `(SysLean.Compiler.Zig.emit $t)) (some (mkApp2 (mkConst ``Except [0, 0]) (mkConst ``String) (mkConst ``String)))
    Term.synthesizeSyntheticMVarsNoPostponing
    let res ← unsafe Meta.evalExpr (Except String String) (mkApp2 (mkConst ``Except [0, 0]) (mkConst ``String) (mkConst ``String)) e
    match res with
    | .ok code => logInfo m!"{code}"
    | .error err => throwError err
