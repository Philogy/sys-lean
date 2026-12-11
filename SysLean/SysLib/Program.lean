import SysLean.Lang.Lift

open Lean Elab Command Meta

namespace SysLean

initialize sysFnAttr : TagAttribute ←
  registerTagAttribute `sys_fn "a SysLean function, lifted by `sys_program` wherever an entry point reaches it"

def isLibraryDecl (env : Environment) (c : Name) : Bool :=
  match env.getModuleIdxFor? c with
  | some idx =>
    match env.header.moduleNames[idx.toNat]? with
    | some mod => [`Init, `Std, `Lean, `Lake, `Freigen].contains mod.getRoot
    | none => false
  | none => false

def followsThrough (c : Name) : MetaM Bool := do
  let env ← getEnv
  if isLibraryDecl env c then return false
  if sysFnAttr.hasTag env c || isInstanceCore env c then return true
  Freigen.Ast.Macro.isInlinable c

partial def sysFnsFrom (entry : Name) : MetaM (Array Name) := do
  let rec visit (c : Name) : StateT (NameSet × Array Name) MetaM Unit := do
    if (← get).1.contains c then return
    modify fun (seen, out) => (seen.insert c, out)
    let some val := ((← getEnv).find? c).bind (·.value?) | return
    for d in val.getUsedConstants do
      if ← followsThrough d then visit d
    if sysFnAttr.hasTag (← getEnv) c && c != entry then
      modify fun (seen, out) => (seen, out.push c)
  let (_, (_, out)) ← (visit entry).run ({}, #[])
  return out

syntax (name := sysProgram) "sys_program " ident " := " ident : command

elab_rules : command
  | `(sys_program $n := $e) => do
    let entry ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo e
    let fns ← liftTermElabM <| sysFnsFrom entry
    let ids := fns.map (mkCIdentFrom e)
    elabCommand (← `(lift_program $n := $e via $(mkCIdentFrom e ``Lang.lift) using [$ids,*]))

end SysLean
