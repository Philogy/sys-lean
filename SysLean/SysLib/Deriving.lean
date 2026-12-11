import SysLean.SysLib.Ref

open Lean Elab Command Meta Term

namespace SysLean

structure LayoutField where
  name : Name
  type : Term

def delabFullNames (e : Expr) : TermElabM Term :=
  withOptions (fun o => o.setBool `pp.fullNames true) (PrettyPrinter.delab e)

def mkLayoutInstance (declName : Name) : CommandElabM Unit := do
  let indVal ← getConstInfoInduct declName
  let ctorVal ← getConstInfoCtor indVal.ctors[0]!
  let (params, fields) ← liftTermElabM do
    forallBoundedTelescope ctorVal.type indVal.numParams fun ps rest => do
      let params ← ps.mapM fun p => do
        let d ← p.fvarId!.getDecl
        unless d.binderInfo.isExplicit || d.binderInfo.isImplicit do
          throwError "deriving Layout: unsupported parameter `{d.userName}` of `{declName}`"
        return (d.userName, ← delabFullNames d.type, (← whnf d.type).isType)
      forallTelescope rest fun xs _ => do
        let fields ← xs.mapM fun x => do
          let d ← x.fvarId!.getDecl
          if ← isProp d.type then
            throwError "deriving Layout: field `{d.userName}` of `{declName}` is a proof"
          if xs.any fun y => d.type.containsFVar y.fvarId! then
            throwError "deriving Layout: the type of field `{d.userName}` of `{declName}` depends on another field"
          return ({ name := d.userName, type := ← delabFullNames d.type } : LayoutField)
        return (params, fields)
  let sId := mkCIdent declName
  let pIds := params.map fun (n, _, _) => mkIdent n
  let selfTy ← `(@$sId $pIds*)
  let implicitBinders ← params.mapM fun (n, t, _) => `(bracketedBinder| {$(mkIdent n) : $t})
  let comptimeBinders ← params.mapM fun (n, t, _) =>
    `(bracketedBinder| {$(mkIdent `comptime) $(mkIdent n) : $t})
  let instBinders ← (params.filter (·.2.2)).mapM fun (n, _, _) =>
    `(bracketedBinder| [$(mkCIdent ``Layout) $(mkIdent n)])
  let binders := implicitBinders ++ instBinders
  let fnBinders := comptimeBinders ++ instBinders
  let descs ← fields.mapM fun f =>
    `(($(mkCIdent ``Layout.size) $(f.type), $(mkCIdent ``Layout.align) $(f.type)))
  let offs ← (Array.range fields.size).mapM fun i =>
    `($(mkCIdent ``Layout.offsetOf) [$descs,*] $(quote i))
  let loadName := declName ++ `layoutLoad
  let storeName := declName ++ `layoutStore
  let xs ← fields.mapM fun f => liftCoreM (mkFreshUserName f.name)
  let mut loadElems : Array (TSyntax `doElem) := #[]
  for h : i in [:fields.size] do
    let f := fields[i]
    loadElems := loadElems.push (← `(doElem| let $(mkIdent xs[i]!) : $(f.type) ← ($(mkCIdent ``Layout.load) (α := $(f.type)) (p + $(offs[i]!)))))
  loadElems := loadElems.push (← `(doElem| pure ⟨$(xs.map mkIdent),*⟩))
  let mut storeElems : Array (TSyntax `doElem) := #[]
  for h : i in [:fields.size] do
    let f := fields[i]
    storeElems := storeElems.push (← `(doElem| ($(mkCIdent ``Layout.store) (α := $(f.type)) (p + $(offs[i]!)) ($(mkCIdent (declName ++ f.name)) x))))
  if storeElems.isEmpty then
    storeElems := storeElems.push (← `(doElem| pure ()))
  elabCommand (← `(@[sys_fn] def $(mkIdent (`_root_ ++ loadName)) $fnBinders* (p : $(mkCIdent ``Ptr)) :
      $(mkCIdent ``SysM) $selfTy := do $[$loadElems:doElem]*))
  elabCommand (← `(@[sys_fn] def $(mkIdent (`_root_ ++ storeName)) $fnBinders* (p : $(mkCIdent ``Ptr)) (x : $selfTy) :
      $(mkCIdent ``SysM) Unit := do $[$storeElems:doElem]*))
  elabCommand (← `(instance $binders:bracketedBinder* : $(mkCIdent ``Layout) $selfTy where
      size := $(mkCIdent ``Layout.structSize) [$descs,*]
      align := $(mkCIdent ``Layout.structAlign) [$descs,*]
      load := $(mkCIdent loadName)
      store := $(mkCIdent storeName)))
  for h : i in [:fields.size] do
    let f := fields[i]
    let refName := declName ++ `Ref ++ f.name
    elabCommand (← `(@[inline] def $(mkIdent (`_root_ ++ refName)) $binders* (r : $(mkCIdent ``Ref) $selfTy) :
        $(mkCIdent ``Ref) $(f.type) := ⟨r.addr + $(offs[i]!)⟩))

def mkLayoutHandler (declNames : Array Name) : CommandElabM Bool := do
  unless declNames.all (isStructure (← getEnv)) do return false
  for n in declNames do mkLayoutInstance n
  return true

initialize registerDerivingHandler ``Layout mkLayoutHandler

end SysLean
