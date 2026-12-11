import SysLean.SysLib.Deriving
import SysLean.SysLib.Mem

namespace SysLean

structure Vec (α : Type) where
  ptr : Ref α
  len : USize
  cap : USize
  deriving Layout

namespace Vec

@[sys_fn] def allocFailed (_ : Unit) : SysM Empty :=
  Sys.exit 134

@[sys_fn] def new (comptime α : Type) [Layout α] (cap : USize) : SysM (Vec α) := do
  if cap == 0 then
    pure ⟨Ref.null, 0, 0⟩
  else
    let ptr ← Ref.alloc α cap
    if ptr.addr == 0 then
      nomatch ← allocFailed ()
    pure ⟨ptr, 0, cap⟩

@[sys_fn] def free {comptime α : Type} [Layout α] (v : Vec α) : SysM Unit :=
  Ref.free v.ptr v.cap

@[inline] def ref {α : Type} [Layout α] (v : Vec α) (i : USize) : Ref α :=
  v.ptr.offset i

@[sys_fn] def get {comptime α : Type} [Layout α] (v : Vec α) (i : USize) : SysM α :=
  (v.ref i).load

@[sys_fn] def set {comptime α : Type} [Layout α] (v : Vec α) (i : USize) (x : α) : SysM Unit :=
  (v.ref i).store x

@[sys_fn] def reserve {comptime α : Type} [Layout α] (v : Vec α) (cap : USize) : SysM (Vec α) := do
  if decide (cap ≤ v.cap) then
    pure v
  else
    let p ← realloc v.ptr.addr (v.cap * Layout.sizeOf α) (cap * Layout.sizeOf α)
    if p == 0 then
      nomatch ← allocFailed ()
    pure ⟨⟨p⟩, v.len, cap⟩

@[sys_fn] def grow {comptime α : Type} [Layout α] (v : Vec α) : SysM (Vec α) :=
  if v.cap == 0 then v.reserve 4 else v.reserve (v.cap * 2)

@[sys_fn] def push {comptime α : Type} [Layout α] (v : Vec α) (x : α) : SysM (Vec α) := do
  let v ← if v.len == v.cap then v.grow else pure v
  (v.ref v.len).store x
  pure ⟨v.ptr, v.len + 1, v.cap⟩

@[sys_fn] def pop {comptime α : Type} [Layout α] (v : Vec α) : SysM (Option (Vec α × α)) := do
  if v.len == 0 then
    pure none
  else
    let x ← (v.ref (v.len - 1)).load
    pure (some (⟨v.ptr, v.len - 1, v.cap⟩, x))

end Vec

end SysLean
