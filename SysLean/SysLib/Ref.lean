import SysLean.SysLib.Layout

namespace SysLean

structure Ref (α : Type) where
  addr : Ptr

namespace Ref

@[inline] def null {α : Type} : Ref α :=
  ⟨0⟩

@[inline] def cast {α β : Type} (r : Ref α) : Ref β :=
  ⟨r.addr⟩

@[inline] def offset {α : Type} [Layout α] (r : Ref α) (i : USize) : Ref α :=
  ⟨r.addr + i * Layout.sizeOf α⟩

@[sys_fn] def load {comptime α : Type} [Layout α] (r : Ref α) : SysM α :=
  Layout.load r.addr

@[sys_fn] def store {comptime α : Type} [Layout α] (r : Ref α) (x : α) : SysM Unit :=
  Layout.store r.addr x

@[sys_fn] def alloc (comptime α : Type) [Layout α] (n : USize) : SysM (Ref α) := do
  let p ← Sys.alloc (n * Layout.sizeOf α)
  pure ⟨p⟩

@[sys_fn] def free {comptime α : Type} [Layout α] (r : Ref α) (n : USize) : SysM Unit :=
  Sys.free r.addr (n * Layout.sizeOf α)

@[sys_fn] def loadRef {comptime α : Type} (p : Ptr) : SysM (Ref α) := do
  let a ← Sys.load .b64 p
  pure ⟨a⟩

@[sys_fn] def storeRef {comptime α : Type} (p : Ptr) (r : Ref α) : SysM Unit :=
  Sys.store .b64 p r.addr

end Ref

instance {α : Type} : Layout (Ref α) where
  size := Target.ptrBytes
  align := Target.ptrBytes
  load := Ref.loadRef
  store := Ref.storeRef

end SysLean
