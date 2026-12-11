import SysLean.Lang

open SysLean

namespace OneBrc

class Layout (α : Type) where
  fields : List Nat
  store : Ptr → α → SysM Unit
  load : Ptr → SysM α

namespace Layout

def size (comptime α : Type) [Layout α] : SysLean.USize :=
  BitVec.ofNat 64 (Layout.fields α).sum

def offsets (α : Type) [Layout α] : List Nat :=
  ((Layout.fields α).foldl (fun (acc, off) w => (acc ++ [off], off + w)) ([], 0)).1

end Layout

instance : Layout U8 where
  fields := [1]
  store := Sys.store .b1
  load := Sys.load .b1

instance : Layout U16 where
  fields := [2]
  store := Sys.store .b2
  load := Sys.load .b2

instance : Layout U32 where
  fields := [4]
  store := Sys.store .b4
  load := Sys.load .b4

instance : Layout U64 where
  fields := [8]
  store := Sys.store .b8
  load := Sys.load .b8

instance : Layout Ptr where
  fields := [Target.size.bytes]
  store := Sys.store Target.size
  load := Sys.load Target.size

def storePair {comptime α β : Type} [Layout α] [Layout β] (p : Ptr) (x : α × β) : SysM Unit := do
  Layout.store p x.1
  Layout.store (p + Layout.size α) x.2

def loadPair (comptime α β : Type) [Layout α] [Layout β] (p : Ptr) : SysM (α × β) := do
  let a ← Layout.load (α := α) p
  let b ← Layout.load (α := β) (p + Layout.size α)
  pure (a, b)

instance {α β : Type} [Layout α] [Layout β] : Layout (α × β) where
  fields := Layout.fields α ++ Layout.fields β
  store := storePair
  load := loadPair α β

end OneBrc
