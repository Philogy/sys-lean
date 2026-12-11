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

def storeU16 (p : Ptr) (x : U16) : SysM Unit := do
  Sys.store p (x.setWidth 8)
  Sys.store (p + 1) ((x >>> (8 : U16)).setWidth 8)

def storeU32 (p : Ptr) (x : U32) : SysM Unit := do
  Sys.store p (x.setWidth 8)
  Sys.store (p + 1) ((x >>> (8 : U32)).setWidth 8)
  Sys.store (p + 2) ((x >>> (16 : U32)).setWidth 8)
  Sys.store (p + 3) ((x >>> (24 : U32)).setWidth 8)

def storeU64 (p : Ptr) (x : U64) : SysM Unit := do
  Sys.store p (x.setWidth 8)
  Sys.store (p + 1) ((x >>> (8 : U64)).setWidth 8)
  Sys.store (p + 2) ((x >>> (16 : U64)).setWidth 8)
  Sys.store (p + 3) ((x >>> (24 : U64)).setWidth 8)
  Sys.store (p + 4) ((x >>> (32 : U64)).setWidth 8)
  Sys.store (p + 5) ((x >>> (40 : U64)).setWidth 8)
  Sys.store (p + 6) ((x >>> (48 : U64)).setWidth 8)
  Sys.store (p + 7) ((x >>> (56 : U64)).setWidth 8)

def loadU16 (p : Ptr) : SysM U16 := do
  let b0 ← Sys.load p
  let b1 ← Sys.load (p + 1)
  pure (b0.setWidth 16 ||| (b1.setWidth 16 <<< (8 : U16)))

def loadU32 (p : Ptr) : SysM U32 := do
  let b0 ← Sys.load p
  let b1 ← Sys.load (p + 1)
  let b2 ← Sys.load (p + 2)
  let b3 ← Sys.load (p + 3)
  pure (b0.setWidth 32 ||| (b1.setWidth 32 <<< (8 : U32)) |||
    (b2.setWidth 32 <<< (16 : U32)) ||| (b3.setWidth 32 <<< (24 : U32)))

def loadU64 (p : Ptr) : SysM U64 := do
  let b0 ← Sys.load p
  let b1 ← Sys.load (p + 1)
  let b2 ← Sys.load (p + 2)
  let b3 ← Sys.load (p + 3)
  let b4 ← Sys.load (p + 4)
  let b5 ← Sys.load (p + 5)
  let b6 ← Sys.load (p + 6)
  let b7 ← Sys.load (p + 7)
  pure (b0.setWidth 64 ||| (b1.setWidth 64 <<< (8 : U64)) |||
    (b2.setWidth 64 <<< (16 : U64)) ||| (b3.setWidth 64 <<< (24 : U64)) |||
    (b4.setWidth 64 <<< (32 : U64)) ||| (b5.setWidth 64 <<< (40 : U64)) |||
    (b6.setWidth 64 <<< (48 : U64)) ||| (b7.setWidth 64 <<< (56 : U64)))

instance : Layout U8 where
  fields := [1]
  store := Sys.store
  load := Sys.load

instance : Layout U16 where
  fields := [2]
  store := storeU16
  load := loadU16

instance : Layout U32 where
  fields := [4]
  store := storeU32
  load := loadU32

instance : Layout U64 where
  fields := [8]
  store := storeU64
  load := loadU64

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
