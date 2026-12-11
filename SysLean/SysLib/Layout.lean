import SysLean.SysLib.Program

namespace SysLean

def alignUp (n align : Nat) : Nat :=
  (n + align - 1) / align * align

class Layout (α : Type) where
  size : Nat
  align : Nat
  load : Ptr → SysM α
  store : Ptr → α → SysM Unit

namespace Layout

def structAlign (fields : List (Nat × Nat)) : Nat :=
  fields.foldl (fun a f => max a f.2) 1

def fieldOffsets (fields : List (Nat × Nat)) : List Nat :=
  (fields.foldl (fun acc f => (acc.1 ++ [alignUp acc.2 f.2], alignUp acc.2 f.2 + f.1)) (([] : List Nat), 0)).1

def structSize (fields : List (Nat × Nat)) : Nat :=
  alignUp (fields.foldl (fun pos f => alignUp pos f.2 + f.1) 0) (structAlign fields)

@[sys_fn] def sizeOf (comptime α : Type) [Layout α] : USize :=
  BitVec.ofNat Target.usizeBits (Layout.size α)

@[sys_fn] def offsetOf (comptime fields : List (Nat × Nat)) (comptime i : Nat) : USize :=
  BitVec.ofNat Target.usizeBits ((fieldOffsets fields).getD i 0)

end Layout

@[sys_fn] def loadBool (p : Ptr) : SysM Bool := do
  let v ← Sys.load .b8 p
  pure !(v == 0)

@[sys_fn] def storeBool (p : Ptr) (b : Bool) : SysM Unit :=
  if b then Sys.store .b8 p 1 else Sys.store .b8 p 0

@[sys_fn] def loadUnit (_ : Ptr) : SysM Unit :=
  pure ()

@[sys_fn] def storeUnit (_ : Ptr) (_ : Unit) : SysM Unit :=
  pure ()

instance : Layout (BitVec 8) where
  size := 1
  align := 1
  load := Sys.load .b8
  store := Sys.store .b8

instance : Layout (BitVec 16) where
  size := 2
  align := 2
  load := Sys.load .b16
  store := Sys.store .b16

instance : Layout (BitVec 32) where
  size := 4
  align := 4
  load := Sys.load .b32
  store := Sys.store .b32

instance : Layout (BitVec 64) where
  size := 8
  align := 8
  load := Sys.load .b64
  store := Sys.store .b64

instance : Layout (BitVec 128) where
  size := 16
  align := 16
  load := Sys.load .b128
  store := Sys.store .b128

instance : Layout (BitVec 256) where
  size := 32
  align := 32
  load := Sys.load .b256
  store := Sys.store .b256

instance : Layout Bool where
  size := 1
  align := 1
  load := loadBool
  store := storeBool

instance : Layout Unit where
  size := 0
  align := 1
  load := loadUnit
  store := storeUnit

@[sys_fn] def loadProd {comptime α β : Type} [Layout α] [Layout β] (p : Ptr) : SysM (α × β) := do
  let a ← Layout.load (α := α) (p + Layout.offsetOf [(Layout.size α, Layout.align α), (Layout.size β, Layout.align β)] 0)
  let b ← Layout.load (α := β) (p + Layout.offsetOf [(Layout.size α, Layout.align α), (Layout.size β, Layout.align β)] 1)
  pure (a, b)

@[sys_fn] def storeProd {comptime α β : Type} [Layout α] [Layout β] (p : Ptr) (x : α × β) : SysM Unit := do
  Layout.store (p + Layout.offsetOf [(Layout.size α, Layout.align α), (Layout.size β, Layout.align β)] 0) x.1
  Layout.store (p + Layout.offsetOf [(Layout.size α, Layout.align α), (Layout.size β, Layout.align β)] 1) x.2

instance {α β : Type} [Layout α] [Layout β] : Layout (α × β) where
  size := Layout.structSize [(Layout.size α, Layout.align α), (Layout.size β, Layout.align β)]
  align := Layout.structAlign [(Layout.size α, Layout.align α), (Layout.size β, Layout.align β)]
  load := loadProd
  store := storeProd

end SysLean
