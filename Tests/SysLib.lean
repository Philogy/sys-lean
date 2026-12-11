import SysLean

open SysLean

namespace Tests.SysLib

example : Layout.size U8 = 1 ∧ Layout.align U8 = 1 := ⟨rfl, rfl⟩
example : Layout.size U16 = 2 ∧ Layout.align U16 = 2 := ⟨rfl, rfl⟩
example : Layout.size U32 = 4 ∧ Layout.align U32 = 4 := ⟨rfl, rfl⟩
example : Layout.size U64 = 8 ∧ Layout.align U64 = 8 := ⟨rfl, rfl⟩
example : Layout.size Bool = 1 ∧ Layout.align Bool = 1 := ⟨rfl, rfl⟩
example : Layout.size Unit = 0 ∧ Layout.align Unit = 1 := ⟨rfl, rfl⟩
example : Layout.size (Ref U8) = 8 ∧ Layout.align (Ref U8) = 8 := ⟨rfl, rfl⟩
example : Layout.size (U8 × U32) = 8 ∧ Layout.align (U8 × U32) = 4 := ⟨rfl, rfl⟩
example : Layout.size (U64 × U8) = 16 ∧ Layout.align (U64 × U8) = 8 := ⟨rfl, rfl⟩

structure Rec where
  tag : U16
  val : U64
  deriving Layout

structure Mixed where
  flag : Bool
  small : U16
  word : U32
  big : U64
  last : U8
  deriving Layout

structure Nested where
  head : U8
  inner : Rec
  tail : U32
  deriving Layout

structure Box (α : Type) where
  hdr : U8
  val : α
  deriving Layout

structure Empty0 where
  deriving Layout

example : Layout.size Rec = 16 ∧ Layout.align Rec = 8 := ⟨rfl, rfl⟩
example : (Rec.Ref.tag ⟨0⟩).addr = 0 ∧ (Rec.Ref.val ⟨0⟩).addr = 8 := ⟨rfl, rfl⟩
example : (Rec.Ref.val ⟨100⟩).addr = 108 := rfl
example : Layout.size Mixed = 24 ∧ Layout.align Mixed = 8 := ⟨rfl, rfl⟩
example : (Mixed.Ref.flag ⟨0⟩).addr = 0 ∧ (Mixed.Ref.small ⟨0⟩).addr = 2 ∧ (Mixed.Ref.word ⟨0⟩).addr = 4 ∧
    (Mixed.Ref.big ⟨0⟩).addr = 8 ∧ (Mixed.Ref.last ⟨0⟩).addr = 16 := ⟨rfl, rfl, rfl, rfl, rfl⟩
example : Layout.size Nested = 32 ∧ Layout.align Nested = 8 := ⟨rfl, rfl⟩
example : (Nested.Ref.inner ⟨0⟩).addr = 8 ∧ (Nested.Ref.tail ⟨0⟩).addr = 24 := ⟨rfl, rfl⟩
example : Layout.size (Box U32) = 8 ∧ Layout.align (Box U32) = 4 := ⟨rfl, rfl⟩
example : Layout.size (Box U8) = 2 ∧ Layout.align (Box U8) = 1 := ⟨rfl, rfl⟩
example : (Box.Ref.val (⟨0⟩ : Ref (Box U64))).addr = 8 := rfl
example : Layout.size Empty0 = 0 ∧ Layout.align Empty0 = 1 := ⟨rfl, rfl⟩
example : Layout.size (Vec U8) = 24 ∧ Layout.align (Vec U8) = 8 := ⟨rfl, rfl⟩
example : ((⟨40⟩ : Ref Rec).offset 3).addr = 88 := rfl

def refProgram (x : U64) : SysM U64 := do
  let r ← Ref.alloc U64 4
  r.store x
  (r.offset 3).store (x + 3)
  let a ← (r.offset 3).load
  let raw ← Sys.load .b64 (r.addr + 24)
  let rr ← Ref.alloc (Ref U64) 1
  rr.store (r.offset 3)
  let r3 ← rr.load
  let b ← r3.load
  let flag ← Ref.alloc Bool 1
  flag.store true
  let f ← flag.load
  let q ← Ref.alloc (U16 × U64) 1
  q.store (7, x)
  let qv ← q.load
  let qraw ← Sys.load .b64 (q.addr + 8)
  Ref.free r 4
  Ref.free rr 1
  Ref.free flag 1
  Ref.free q 1
  if f then pure (a + raw + b + qv.2 + qraw + qv.1.setWidth 64) else pure 0

sys_program liftedRefProgram := refProgram

def structProgram (x : U64) : SysM U64 := do
  let m ← Ref.alloc Mixed 2
  fillBytes m.addr 48 0
  (m.offset 1).store ⟨true, 2, 3, x, 5⟩
  let mv ← (m.offset 1).load
  let big ← (Mixed.Ref.big (m.offset 1)).load
  let bigRaw ← Sys.load .b64 (m.addr + 32)
  let lastRaw ← Sys.load .b8 (m.addr + 40)
  (Mixed.Ref.word m).store 9
  let w ← Sys.load .b32 (m.addr + 4)
  let n ← Ref.alloc Nested 1
  n.store ⟨1, ⟨2, x⟩, 3⟩
  let recVal ← (Rec.Ref.val (Nested.Ref.inner n)).load
  let tailRaw ← Sys.load .b32 (n.addr + 24)
  let bx ← Ref.alloc (Box U32) 1
  bx.store ⟨1, 77⟩
  let bxRaw ← Sys.load .b32 (bx.addr + 4)
  Ref.free m 2
  Ref.free n 1
  Ref.free bx 1
  if mv.flag then
    pure (mv.big + big + bigRaw + lastRaw.setWidth 64 + w.setWidth 64 + recVal +
      tailRaw.setWidth 64 + bxRaw.setWidth 64)
  else
    pure 0

sys_program liftedStructProgram := structProgram

def vecProgram (n : U64) : SysM U64 := do
  let mut v ← Vec.new U64 2
  for i in (0 : U64)...<n do
    v ← v.push (i * 3)
  v.set 1 100
  let mut s : U64 := 0
  for i in (0 : U64)...<v.len do
    let y ← v.get i
    s := s + y
  v.free
  pure (s * 1000 + v.cap)

sys_program liftedVecProgram := vecProgram

@[sys_fn] def popOr (v : Vec Rec) (d : U64) : SysM U64 := do
  match ← v.pop with
  | some (_, r) => pure r.val
  | none => pure d

def vecStructProgram (x : U64) : SysM U64 := do
  let mut v ← Vec.new Rec 0
  for i in (0 : U64)...<5 do
    v ← v.push ⟨i.setWidth 16, x + i⟩
  let popped ← popOr v 0
  let got ← v.get 2
  let e ← Vec.new Rec 0
  let none ← popOr e 1000
  v.free
  pure (popped + got.val + got.tag.setWidth 64 + v.len + v.cap + none)

sys_program liftedVecStructProgram := vecStructProgram

@[sys_fn] def countEq (p : Ptr) (len : SysLean.USize) (start : U8) (step : U8) : SysM U64 := do
  let mut c : U64 := 0
  for i in (0 : SysLean.USize)...<len do
    let b ← Sys.load .b8 (p + i)
    if b == start + i.setWidth 8 * step then
      c := c + 1
  pure c

def reallocProgram (n : U64) : SysM U64 := do
  let p ← Sys.alloc n
  fillBytes p n 0xAB
  for i in (0 : U64)...<n do
    Sys.store .b8 (p + i) (i.setWidth 8)
  let q ← realloc p n (2 * n + 3)
  let c1 ← countEq q n 0 1
  copyBytes (q + n) q n
  let c2 ← countEq (q + n) n 0 1
  let s ← realloc q (2 * n + 3) 5
  let c3 ← countEq s 5 0 1
  Sys.free s 5
  let f ← Sys.alloc 21
  fillBytes f 21 0xC3
  let c4 ← countEq f 21 0xC3 0
  Sys.free f 21
  pure (c1 + c2 + c3 + c4)

sys_program liftedReallocProgram := reallocProgram

/-- info: 'Tests.SysLib.liftedVecProgram.cert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms liftedVecProgram.cert

end Tests.SysLib
