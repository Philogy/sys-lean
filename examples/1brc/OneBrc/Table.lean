import OneBrc.Layout
import OneBrc.Mem

open SysLean

namespace OneBrc

structure Key where
  hash : U64
  name : Ptr
  len : U64

structure Stats where
  min : I16
  max : I16
  sum : I64
  count : U64

def storeKey (p : Ptr) (k : Key) : SysM Unit :=
  Layout.store p (k.hash, k.name, k.len)

def loadKey (p : Ptr) : SysM Key := do
  let t ← Layout.load (α := U64 × Ptr × U64) p
  pure ⟨t.1, t.2.1, t.2.2⟩

instance : Layout Key where
  fields := Layout.fields (U64 × Ptr × U64)
  store := storeKey
  load := loadKey

def storeStats (p : Ptr) (s : Stats) : SysM Unit :=
  Layout.store p (s.min, s.max, s.sum, s.count)

def loadStats (p : Ptr) : SysM Stats := do
  let t ← Layout.load (α := I16 × I16 × I64 × U64) p
  pure ⟨t.1, t.2.1, t.2.2.1, t.2.2.2⟩

instance : Layout Stats where
  fields := Layout.fields (I16 × I16 × I64 × U64)
  store := storeStats
  load := loadStats

abbrev Slot := Key × Stats

structure Table where
  slots : Ptr
  arena : Ptr
  arenaUsed : Ptr

def tableCap : U64 := 32768
def tableMask : U64 := 32767
def arenaCap : U64 := 4194304

def Table.slotAt (t : Table) (idx : U64) : Ptr :=
  t.slots + idx * Layout.size Slot

def Table.new (_ : Unit) : SysM Table := do
  let slots ← Sys.alloc (tableCap * Layout.size Slot)
  fillBytes slots (tableCap * Layout.size Slot) 0
  let arena ← Sys.alloc arenaCap
  let arenaUsed ← Sys.alloc (Layout.size U64)
  Layout.store arenaUsed (0 : U64)
  pure ⟨slots, arena, arenaUsed⟩

def Stats.add (s : Stats) (temp : I64) : SysM Stats := do
  let t := temp.setWidth 16
  let lo ← if t.slt s.min then pure t else pure s.min
  let hi ← if s.max.slt t then pure t else pure s.max
  pure ⟨lo, hi, s.sum + temp, s.count + 1⟩

def Table.insert (t : Table) (slot name len hash : U64) (temp : I64) : SysM Unit := do
  let used ← Layout.load (α := U64) t.arenaUsed
  if decide (used + len ≤ arenaCap) then
    copyBytes (t.arena + used) name len
    Layout.store t.arenaUsed (used + len)
    Layout.store slot (⟨hash, t.arena + used, len⟩ : Key)
    let tt := temp.setWidth 16
    Layout.store (slot + Layout.size Key) (⟨tt, tt, temp, 1⟩ : Stats)

def Key.matches (key : Key) (name len hash : U64) : SysM Bool :=
  if key.hash == hash && key.len == len then bytesEq key.name name len else pure false

def Table.record (t : Table) (name len hash : U64) (temp : I64) : SysM Unit := do
  let mut idx := hash &&& tableMask
  for _ in (0 : U64)...<tableCap do
    let slot := t.slots + idx * Layout.size Slot
    let key ← Layout.load (α := Key) slot
    if key.len == 0 then
      Table.insert t slot name len hash temp
      break
    else
      let hit ← Key.matches key name len hash
      if hit then
        let statsPtr := slot + Layout.size Key
        let s ← Layout.load (α := Stats) statsPtr
        let s' ← Stats.add s temp
        Layout.store statsPtr s'
        break
      else
        idx := (idx + 1) &&& tableMask

end OneBrc
