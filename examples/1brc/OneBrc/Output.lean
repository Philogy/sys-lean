import OneBrc.Table
import OneBrc.Mem
import OneBrc.Io

open SysLean

namespace OneBrc

def putByte (p : Ptr) (b : U8) : SysM Ptr := do
  Sys.store .b1 p b
  pure (p + 1)

def putBytes (p src len : U64) : SysM Ptr := do
  copyBytes p src len
  pure (p + len)

def putUInt (p : Ptr) (n : U64) : SysM Ptr := do
  let mut div : U64 := 1
  for _ in (0 : U64)...<19 do
    if decide (n / div < 10) then
      break
    div := div * 10
  let mut q := p
  let mut d := div
  for _ in (0 : U64)...<20 do
    Sys.store .b1 q (((n / d) % 10).setWidth 8 + 48)
    q := q + 1
    if d == 1 then
      break
    d := d / 10
  pure q

def putTenths (p : Ptr) (v : I64) : SysM Ptr := do
  let neg := v.slt 0
  let m ← if neg then pure (0 - v) else pure v
  let q ← if neg then putByte p 45 else pure p
  let q ← putUInt q (m / 10)
  let q ← putByte q 46
  putByte q ((m % 10).setWidth 8 + 48)

def roundedMean (sum : I64) (count : U64) : SysM I64 := do
  let num := sum + sum + count
  let den := count + count
  if num.slt 0 then pure (0 - ((0 - num + den - 1) / den)) else pure (num / den)

def collectSlots (t : Table) (order : Ptr) : SysM U64 := do
  let mut n : U64 := 0
  for i in (0 : U64)...<tableCap do
    let slot := t.slots + i * Layout.size Slot
    let key ← Layout.load (α := Key) slot
    if !(key.len == 0) then
      Layout.store (order + n * Layout.size Ptr) slot
      n := n + 1
  pure n

def slotLt (a b : Ptr) : SysM Bool := do
  let ka ← Layout.load (α := Key) a
  let kb ← Layout.load (α := Key) b
  bytesLt ka.name ka.len kb.name kb.len

def sortSlots (order n : U64) : SysM Unit := do
  for i in (1 : U64)...<n do
    let cur ← Layout.load (α := Ptr) (order + i * Layout.size Ptr)
    let mut j := i
    for _ in (0 : U64)...<i do
      let prev ← Layout.load (α := Ptr) (order + (j - 1) * Layout.size Ptr)
      let lt ← slotLt cur prev
      if !lt then
        break
      Layout.store (order + j * Layout.size Ptr) prev
      j := j - 1
    Layout.store (order + j * Layout.size Ptr) cur

def putEntry (p : Ptr) (slot : Ptr) : SysM Ptr := do
  let key ← Layout.load (α := Key) slot
  let s ← Layout.load (α := Stats) (slot + Layout.size Key)
  let q ← putBytes p key.name key.len
  let q ← putByte q 61
  let q ← putTenths q (s.min.signExtend 64)
  let q ← putByte q 47
  let mean ← roundedMean s.sum s.count
  let q ← putTenths q mean
  let q ← putByte q 47
  putTenths q (s.max.signExtend 64)

def putSep (p : Ptr) (i : U64) : SysM Ptr :=
  if i == 0 then
    pure p
  else do
    let q ← putByte p 44
    putByte q 32

def printResults (t : Table) : SysM Bool := do
  let order ← Sys.alloc (tableCap * Layout.size Ptr)
  let n ← collectSlots t order
  sortSlots order n
  let outCap := n * 160 + 16
  let out ← Sys.alloc outCap
  let mut q ← putByte out 123
  for i in (0 : U64)...<n do
    q ← putSep q i
    let slot ← Layout.load (α := Ptr) (order + i * Layout.size Ptr)
    q ← putEntry q slot
  q ← putByte q 125
  q ← putByte q 10
  writeAll stdoutFd out (q - out)

end OneBrc
