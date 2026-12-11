import SysLean.Lang

open SysLean

namespace OneBrc

def copyBytes (dst src len : U64) : SysM Unit := do
  for i in (0 : U64)...<len do
    let b ← Sys.load .b1 (src + i)
    Sys.store .b1 (dst + i) b

def fillBytes (dst len : U64) (val : U8) : SysM Unit := do
  for i in (0 : U64)...<len do
    Sys.store .b1 (dst + i) val

def bytesEq (a b len : U64) : SysM Bool := do
  let mut eq := true
  for i in (0 : U64)...<len do
    let x ← Sys.load .b1 (a + i)
    let y ← Sys.load .b1 (b + i)
    if !(x == y) then
      eq := false
      break
  pure eq

def bytesLt (a aLen b bLen : U64) : SysM Bool := do
  let n ← if decide (aLen < bLen) then pure aLen else pure bLen
  let mut res := decide (aLen < bLen)
  for i in (0 : U64)...<n do
    let x ← Sys.load .b1 (a + i)
    let y ← Sys.load .b1 (b + i)
    if !(x == y) then
      res := decide (x < y)
      break
  pure res

end OneBrc
