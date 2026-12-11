import SysLean.SysLib.Program

namespace SysLean

@[sys_fn] def copyBytes (dst src : Ptr) (len : USize) : SysM Unit := do
  let words := len >>> (3 : USize)
  for i in (0 : USize)...<words do
    let w ← Sys.load .b64 (src + i * 8)
    Sys.store .b64 (dst + i * 8) w
  for i in (words * 8)...<len do
    let b ← Sys.load .b8 (src + i)
    Sys.store .b8 (dst + i) b

@[sys_fn] def fillBytes (dst : Ptr) (len : USize) (val : U8) : SysM Unit := do
  let words := len >>> (3 : USize)
  let w := val.setWidth 64 * 0x0101010101010101
  for i in (0 : USize)...<words do
    Sys.store .b64 (dst + i * 8) w
  for i in (words * 8)...<len do
    Sys.store .b8 (dst + i) val

@[sys_fn] def realloc (ptr : Ptr) (oldSize newSize : USize) : SysM Ptr := do
  let newPtr ← Sys.alloc newSize
  if newPtr == 0 then
    pure 0
  else
    if decide (oldSize < newSize) then
      copyBytes newPtr ptr oldSize
    else
      copyBytes newPtr ptr newSize
    Sys.free ptr oldSize
    pure newPtr

end SysLean
