import OneBrc.Table
import OneBrc.Mem

open SysLean

namespace OneBrc

def fnvOffset : U64 := 0xcbf29ce484222325
def fnvPrime : U64 := 0x100000001b3

def applySign (neg : Bool) (v : U64) : SysM I64 :=
  if neg then pure (0 - v) else pure v

def processChunk (t : Table) (buf len : U64) : SysM U64 := do
  let mut lineStart : U64 := 0
  let mut nameLen : U64 := 0
  let mut hash : U64 := fnvOffset
  let mut inName := true
  let mut temp : U64 := 0
  let mut neg := false
  for i in (0 : U64)...<len do
    let b ← Sys.load .b1 (buf + i)
    if inName then
      if b == 59 then
        nameLen := i - lineStart
        inName := false
      else
        hash := (hash ^^^ b.setWidth 64) * fnvPrime
    else
      if b == 10 then
        let v ← applySign neg temp
        Table.record t (buf + lineStart) nameLen hash v
        lineStart := i + 1
        hash := fnvOffset
        inName := true
        temp := 0
        neg := false
      else
        if b == 45 then
          neg := true
        else
          if !(b == 46) then
            temp := temp * 10 + (b - 48).setWidth 64
  pure lineStart

def chunkCap : U64 := 4194304

def processTail (t : Table) (buf carry : U64) : SysM Unit :=
  if carry == 0 then
    pure ()
  else do
    Sys.store .b1 (buf + carry) 10
    let _ ← processChunk t buf (carry + 1)
    pure ()

def processFile (t : Table) (fd : Fd) (buf : Ptr) : SysM Bool := do
  let mut carry : U64 := 0
  let mut ok := true
  for _ in (0 : U64)...<0xffffffffffffffff do
    let n ← Sys.read fd (buf + carry) (chunkCap - carry)
    if n.slt 0 then
      ok := false
      break
    else if n == 0 then
      processTail t buf carry
      break
    else
      let len := carry + n
      let consumed ← processChunk t buf len
      copyBytes buf (buf + consumed) (len - consumed)
      carry := len - consumed
  pure ok

end OneBrc
