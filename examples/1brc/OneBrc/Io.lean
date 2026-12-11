import SysLean.Lang

open SysLean

namespace OneBrc

def writeAll (fd : Fd) (buf len : U64) : SysM Bool := do
  let mut off : U64 := 0
  let mut ok := true
  for _ in (0 : U64)...<len do
    if off == len then
      break
    let n ← Sys.write fd (buf + off) (len - off)
    if n.sle 0 then
      ok := false
      break
    off := off + n
  pure ok

def readLine (fd : Fd) (buf cap : U64) : SysM U64 := do
  let mut len : U64 := 0
  for _ in (0 : U64)...<cap do
    if len == cap then
      break
    let n ← Sys.read fd (buf + len) 1
    if n.sle 0 then
      break
    let b ← Sys.load .b1 (buf + len)
    if b == 10 then
      break
    len := len + 1
  pure len

def fail (comptime msg : String) : SysM Empty := do
  let p ← Sys.staticAlloc msg.toUTF8
  let _ ← Sys.write stderrFd p (BitVec.ofNat 64 msg.toUTF8.size)
  Sys.exit 1

end OneBrc
