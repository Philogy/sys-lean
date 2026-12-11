import OneBrc.Layout
import OneBrc.Mem
import OneBrc.Io
import OneBrc.Table
import OneBrc.Parse
import OneBrc.Output
import SysLean.Compiler

open SysLean
open OneBrc

def run (_ : Unit) : SysM Empty := do
  let pathBuf ← Sys.alloc 4096
  let pathLen ← readLine stdinFd pathBuf 4095
  Sys.store (pathBuf + pathLen) 0
  let fd ← Sys.openFile pathBuf 0 0
  if fd.slt 0 then
    fail "error: cannot open input file\n"
  else
    let t ← Table.new ()
    let buf ← Sys.alloc (chunkCap + 1)
    let ok ← processFile t fd buf
    let _ ← Sys.close fd
    if !ok then
      fail "error: read failed\n"
    else
      let written ← printResults t
      if !written then
        fail "error: write failed\n"
      else
        Sys.exit 0

lift_program liftedRun := run via Lang.lift using [
  tableCap, tableMask, arenaCap, chunkCap, fnvOffset, fnvPrime,
  storeU16, storeU64, loadU16, loadU64, storePair, loadPair, Layout.size,
  storeKey, loadKey, storeStats, loadStats,
  copyBytes, fillBytes, bytesEq, bytesLt,
  writeAll, readLine, fail,
  Table.new, Stats.add, Table.insert, Key.matches, Table.record,
  applySign, processChunk, processTail, processFile,
  putByte, putBytes, putUInt, putTenths, roundedMean, collectSlots, slotLt, sortSlots,
  putEntry, putSep, printResults]

def main (args : List String) : IO UInt32 :=
  SysLean.Compiler.buildZig liftedRun.ast args
