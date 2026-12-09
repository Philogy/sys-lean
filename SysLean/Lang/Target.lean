namespace SysLean

inductive Endianness
  | little
  | big
  deriving DecidableEq, Repr, BEq

namespace Target

abbrev byteBits : Nat := 8
abbrev ptrBits : Nat := 64
abbrev ptrBytes : Nat := Nat.divExact ptrBits byteBits (by decide)
abbrev usizeBits : Nat := ptrBits
abbrev usizeBytes : Nat := ptrBytes
def endianness : Endianness := .little
abbrev naturalAlign : Nat := 8
abbrev maxAlign : Nat := 16
abbrev fdBits : Nat := 32
abbrev errnoBits : Nat := 32
abbrev openFlagsBits : Nat := 32

end Target

abbrev U8 := BitVec 8
abbrev U16 := BitVec 16
abbrev U32 := BitVec 32
abbrev U64 := BitVec 64

abbrev I8 := BitVec 8
abbrev I16 := BitVec 16
abbrev I32 := BitVec 32
abbrev I64 := BitVec 64

abbrev USize := BitVec Target.usizeBits
abbrev ISize := BitVec Target.usizeBits
abbrev Ptr := BitVec Target.ptrBits
abbrev Fd := BitVec Target.fdBits
abbrev Errno := BitVec Target.errnoBits
abbrev OpenFlags := BitVec Target.openFlagsBits

abbrev nullPtr : Ptr := 0
abbrev stdinFd : Fd := 0
abbrev stdoutFd : Fd := 1
abbrev stderrFd : Fd := 2

end SysLean

namespace Except

universe u v

variable {α : Type u} {ε : Type v}

def getOk : (r : Except ε α) → (r.isOk = true) → α
  | .ok v, _ => v

def getErr : (r : Except ε α) → (r.isOk = false) → ε
  | .error e, _ => e

end Except
