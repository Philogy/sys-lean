import Freigen.Eff
import Freigen.Free.Basic
import Freigen.Ast.Macro
import SysLean.Lang.Target

open Freigen
open Freigen.Eff (Sum)

namespace SysLean

inductive Scope : Type
  | main
  deriving DecidableEq, Repr

inductive MemOp : Type
  | alloc (size : USize)
  | free (ptr : Ptr) (size : USize)
  | load (size : ByteSize) (ptr : Ptr)
  | store (size : ByteSize) (ptr : Ptr) (val : size.BitVec)
  | staticAlloc (bytes : ByteArray)

@[implicit_reducible] def MemEff : Scope → Type
  | .main => MemOp

instance : Freigen.Eff.Spec (Γ := Scope) MemEff where
  output := fun
    | .main, .alloc _ => Ptr
    | .main, .free _ _ => Unit
    | .main, .load size _ => size.BitVec
    | .main, .store _ _ _ => Unit
    | .main, .staticAlloc _ => Ptr
  blockTag := fun
    | .main, _ => PEmpty
  blockCtx := fun
    | .main, _ => nofun
  blockInputs := fun
    | .main, _ => nofun
  blockOutputs := fun
    | .main, _ => nofun

inductive OsOp : Type
  | read (fd : Fd) (buf : Ptr) (len : USize)
  | write (fd : Fd) (buf : Ptr) (len : USize)
  | exit (code : I32)
  | openFile (path : Ptr) (flags : OpenFlags) (mode : U32)
  | close (fd : Fd)

@[implicit_reducible] def OsEff : Scope → Type
  | .main => OsOp

instance : Freigen.Eff.Spec (Γ := Scope) OsEff where
  output := fun
    | .main, .read _ _ _ => ISize
    | .main, .write _ _ _ => ISize
    | .main, .exit _ => Empty
    | .main, .openFile _ _ _ => I32
    | .main, .close _ => I32
  blockTag := fun
    | .main, _ => PEmpty
  blockCtx := fun
    | .main, _ => nofun
  blockInputs := fun
    | .main, _ => nofun
  blockOutputs := fun
    | .main, _ => nofun

abbrev SysEff : Scope → Type :=
  MemEff ⊕ₑ OsEff

def SysM : Type → Type _ :=
  Free SysEff .main

instance : Monad SysM :=
  inferInstanceAs (Monad (Free SysEff .main))

instance : LawfulMonad SysM :=
  inferInstanceAs (LawfulMonad (Free SysEff .main))

namespace Sys

def alloc (size : USize) : SysM Ptr :=
  Free.op (E := SysEff) (γ := .main) (.inl (.alloc size)) nofun

def free (ptr : Ptr) (size : USize) : SysM Unit :=
  Free.op (E := SysEff) (γ := .main) (.inl (.free ptr size)) nofun

def load (comptime size : ByteSize) (ptr : Ptr) : SysM size.BitVec :=
  Free.op (E := SysEff) (γ := .main) (.inl (.load size ptr)) nofun

def store (comptime size : ByteSize) (ptr : Ptr) (val : size.BitVec) : SysM Unit :=
  Free.op (E := SysEff) (γ := .main) (.inl (.store size ptr val)) nofun

def staticAlloc (comptime bytes : ByteArray) : SysM Ptr :=
  Free.op (E := SysEff) (γ := .main) (.inl (.staticAlloc bytes)) nofun

def read (fd : Fd) (buf : Ptr) (len : USize) : SysM ISize :=
  Free.op (E := SysEff) (γ := .main) (.inr (.read fd buf len)) nofun

def write (fd : Fd) (buf : Ptr) (len : USize) : SysM ISize :=
  Free.op (E := SysEff) (γ := .main) (.inr (.write fd buf len)) nofun

def exit (code : I32) : SysM Empty :=
  Free.op (E := SysEff) (γ := .main) (.inr (.exit code)) nofun

def openFile (path : Ptr) (flags : OpenFlags) (mode : U32) : SysM I32 :=
  Free.op (E := SysEff) (γ := .main) (.inr (.openFile path flags mode)) nofun

def close (fd : Fd) : SysM I32 :=
  Free.op (E := SysEff) (γ := .main) (.inr (.close fd)) nofun

end Sys

end SysLean
