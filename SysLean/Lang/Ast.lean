import Freigen.Ast.Defs
import Freigen.Ast.Print
import SysLean.Lang.Target
import SysLean.Lang.Eff

open Freigen

namespace SysLean.Lang

open Ast

class Reifies (B : Type) (α : Type) where
  dataTp : Ast.DataTp B

abbrev reify {B : Type} (α : Type) [inst : Reifies B α] : Ast.DataTp B :=
  inst.dataTp

instance {B : Type} {n : Nat} : Reifies B (BitVec n) := ⟨.int n⟩
instance {B : Type} : Reifies B Bool := ⟨.bool⟩
instance {B : Type} : Reifies B Unit := ⟨.struct []⟩
instance {B : Type} {α : Type} [h : Reifies B α] : Reifies B (Array α) := ⟨.array h.dataTp⟩
instance {B : Type} {n : Nat} {α : Type} [h : Reifies B α] : Reifies B (Vector α n) := ⟨.vec n h.dataTp⟩
instance {B : Type} {α β : Type} [ha : Reifies B α] [hb : Reifies B β] :
    Reifies B (α × β) := ⟨.struct [ha.dataTp, hb.dataTp]⟩

inductive Base
  | empty
  deriving DecidableEq

scoped notation:max "⌈" α "⌉" => reify (B := Base) α

instance : Reifies Base Empty := ⟨.base .empty⟩

inductive Prim : List (Ast.DataTp Base) → Ast.DataTp Base → Type

inductive MainOp
  | alloc
  | free
  | load (size : ByteSize)
  | store (size : ByteSize)
  | staticAlloc (bytes : ByteArray)
  | read
  | write
  | exit
  | openFile
  | close

abbrev Tag : Scope → Type
  | .main => MainOp

def language : Language where
  Ctx := Scope
  Base := Base
  Prim := Prim
  Op := Tag
  input := fun
    | .main, .alloc => ⌈USize⌉
    | .main, .free => ⌈Ptr × USize⌉
    | .main, .load _ => ⌈Ptr⌉
    | .main, .store size => ⌈Ptr × size.BitVec⌉
    | .main, .staticAlloc _ => ⌈Unit⌉
    | .main, .read => .struct [⌈Fd⌉, ⌈Ptr⌉, ⌈USize⌉]
    | .main, .write => .struct [⌈Fd⌉, ⌈Ptr⌉, ⌈USize⌉]
    | .main, .exit => ⌈I32⌉
    | .main, .openFile => .struct [⌈Ptr⌉, ⌈OpenFlags⌉, ⌈U32⌉]
    | .main, .close => ⌈Fd⌉
  output := fun
    | .main, .alloc => ⌈Ptr⌉
    | .main, .free => ⌈Unit⌉
    | .main, .load size => ⌈size.BitVec⌉
    | .main, .store _ => ⌈Unit⌉
    | .main, .staticAlloc _ => ⌈Ptr⌉
    | .main, .read => ⌈ISize⌉
    | .main, .write => ⌈ISize⌉
    | .main, .exit => ⌈Empty⌉
    | .main, .openFile => ⌈I32⌉
    | .main, .close => ⌈I32⌉
  Block := fun
    | .main, _ => Empty
  blockCtx := fun
    | .main, _, b => nomatch b
  blockInputs := fun
    | .main, _, b => nomatch b
  blockOutputs := fun
    | .main, _, b => nomatch b
  enumBlock := fun
    | .main, _ => inferInstanceAs (Enum Empty)

instance : Coe (Ast.DataTp Base) language.Tp := ⟨Subtype.val⟩

def Base.sexp : Base → Sexp
  | .empty => .atom "empty"

instance : Language.Print language where
  baseSexp := Base.sexp
  primSexp := nofun
  ctxName
    | .main => "main"
  opSexp := fun
    | .main, .alloc => .atom "alloc"
    | .main, .free => .atom "free"
    | .main, .load size => .atom s!"load.{size.bits}"
    | .main, .store size => .atom s!"store.{size.bits}"
    | .main, .staticAlloc bytes =>
        .list (.atom "staticAlloc" :: bytes.toList.map fun b => .atom (toString b.toNat))
    | .main, .read => .atom "read"
    | .main, .write => .atom "write"
    | .main, .exit => .atom "exit"
    | .main, .openFile => .atom "open"
    | .main, .close => .atom "close"
  blockName := fun
    | .main, _, b => nomatch b

abbrev Base.denote : Base → Type
  | .empty => Empty

def model : language.Model where
  denote := Base.denote
  prim := nofun

end SysLean.Lang
