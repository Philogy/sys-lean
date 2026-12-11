import Freigen.Ast.Macro
import SysLean.Lang.Eff
import SysLean.Lang.Ast

open Freigen

namespace SysLean.Lang

open Ast

inductive OpRep : (γ : Scope) → SysEff γ → Type
  | alloc (size : USize) :
      OpRep .main (.inl (.alloc size))
  | free (ptr : Ptr) (size : USize) :
      OpRep .main (.inl (.free ptr size))
  | load (size : ByteSize) (ptr : Ptr) :
      OpRep .main (.inl (.load size ptr))
  | store (size : ByteSize) (ptr : Ptr) (val : size.BitVec) :
      OpRep .main (.inl (.store size ptr val))
  | staticAlloc (bytes : ByteArray) :
      OpRep .main (.inl (.staticAlloc bytes))
  | read (fd : Fd) (buf : Ptr) (len : USize) :
      OpRep .main (.inr (.read fd buf len))
  | write (fd : Fd) (buf : Ptr) (len : USize) :
      OpRep .main (.inr (.write fd buf len))
  | exit (code : I32) :
      OpRep .main (.inr (.exit code))
  | openFile (path : Ptr) (flags : OpenFlags) (mode : U32) :
      OpRep .main (.inr (.openFile path flags mode))
  | close (fd : Fd) :
      OpRep .main (.inr (.close fd))

def lift : Lift language model where
  SrcOp := SysEff
  srcSpec := (inferInstance : Eff.Spec (Γ := Scope) SysEff)
  Rep := Lift.IdRep language model
  erase
    | .self _ => fun v => v
    | .empty => Empty.elim
  erase_injective
    | .self _ => fun _ _ h => h
    | .empty => fun e => e.elim
  OpRep := OpRep
  op
    | .alloc _ => .alloc
    | .free _ _ => .free
    | .load size _ => .load size
    | .store size _ _ => .store size
    | .staticAlloc bytes => .staticAlloc bytes
    | .read _ _ _ => .read
    | .write _ _ _ => .write
    | .exit _ => .exit
    | .openFile _ _ _ => .openFile
    | .close _ => .close
  input
    | .alloc size => size
    | .free ptr size => (ptr, size)
    | .load _ ptr => ptr
    | .store _ ptr val => (ptr, val)
    | .staticAlloc _ => ()
    | .read fd buf len => (fd, (buf, len))
    | .write fd buf len => (fd, (buf, len))
    | .exit code => code
    | .openFile path flags mode => (path, (flags, mode))
    | .close fd => fd
  block := fun c b => by cases c <;> exact nomatch b
  blockInput := fun c b => by cases c <;> exact nomatch b
  blockOutput := fun c b => by cases c <;> exact nomatch b
  output
    | .alloc _ => .self _
    | .free _ _ => .self _
    | .load _ _ => .self _
    | .store _ _ _ => .self _
    | .staticAlloc _ => .self _
    | .read _ _ _ => .self _
    | .write _ _ _ => .self _
    | .exit _ => .empty
    | .openFile _ _ _ => .self _
    | .close _ => .self _

abbrev simSpec : Free.SimSpec (language.denote model) SysEff :=
  lift.simSpec

section Templates

variable {V : language.Tp → Type} {o : language.Tp}

def freeAst (ptr : V ⌈Ptr⌉) (size : V ⌈USize⌉)
    (k : V ⌈Unit⌉ → Expr language V .main o) : Expr language V .main o :=
  .builtin (@Builtin.mkStruct language [⌈Ptr⌉.val, ⌈USize⌉.val]) h![ptr, size] fun ps =>
  .op (L := language) (γ := Scope.main) MainOp.free ps (fun b => Empty.elim b) k

def storeAst (size : ByteSize) (ptr : V ⌈Ptr⌉) (val : V ⌈size.BitVec⌉)
    (k : V ⌈Unit⌉ → Expr language V .main o) : Expr language V .main o :=
  .builtin (@Builtin.mkStruct language [⌈Ptr⌉.val, ⌈size.BitVec⌉.val]) h![ptr, val] fun pv =>
  .op (L := language) (γ := Scope.main) (MainOp.store size) pv (fun b => Empty.elim b) k

def staticAllocAst (bytes : ByteArray)
    (k : V ⌈Ptr⌉ → Expr language V .main o) : Expr language V .main o :=
  .lit ⌈Unit⌉ () fun u =>
  .op (L := language) (γ := Scope.main) (MainOp.staticAlloc bytes) u (fun b => Empty.elim b) k

def readAst (fd : V ⌈Fd⌉) (buf : V ⌈Ptr⌉) (len : V ⌈USize⌉)
    (k : V ⌈ISize⌉ → Expr language V .main o) : Expr language V .main o :=
  .builtin (@Builtin.mkStruct language [⌈Fd⌉.val, ⌈Ptr⌉.val, ⌈USize⌉.val]) h![fd, buf, len] fun fbl =>
  .op (L := language) (γ := Scope.main) MainOp.read fbl (fun b => Empty.elim b) k

def writeAst (fd : V ⌈Fd⌉) (buf : V ⌈Ptr⌉) (len : V ⌈USize⌉)
    (k : V ⌈ISize⌉ → Expr language V .main o) : Expr language V .main o :=
  .builtin (@Builtin.mkStruct language [⌈Fd⌉.val, ⌈Ptr⌉.val, ⌈USize⌉.val]) h![fd, buf, len] fun fbl =>
  .op (L := language) (γ := Scope.main) MainOp.write fbl (fun b => Empty.elim b) k

def openFileAst (path : V ⌈Ptr⌉) (flags : V ⌈OpenFlags⌉) (mode : V ⌈U32⌉)
    (k : V ⌈I32⌉ → Expr language V .main o) : Expr language V .main o :=
  .builtin (@Builtin.mkStruct language [⌈Ptr⌉.val, ⌈OpenFlags⌉.val, ⌈U32⌉.val]) h![path, flags, mode] fun pfm =>
  .op (L := language) (γ := Scope.main) MainOp.openFile pfm (fun b => Empty.elim b) k

end Templates

namespace Rules

namespace Eff

variable {h : Heap language model} {o : language.Tp}

@[lift_rule lift] theorem alloc {size : USize} {α : Type}
    {R : model.V o → α → Prop}
    {k : model.V ⌈Ptr⌉ → Expr language model.V .main o}
    {tk : Ptr → Free SysEff .main α}
    (hk : ∀ ptr, ExprCert simSpec h (k ptr) R (tk ptr)) :
    ExprCert simSpec h
      (.op (L := language) (γ := Scope.main) MainOp.alloc size (fun b => Empty.elim b) k) R
      (Sys.alloc size >>= tk) :=
  ExprCert.op (spec := simSpec) (.mk _ (.alloc size)) (blocks := fun b => Empty.elim b)
    (fun t => nomatch t) hk

@[lift_rule lift] theorem alloc_tail {size : USize} :
    ExprCert simSpec h
      (.op (L := language) (γ := Scope.main) MainOp.alloc size (fun b => Empty.elim b)
        fun ptr => .ret ptr)
      Eq (Sys.alloc size) := by
  have := alloc (h := h) (size := size) (o := ⌈Ptr⌉)
    (R := Eq) (tk := pure) (k := fun ptr => .ret ptr) fun _ => .ret rfl
  exact bind_pure (Sys.alloc size) ▸ this

@[lift_rule lift] theorem free {ptr : Ptr} {size : USize} {α : Type}
    {R : model.V o → α → Prop}
    {k : model.V ⌈Unit⌉ → Expr language model.V .main o}
    {tk : Unit → Free SysEff .main α}
    (hk : ∀ u, ExprCert simSpec h (k u) R (tk u)) :
    ExprCert simSpec h (freeAst ptr size k) R (Sys.free ptr size >>= tk) :=
  ExprCert.builtin (spec := simSpec) (γ := Scope.main)
    (b := @Builtin.mkStruct language [⌈Ptr⌉.val, ⌈USize⌉.val])
    (r := (ptr, size)) rfl <|
  ExprCert.op (spec := simSpec) (.mk _ (.free ptr size)) (blocks := fun b => Empty.elim b)
    (fun t => nomatch t) hk

@[lift_rule lift] theorem free_tail {ptr : Ptr} {size : USize} :
    ExprCert simSpec h (freeAst ptr size fun u => .ret u) Eq (Sys.free ptr size) := by
  have := free (h := h) (ptr := ptr) (size := size) (o := ⌈Unit⌉)
    (R := Eq) (tk := pure) (k := fun u => .ret u) fun _ => .ret rfl
  exact bind_pure (Sys.free ptr size) ▸ this

@[lift_rule lift] theorem load {size : ByteSize} {ptr : Ptr} {α : Type}
    {R : model.V o → α → Prop}
    {k : model.V ⌈size.BitVec⌉ → Expr language model.V .main o}
    {tk : size.BitVec → Free SysEff .main α}
    (hk : ∀ b, ExprCert simSpec h (k b) R (tk b)) :
    ExprCert simSpec h
      (.op (L := language) (γ := Scope.main) (MainOp.load size) ptr (fun b => Empty.elim b) k) R
      (Sys.load size ptr >>= tk) :=
  ExprCert.op (spec := simSpec) (.mk _ (.load size ptr)) (blocks := fun b => Empty.elim b)
    (fun t => nomatch t) hk

@[lift_rule lift] theorem load_tail {size : ByteSize} {ptr : Ptr} :
    ExprCert simSpec h
      (.op (L := language) (γ := Scope.main) (MainOp.load size) ptr (fun b => Empty.elim b)
        fun v => .ret v)
      Eq (Sys.load size ptr) := by
  have := load (h := h) (size := size) (ptr := ptr) (o := ⌈size.BitVec⌉)
    (R := Eq) (tk := pure) (k := fun v => .ret v) fun _ => .ret rfl
  exact bind_pure (Sys.load size ptr) ▸ this

@[lift_rule lift] theorem store {size : ByteSize} {ptr : Ptr} {val : size.BitVec} {α : Type}
    {R : model.V o → α → Prop}
    {k : model.V ⌈Unit⌉ → Expr language model.V .main o}
    {tk : Unit → Free SysEff .main α}
    (hk : ∀ u, ExprCert simSpec h (k u) R (tk u)) :
    ExprCert simSpec h (storeAst size ptr val k) R (Sys.store size ptr val >>= tk) :=
  ExprCert.builtin (spec := simSpec) (γ := Scope.main)
    (b := @Builtin.mkStruct language [⌈Ptr⌉.val, ⌈size.BitVec⌉.val])
    (r := (ptr, val)) rfl <|
  ExprCert.op (spec := simSpec) (.mk _ (.store size ptr val)) (blocks := fun b => Empty.elim b)
    (fun t => nomatch t) hk

@[lift_rule lift] theorem store_tail {size : ByteSize} {ptr : Ptr} {val : size.BitVec} :
    ExprCert simSpec h (storeAst size ptr val fun u => .ret u) Eq (Sys.store size ptr val) := by
  have := store (h := h) (size := size) (ptr := ptr) (val := val) (o := ⌈Unit⌉)
    (R := Eq) (tk := pure) (k := fun u => .ret u) fun _ => .ret rfl
  exact bind_pure (Sys.store size ptr val) ▸ this

@[lift_rule lift] theorem staticAlloc {bytes : ByteArray} {α : Type}
    {R : model.V o → α → Prop}
    {k : model.V ⌈Ptr⌉ → Expr language model.V .main o}
    {tk : Ptr → Free SysEff .main α}
    (hk : ∀ ptr, ExprCert simSpec h (k ptr) R (tk ptr)) :
    ExprCert simSpec h (staticAllocAst bytes k) R (Sys.staticAlloc bytes >>= tk) :=
  ExprCert.lit (spec := simSpec) (tp := ⌈Unit⌉) (v := ()) <|
  ExprCert.op (spec := simSpec) (.mk _ (.staticAlloc bytes)) (blocks := fun b => Empty.elim b)
    (fun t => nomatch t) hk

@[lift_rule lift] theorem staticAlloc_tail {bytes : ByteArray} :
    ExprCert simSpec h (staticAllocAst bytes fun ptr => .ret ptr) Eq (Sys.staticAlloc bytes) := by
  have := staticAlloc (h := h) (bytes := bytes) (o := ⌈Ptr⌉)
    (R := Eq) (tk := pure) (k := fun ptr => .ret ptr) fun _ => .ret rfl
  exact bind_pure (Sys.staticAlloc bytes) ▸ this

@[lift_rule lift] theorem read {fd : Fd} {buf : Ptr} {len : USize} {α : Type}
    {R : model.V o → α → Prop}
    {k : model.V ⌈ISize⌉ → Expr language model.V .main o}
    {tk : ISize → Free SysEff .main α}
    (hk : ∀ r, ExprCert simSpec h (k r) R (tk r)) :
    ExprCert simSpec h (readAst fd buf len k) R (Sys.read fd buf len >>= tk) :=
  ExprCert.builtin (spec := simSpec) (γ := Scope.main)
    (b := @Builtin.mkStruct language [⌈Fd⌉.val, ⌈Ptr⌉.val, ⌈USize⌉.val])
    (r := (fd, (buf, len))) rfl <|
  ExprCert.op (spec := simSpec) (.mk _ (.read fd buf len)) (blocks := fun b => Empty.elim b)
    (fun t => nomatch t) hk

@[lift_rule lift] theorem read_tail {fd : Fd} {buf : Ptr} {len : USize} :
    ExprCert simSpec h (readAst fd buf len fun r => .ret r) Eq (Sys.read fd buf len) := by
  have := read (h := h) (fd := fd) (buf := buf) (len := len) (o := ⌈ISize⌉)
    (R := Eq) (tk := pure) (k := fun r => .ret r) fun _ => .ret rfl
  exact bind_pure (Sys.read fd buf len) ▸ this

@[lift_rule lift] theorem write {fd : Fd} {buf : Ptr} {len : USize} {α : Type}
    {R : model.V o → α → Prop}
    {k : model.V ⌈ISize⌉ → Expr language model.V .main o}
    {tk : ISize → Free SysEff .main α}
    (hk : ∀ r, ExprCert simSpec h (k r) R (tk r)) :
    ExprCert simSpec h (writeAst fd buf len k) R (Sys.write fd buf len >>= tk) :=
  ExprCert.builtin (spec := simSpec) (γ := Scope.main)
    (b := @Builtin.mkStruct language [⌈Fd⌉.val, ⌈Ptr⌉.val, ⌈USize⌉.val])
    (r := (fd, (buf, len))) rfl <|
  ExprCert.op (spec := simSpec) (.mk _ (.write fd buf len)) (blocks := fun b => Empty.elim b)
    (fun t => nomatch t) hk

@[lift_rule lift] theorem write_tail {fd : Fd} {buf : Ptr} {len : USize} :
    ExprCert simSpec h (writeAst fd buf len fun r => .ret r) Eq (Sys.write fd buf len) := by
  have := write (h := h) (fd := fd) (buf := buf) (len := len) (o := ⌈ISize⌉)
    (R := Eq) (tk := pure) (k := fun r => .ret r) fun _ => .ret rfl
  exact bind_pure (Sys.write fd buf len) ▸ this

@[lift_rule lift] theorem exit {code : I32} {α : Type}
    {R : model.V o → α → Prop}
    {k : model.V ⌈Empty⌉ → Expr language model.V .main o}
    {tk : Empty → Free SysEff .main α}
    (hk : ∀ v e, v = lift.erase .empty e → ExprCert simSpec h (k v) R (tk e)) :
    ExprCert simSpec h
      (.op (L := language) (γ := Scope.main) MainOp.exit code (fun b => Empty.elim b) k) R
      (Sys.exit code >>= tk) :=
  ExprCert.op (spec := simSpec) (.mk _ (.exit code)) (blocks := fun b => Empty.elim b)
    (fun t => nomatch t) fun e => hk _ e rfl

@[lift_rule lift] theorem exit_tail {code : I32} :
    ExprCert simSpec h
      (.op (L := language) (γ := Scope.main) MainOp.exit code (fun b => Empty.elim b)
        fun e => .ret e)
      (fun v e => v = lift.erase .empty e) (Sys.exit code) := by
  have := exit (h := h) (code := code) (o := ⌈Empty⌉)
    (R := fun v e => v = lift.erase .empty e) (tk := pure) (k := fun e => .ret e)
    fun _ e he => .ret he
  exact bind_pure (Sys.exit code) ▸ this

@[lift_rule lift] theorem openFile {path : Ptr} {flags : OpenFlags} {mode : U32} {α : Type}
    {R : model.V o → α → Prop}
    {k : model.V ⌈I32⌉ → Expr language model.V .main o}
    {tk : I32 → Free SysEff .main α}
    (hk : ∀ r, ExprCert simSpec h (k r) R (tk r)) :
    ExprCert simSpec h (openFileAst path flags mode k) R (Sys.openFile path flags mode >>= tk) :=
  ExprCert.builtin (spec := simSpec) (γ := Scope.main)
    (b := @Builtin.mkStruct language [⌈Ptr⌉.val, ⌈OpenFlags⌉.val, ⌈U32⌉.val])
    (r := (path, (flags, mode))) rfl <|
  ExprCert.op (spec := simSpec) (.mk _ (.openFile path flags mode)) (blocks := fun b => Empty.elim b)
    (fun t => nomatch t) hk

@[lift_rule lift] theorem openFile_tail {path : Ptr} {flags : OpenFlags} {mode : U32} :
    ExprCert simSpec h (openFileAst path flags mode fun r => .ret r) Eq
      (Sys.openFile path flags mode) := by
  have := openFile (h := h) (path := path) (flags := flags) (mode := mode) (o := ⌈I32⌉)
    (R := Eq) (tk := pure) (k := fun r => .ret r) fun _ => .ret rfl
  exact bind_pure (Sys.openFile path flags mode) ▸ this

@[lift_rule lift] theorem close {fd : Fd} {α : Type}
    {R : model.V o → α → Prop}
    {k : model.V ⌈I32⌉ → Expr language model.V .main o}
    {tk : I32 → Free SysEff .main α}
    (hk : ∀ r, ExprCert simSpec h (k r) R (tk r)) :
    ExprCert simSpec h
      (.op (L := language) (γ := Scope.main) MainOp.close fd (fun b => Empty.elim b) k) R
      (Sys.close fd >>= tk) :=
  ExprCert.op (spec := simSpec) (.mk _ (.close fd)) (blocks := fun b => Empty.elim b)
    (fun t => nomatch t) hk

@[lift_rule lift] theorem close_tail {fd : Fd} :
    ExprCert simSpec h
      (.op (L := language) (γ := Scope.main) MainOp.close fd (fun b => Empty.elim b)
        fun r => .ret r)
      Eq (Sys.close fd) := by
  have := close (h := h) (fd := fd) (o := ⌈I32⌉)
    (R := Eq) (tk := pure) (k := fun r => .ret r) fun _ => .ret rfl
  exact bind_pure (Sys.close fd) ▸ this

end Eff

section ConstLits

variable {h : Heap language model} {o : language.Tp} {γ : Scope} {α : Type} {R : model.V o → α → Prop}

@[lift_rule lift] theorem nullPtrLit
    {k : model.V ⌈Ptr⌉ → Expr language model.V γ o}
    {tk : Ptr → Free SysEff γ α}
    (hk : ExprCert simSpec h (k nullPtr) R (tk nullPtr)) :
    ExprCert simSpec h (.lit ⌈Ptr⌉ (0 : Ptr) k) R (tk nullPtr) :=
  ExprCert.lit hk

@[lift_rule lift] theorem stdinFdLit
    {k : model.V ⌈Fd⌉ → Expr language model.V γ o}
    {tk : Fd → Free SysEff γ α}
    (hk : ExprCert simSpec h (k stdinFd) R (tk stdinFd)) :
    ExprCert simSpec h (.lit ⌈Fd⌉ (0 : Fd) k) R (tk stdinFd) :=
  ExprCert.lit hk

@[lift_rule lift] theorem stdoutFdLit
    {k : model.V ⌈Fd⌉ → Expr language model.V γ o}
    {tk : Fd → Free SysEff γ α}
    (hk : ExprCert simSpec h (k stdoutFd) R (tk stdoutFd)) :
    ExprCert simSpec h (.lit ⌈Fd⌉ (1 : Fd) k) R (tk stdoutFd) :=
  ExprCert.lit hk

@[lift_rule lift] theorem stderrFdLit
    {k : model.V ⌈Fd⌉ → Expr language model.V γ o}
    {tk : Fd → Free SysEff γ α}
    (hk : ExprCert simSpec h (k stderrFd) R (tk stderrFd)) :
    ExprCert simSpec h (.lit ⌈Fd⌉ (2 : Fd) k) R (tk stderrFd) :=
  ExprCert.lit hk

end ConstLits

end Rules

end SysLean.Lang
