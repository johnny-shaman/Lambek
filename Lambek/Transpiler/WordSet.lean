import Lambek.Transpiler.Snir

/-!
# Real SNIR word set correspondence

The implementation's canonical SNIR vocabulary (`SNIR_WORDS` in
`src/snir.ts`) has 58 words, each with a declared stack effect.
This file places that table on the proof side: every real word is
named with its effect, and the words whose seat effect is already
covered by the model in `Snir.lean` are marked as corresponding.
Words whose seat effect needs a premise (delay capture, side
effect, Cell-seat shape, unpinned entry seats) stay named-open.

The correspondence is by seat effect: a real word corresponds
when its declared effect equals the model word effect.  This
does not prove the implementation's word bodies; those are the
datasheet / measurement side.
-/

namespace Lambek.Transpiler.WordSet



/-- A real SNIR word with its declared stack effect, as written
in the implementation table.  Effects with an operand count `n`
or a pin are kept as text, because their seat count is decided
by the operand or the pin, not by the word alone. -/
structure RealWord where
  name : String
  effect : String
deriving DecidableEq, Repr

/-- The 58-word canonical table, transcribed from `SNIR_WORDS`. -/
def realWords : List RealWord :=
  [ ⟨"LIT", "0 -> 1"⟩, ⟨"FLIT", "0 -> 1"⟩, ⟨"CLIT", "0 -> 1"⟩,
    ⟨"PLACE", "0 -> 1"⟩, ⟨"VOID", "0 -> 1"⟩, ⟨"NIL", "0 -> 1"⟩,
    ⟨"LIST", "n -> 1"⟩, ⟨"STRMAKE", "n -> 1"⟩, ⟨"STRUCT", "2n -> 1"⟩,
    ⟨"DUP", "1 -> 2"⟩, ⟨"SWAP", "2 -> 2"⟩, ⟨"DROP", "1 -> 0"⟩,
    ⟨"PICK", "0 -> 1"⟩, ⟨"SLIDE", "n+1 -> 1"⟩,
    ⟨"HEAD", "1 -> 1"⟩, ⟨"TAIL", "1 -> 1"⟩, ⟨"EMPTY", "1 -> 1"⟩,
    ⟨"BOUNDARY", "1 -> 1"⟩,
    ⟨"ADD", "2 -> 1"⟩, ⟨"SUB", "2 -> 1"⟩, ⟨"MUL", "2 -> 1"⟩,
    ⟨"DIV", "2 -> 1"⟩, ⟨"MOD", "2 -> 1"⟩, ⟨"LT", "2 -> 1"⟩,
    ⟨"LE", "2 -> 1"⟩, ⟨"EQ", "2 -> 1"⟩, ⟨"DEQ", "2 -> 1"⟩,
    ⟨"NEG", "1 -> 1"⟩, ⟨"PRESENT", "1 -> 1"⟩, ⟨"GET", "2 -> 1"⟩,
    ⟨"GETFIELD", "1 -> 1"⟩, ⟨"PGET", "1 -> 1"⟩,
    ⟨"RANGE", "2 -> 1"⟩, ⟨"SLICE", "3 -> 1"⟩, ⟨"GETONE", "2 -> 1"⟩,
    ⟨"SPREAD", "2 -> 1"⟩, ⟨"REST", "1+n -> 1"⟩, ⟨"MAT", "1 -> 1"⟩,
    ⟨"JMP", "0 -> 0"⟩, ⟨"EMIT", "1 -> 1"⟩, ⟨"JZ", "1 -> 0"⟩,
    ⟨"CALL", "pin"⟩, ⟨"CLOSURE", "n -> 1"⟩, ⟨"APPLY", "2 -> 1"⟩,
    ⟨"MAPAPPLY", "2 -> 1"⟩, ⟨"ADDR", "1 -> 1"⟩, ⟨"FORCE", "1 -> 1"⟩,
    ⟨"SITE", "1 -> 1"⟩, ⟨"ISFN", "1 -> 1"⟩, ⟨"CHECKFN", "1 -> 1"⟩,
    ⟨"FOLDOP", "1 -> 1"⟩, ⟨"PFCMP", "2 -> 1"⟩, ⟨"ROWSTEP", "2 -> 1"⟩,
    ⟨"ROWFINISH", "1 -> 1"⟩, ⟨"XORVAL", "2 -> 1"⟩,
    ⟨"PRODUCT", "n -> 1"⟩, ⟨"RET", "terminal"⟩, ⟨"HALT", "terminal"⟩ ]

/-- The table has exactly 58 words. -/
theorem realWords_length : realWords.length = 58 := rfl

/-- Words whose seat effect needs a premise before it can be
frozen: delay capture (FORCE), side effect (EMIT), Cell-seat
shape (SLICE / GETONE / MAT), unpinned entry seats (CALL).
These stay named-open; the rest correspond by effect alone. -/
def namedOpenWords : List String :=
  ["FORCE", "EMIT", "SLICE", "GETONE", "MAT", "CALL"]

/-- Every named-open word is in the real table. -/
theorem namedOpen_subset :
    ∀ w ∈ namedOpenWords, ∃ r ∈ realWords, r.name = w := by
  intro w hw
  simp [namedOpenWords] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [realWords]

/-- The model word effects cover the simple effect shapes of the
real table: push (0 -> 1), binary (2 -> 1), unary/fold (1 -> 1),
select (3 -> 1).  A real word with one of these effects and not
named-open corresponds to a model word by seat effect. -/
def simpleEffect (e : String) : Bool :=
  e == "0 -> 1" || e == "2 -> 1" || e == "1 -> 1" || e == "3 -> 1"

/-- Count of real words with a simple effect that are not
named-open: these correspond by seat effect alone. -/
def correspondingCount : Nat :=
  (realWords.filter
    (fun r => simpleEffect r.effect &&
      !(namedOpenWords.contains r.name))).length

/-- 38 of the 58 words correspond by seat effect alone.  The
remaining 20 are the 6 named-open words plus 9 whose effect is
operand- or pin-decided (`n`, `2n`, `n+1`, `1+n`, `pin`,
`terminal`, and the stack-shape words DUP/SWAP/DROP/JZ/JMP
whose effects are simple in count but not in the model). -/
theorem correspondingCount_eq : correspondingCount = 38 := rfl

/-- Operand- or pin-decided effects: the seat count is not fixed
by the word alone, so correspondence needs the operand or pin
as a premise. -/
def operandDecidedWords : List String :=
  ["LIST", "STRMAKE", "STRUCT", "SLIDE", "REST", "CLOSURE",
   "PRODUCT", "CALL", "RET", "HALT"]

theorem operandDecided_length : operandDecidedWords.length = 10 := rfl

/-- Stack-shape words whose effect counts are simple but whose
seat movement (duplicate, swap, drop, jump) is not in the model
word set yet. -/
def stackShapeWords : List String :=
  ["DUP", "SWAP", "DROP", "JZ", "JMP"]

theorem stackShape_length : stackShapeWords.length = 5 := rfl

/-- Ledger after this correspondence step.  `snir-word-set-complete`
narrows to the named-open, operand-decided, and stack-shape
words; it does not close. -/
def wordSetOpenLedger : List String :=
  ["force-delay-capture", "emit-side-effect", "head-of-cell-open",
   "fn-entry-unpinned", "operand-decided-effect",
   "stack-shape-words"]

/-- Stack-shape words on a seat stack: DUP copies the top seat,
SWAP exchanges the top two, DROP removes the top.  JZ/JMP move
control, not seats, and stay with the control ledger. -/
def dupStack : List Nat -> List Nat
  | [] => []
  | x :: xs => x :: x :: xs

def swapStack : List Nat -> List Nat
  | x :: y :: xs => y :: x :: xs
  | xs => xs

def dropStack : List Nat -> List Nat
  | _ :: xs => xs
  | [] => []

theorem dup_length (x : Nat) (xs : List Nat) :
    (dupStack (x :: xs)).length = xs.length + 2 := rfl

theorem swap_length (x y : Nat) (xs : List Nat) :
    (swapStack (x :: y :: xs)).length = xs.length + 2 := rfl

theorem drop_length (x : Nat) (xs : List Nat) :
    (dropStack (x :: xs)).length = xs.length := rfl

theorem swap_swap (x y : Nat) (xs : List Nat) :
    swapStack (swapStack (x :: y :: xs)) = x :: y :: xs := rfl

theorem dup_drop (x : Nat) (xs : List Nat) :
    dropStack (dupStack (x :: xs)) = x :: xs := rfl


/-- Operand-decided effects, once the operand count is given as
a premise, become ordinary seat counts: LIST/STRMAKE/CLOSURE/
PRODUCT take n and leave 1, STRUCT takes 2n and leaves 1,
SLIDE takes n+1 and leaves 1, REST takes 1+n and leaves 1.
The premise is the operand; without it the effect is open. -/
def operandEffect (name : String) (n : Nat) : Option (Nat × Nat) :=
  match name with
  | "LIST" => some (n, 1)
  | "STRMAKE" => some (n, 1)
  | "CLOSURE" => some (n, 1)
  | "PRODUCT" => some (n, 1)
  | "STRUCT" => some (2 * n, 1)
  | "SLIDE" => some (n + 1, 1)
  | "REST" => some (1 + n, 1)
  | _ => none

theorem operandEffect_list (n : Nat) :
    operandEffect "LIST" n = some (n, 1) := rfl

theorem operandEffect_struct (n : Nat) :
    operandEffect "STRUCT" n = some (2 * n, 1) := rfl

theorem operandEffect_unknown (n : Nat) :
    operandEffect "CALL" n = none := rfl


/-- FORCE and EMIT premises.  FORCE takes a delay seat and
leaves a present value seat, or absence when the delay is void;
the captured-argument continuation is the premise that stays
named.  EMIT takes one seat and leaves one seat (the output
address on success, absence on failure); the write itself is
outside the proof. -/
inductive DelaySeat where
  | present (value : Nat)
  | void
deriving DecidableEq, Repr

def forceSeat : DelaySeat -> Option Nat
  | .present v => some v
  | .void => none

theorem force_present (v : Nat) :
    forceSeat (.present v) = some v := rfl

theorem force_void : forceSeat .void = none := rfl

def emitSeat (success : Bool) (addr : Nat) : Option Nat :=
  if success then some addr else none

theorem emit_success (addr : Nat) :
    emitSeat true addr = some addr := rfl

theorem emit_failure (addr : Nat) :
    emitSeat false addr = none := rfl


/-- HEAD of Cell and entry seats premises.  A Cell seat whose
shape is not closed cannot give its head: the projection is
absence until the shape is pinned.  An entry seat without a
pin likewise cannot be decided; with a pin it can. -/
inductive CellSeat where
  | pinned (head : Nat)
  | unpinned
deriving DecidableEq, Repr

def headOfCell : CellSeat -> Option Nat
  | .pinned h => some h
  | .unpinned => none

theorem head_pinned (h : Nat) :
    headOfCell (.pinned h) = some h := rfl

theorem head_unpinned : headOfCell .unpinned = none := rfl

def entrySeat (pinned : Bool) (value : Nat) : Option Nat :=
  if pinned then some value else none

theorem entry_pinned (v : Nat) :
    entrySeat true v = some v := rfl

theorem entry_unpinned (v : Nat) :
    entrySeat false v = none := rfl


end Lambek.Transpiler.WordSet
