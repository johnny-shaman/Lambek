import Lambek.HundredTwentyFirstSlice

-- Lambek, hundred-twenty-second slice (2026-12-21)
-- The default option.ms, as a model. The principle:
-- arithmetic is analysis, control is algebra.
-- Ordinary numbers live on the analysis side
-- (maximum-precision FPU, double-double); control
-- integers -- addresses, characters, bit words --
-- live on the algebra side, closed by type and
-- present proof. The default option.ms says which
-- side a seat is born on. What the default closes
-- is said by type; what it opens stays in the
-- ledger as a named axiom. Whether Lean can carry
-- the analysis side is the open question this
-- model names, not settles.
namespace Lambek

/-- Which side a seat is born on. -/
inductive SeatSide where
  | analysis : SeatSide
  | algebra : SeatSide
deriving DecidableEq

/-- The default option.ms: numbers are analysis,
    control is algebra, nothing opened. -/
structure OptionMs where
  numberSide : SeatSide
  controlSide : SeatSide
  opened : List String
deriving DecidableEq

/-- The default. -/
def defaultOptionMs : OptionMs :=
  ⟨SeatSide.analysis, SeatSide.algebra, []⟩

/-- A seat under an option.ms: present proof on the
    algebra side, ledger name on the opened side. -/
inductive SeatUnder (opt : OptionMs) (α : Type) where
  | closed : Present α → SeatUnder opt α
  | opened : String → SeatUnder opt α

/-- Control seats are closed by the default: the
    algebra side carries its proof. -/
theorem control_closed_by_default (p : Present Int) :
    ∃ s : SeatUnder defaultOptionMs Int, s = SeatUnder.closed p :=
  ⟨SeatUnder.closed p, rfl⟩

/-- The default opens nothing: the ledger is empty,
    which is itself the audit. -/
theorem default_opens_nothing :
    defaultOptionMs.opened = [] := rfl

/-- Opening a place names it in the ledger; the
    opened seat cannot pretend to be closed. -/
def openPlace (opt : OptionMs) (name : String) : OptionMs :=
  { opt with opened := name :: opt.opened }

theorem opened_place_is_named (name : String) :
    (openPlace defaultOptionMs name).opened = [name] := rfl

/-- Arithmetic is analysis, control is algebra:
    the two sides are different births, and the
    default keeps them apart. -/
theorem sides_are_apart :
    defaultOptionMs.numberSide ≠ defaultOptionMs.controlSide := by
  decide

end Lambek
