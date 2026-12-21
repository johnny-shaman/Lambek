import Lambek.HundredTwentySecondSlice

-- Lambek, hundred-twenty-third slice (2026-12-21)
-- Tightening the default option.ms model of slice 122.
-- There, an opened seat could still be written under
-- the default even though the default opens nothing:
-- the ledger was a field beside the seat, not a proof
-- the seat carries. Here an opened seat must carry
-- membership of its name in the option's opened list,
-- so under the default every seat is closed, by type.
-- Arithmetic is analysis: an analysis seat is a
-- present double-double, exact on the proof side.
-- Control is algebra: a control seat is a present
-- integer. Whether Lean's analysis (reals, limits)
-- is what the analysis side finally needs stays the
-- named open question; the exact DD pair is what
-- Lean carries today.
namespace Lambek

/-- A seat under an option.ms, checked: closed by
    present proof, or opened under a name the option
    itself lists. -/
inductive CheckedSeat (opt : OptionMs) (α : Type) where
  | closed : Present α → CheckedSeat opt α
  | opened : (name : String) → name ∈ opt.opened →
      CheckedSeat opt α

/-- Under the default, no seat is opened: every seat
    is closed. The empty ledger is not a comment
    beside the seat; it is what the type says. -/
theorem default_seat_is_closed {α : Type}
    (s : CheckedSeat defaultOptionMs α) :
    ∃ p : Present α, s = CheckedSeat.closed p := by
  cases s with
  | closed p => exact ⟨p, rfl⟩
  | opened name h =>
      simp [defaultOptionMs] at h

/-- Opening a place is exactly what makes an opened
    seat writable there, and only under its name. -/
theorem opened_seat_needs_its_name (name : String) :
    name ∈ (openPlace defaultOptionMs name).opened := by
  simp [openPlace, defaultOptionMs]

def openedSeat (name : String) :
    CheckedSeat (openPlace defaultOptionMs name) Int :=
  CheckedSeat.opened name (opened_seat_needs_its_name name)

/-- Arithmetic is analysis: a present double-double. -/
def AnalysisSeat := Present DD

/-- Control is algebra: a present integer. -/
def ControlSeat := Present Int

/-- The default births numbers on the analysis side
    and control on the algebra side. -/
theorem default_births :
    defaultOptionMs.numberSide = SeatSide.analysis ∧
    defaultOptionMs.controlSide = SeatSide.algebra :=
  ⟨rfl, rfl⟩

/-- Analysis addition stays exact on the proof side:
    the value of a sum is the sum of the values. -/
theorem analysis_add_exact (a b : DD) :
    (addDD a b).value = a.value + b.value :=
  addDD_value a b

#print axioms default_seat_is_closed
#print axioms opened_seat_needs_its_name
#print axioms analysis_add_exact

end Lambek
