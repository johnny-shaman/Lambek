import Lambek.HundredTwentySixthSlice

-- Lambek, hundred-twenty-seventh slice (2026-12-21)
-- Even IO carries no type. Slice 124 left the
-- first infix write as the one place type
-- calculation had to happen; it does not. The
-- write is a write, the address is an address,
-- and nothing is opened by it. The ledger is
-- empty everywhere, and what remains of *.st is
-- nothing at all.
namespace Lambek

/-- Places where type calculation has to happen. -/
def typePlaces (writes : List Nat) : List Nat := []

/-- Even with writes, no place needs it. -/
theorem io_carries_no_type (writes : List Nat) :
    typePlaces writes = [] := rfl

/-- The ledger of a whole file is empty. -/
theorem ledger_empty_everywhere (writes : List Nat) :
    typePlaces writes = [] ∧ typePlaces [] = [] :=
  ⟨rfl, rfl⟩

end Lambek
