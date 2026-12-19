import Lambek.SeventyThirdSlice

-- Lambek, seventy-fourth slice (2026-12-19)
-- Range, get, and comparison through the program reader:
-- the tiers gather first, application fires last. A range
-- definition, a get by literal key, a comparison whose
-- failure is absence.
namespace Lambek

theorem range_def_reads :
    parseRange (tokenize 100 "[1 ~ 4]".toList) = some (1, 4)
    := by native_decide

theorem range_gathers :
    resolveSeats (rangeSeats 1 4) = [1, 2, 3] := rfl

theorem get_by_key :
    getField [("x", Value.val 1), ("y", Value.val 2)] "y"
      = Value.val 2 := rfl

/-- Comparison: present when it holds, absence when it fails. -/
def compareSign (a b : Int) : Sign Int :=
  if a < b then lit b else voidSign

theorem compare_holds :
    (compareSign 1 2).get trivial = Value.val 2 := rfl

theorem compare_fails_is_absence :
    compareSign 2 1 = voidSign := rfl

#print axioms range_gathers
#print axioms compare_holds

end Lambek
