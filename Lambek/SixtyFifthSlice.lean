import Lambek.SixtyFourthSlice

-- Lambek, sixty-fifth slice (2026-12-18)
-- The fixed point in a library: recursion written once,
-- read as computation and as induction.
namespace Lambek

theorem library_recursion_computes : fact 6 = 720 := rfl

theorem library_recursion_induction (n : Nat) :
    sumTo (n + 1) = (n + 1 : Int) + sumTo n := rfl

#print axioms library_recursion_computes
#print axioms library_recursion_induction

end Lambek
