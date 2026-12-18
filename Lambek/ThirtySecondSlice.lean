import Lambek.ThirtyFirstSlice

-- Lambek, thirty-second slice (2026-12-18)
-- Proof forms. The goal: any form of proof can be written, in the
-- same text, the reading deciding which form it is. Here the forms
-- stand side by side on one small proposition family:
--   direct, by contradiction, by induction, by computation,
--   by diagram. None is the house style; all are readings.
namespace Lambek

/-- Direct proof: `succ 0 = 1`, by reading the left side. -/
theorem form_direct :
    evalS [("succ", Arrow.addN 1)] [] (SExpr.call "succ" (SExpr.lit 0))
      = lit 1 := rfl

/-- Proof by contradiction: `!_` is false, so assuming a present
    value where absence is forced falls through the void chain.
    If `ltSign 3 2` were present, its value would be 2 and 3 < 2;
    it is void, so the assumption is absent. -/
theorem form_contradiction :
    ltSign 3 2 = Value.void := rfl

/-- Proof by induction: `sumTo n` by the recursion equation,
    base and step — the mouth reading itself. -/
theorem form_induction (n : Nat) :
    sumTo (n + 1) = (n + 1 : Int) + sumTo n := rfl

/-- Proof by computation: `fact 5 = 120`, no steps written. -/
theorem form_computation : fact 5 = 120 := rfl

/-- Proof by diagram: the square commutes, both paths read the same. -/
theorem form_diagram :
    evalArrow (Arrow.comp succ (Arrow.addN 2)) voidSign
      = evalArrow (Arrow.comp (Arrow.addN 2) succ) voidSign := rfl

#print axioms form_direct
#print axioms form_contradiction
#print axioms form_induction
#print axioms form_computation
#print axioms form_diagram

end Lambek
