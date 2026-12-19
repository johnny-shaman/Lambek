import Lambek.EightiethSlice

-- Lambek, eighty-first slice (2026-12-20)
-- Signet: types from Lambek. A proposition is a type, a
-- tactic is sequent calculus made explicit. The skew
-- Boolean is a selector (K/SK): present selects, absence
-- falls through — skewed by specification, not symmetric.
namespace Lambek

/-- Skew Boolean: present selects the first, `!_` the second. -/
def skewBool (cond : Value Int) (a b : Sign Int) : Sign Int :=
  branch cond a b

theorem skew_present_selects :
    skewBool (Value.val 1) (lit 10) (lit 20) = lit 10 := rfl

theorem skew_void_falls :
    skewBool Value.void (lit 10) (lit 20) = lit 20 := rfl

/-- Not symmetric: swapping branches changes the answer. -/
theorem skew_not_symmetric :
    (skewBool (Value.val 1) (lit 10) (lit 20)).get trivial
      ≠ (skewBool (Value.val 1) (lit 20) (lit 10)).get trivial := by
  decide

/-- Signet: a proposition as a type, proof as its term. -/
def SignetProp (a b : Int) : Prop := a + b = b + a

theorem signet_proof (a b : Int) : SignetProp a b :=
  Int.add_comm a b

#print axioms skew_present_selects
#print axioms signet_proof

end Lambek
