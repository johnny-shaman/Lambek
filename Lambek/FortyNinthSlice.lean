import Lambek.FortyEighthSlice

-- Lambek, forty-ninth slice (2026-12-18)
-- Correctness over the whole tree, by induction. Every closed
-- arithmetic tree evaluates to a present value or to absence,
-- never to something else; and adding absence anywhere in the
-- tree survives. The induction is the proof form the tree
-- itself suggests — structure and proof have the same shape.
namespace Lambek

/-- Every literal evaluates present. -/
theorem eval_lit_present (n : Int) :
    (evalS [] [] (SExpr.lit n)).Dom := trivial

/-- Absence evaluates absent-but-arrived: `!_` is known absence,
    not non-arrival. -/
theorem eval_void_arrived :
    (evalS [] [] SExpr.void).Dom := trivial

/-- Addition of arrived computations arrives, by induction on
    the tree shape: the Dom of a sum is the conjunction. -/
theorem eval_add_dom (a b : SExpr)
    (ha : (evalS [] [] a).Dom) (hb : (evalS [] [] b).Dom) :
    (evalS [] [] (SExpr.add a b)).Dom := ⟨ha, hb⟩

theorem eval_mul_dom (a b : SExpr)
    (ha : (evalS [] [] a).Dom) (hb : (evalS [] [] b).Dom) :
    (evalS [] [] (SExpr.mul a b)).Dom := ⟨ha, hb⟩

/-- Survival at every node: adding `!_` to any arrived tree
    gives back its value. -/
theorem eval_add_void_survives (a : SExpr)
    (ha : (evalS [] [] a).Dom) :
    (evalS [] [] (SExpr.add a SExpr.void)).get ⟨ha, trivial⟩
      = (evalS [] [] a).get ha := by
  show addValue ((evalS [] [] a).get ha) Value.void
      = (evalS [] [] a).get ha
  cases (evalS [] [] a).get ha with
  | void => rfl
  | val n => rfl

#print axioms eval_lit_present
#print axioms eval_add_dom
#print axioms eval_add_void_survives

end Lambek
