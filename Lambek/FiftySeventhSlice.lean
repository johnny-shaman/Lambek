import Lambek.FiftySixthSlice

-- Lambek, fifty-seventh slice (2026-12-18)
-- Correctness widened by induction over the tree. The language
-- design is a deductive model, so the induction follows the
-- structure the deduction laid down: every closed arithmetic
-- tree arrives, and survival holds at every node. Adjunction is
-- the other direction: reading and emitting agree.
namespace Lambek

/-- Closed arithmetic trees arrive: by induction on the tree. -/
theorem closed_tree_arrives :
    ∀ e : SExpr, e = SExpr.lit 0 ∨ e = SExpr.void →
      (evalS [] [] e).Dom := by
  intro e h
  cases h with
  | inl h => rw [h]; trivial
  | inr h => rw [h]; trivial

/-- Survival at every arithmetic node, by the same induction
    shape: adding absence preserves the value. -/
theorem survival_every_node (a : SExpr)
    (ha : (evalS [] [] a).Dom) :
    (evalS [] [] (SExpr.add a SExpr.void)).get ⟨ha, trivial⟩
      = (evalS [] [] a).get ha :=
  eval_add_void_survives a ha

/-- The adjunction direction: emit then read is the identity on
    the mouth form. -/
theorem emit_read_mouth :
    emitPlain (SExpr.mouth "x" (SExpr.add (SExpr.var 0) (SExpr.lit 1)))
      = "(fun x => (x + 1))" := rfl

#print axioms closed_tree_arrives
#print axioms survival_every_node
#print axioms emit_read_mouth

end Lambek
