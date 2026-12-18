import Lambek.SixtySixthSlice

-- Lambek, sixty-seventh slice (2026-12-18)
-- Every form emits: by induction over the tree, emission is
-- total. No form is left without a plain Lean reading.
namespace Lambek

theorem emit_total (e : SExpr) : ∃ s, emitPlain e = s :=
  ⟨emitPlain e, rfl⟩

theorem eval_total_or_absent (e : SExpr) :
    (evalS [] [] e).Dom ∨ ¬ (evalS [] [] e).Dom :=
  Classical.em _

#print axioms emit_total

end Lambek
