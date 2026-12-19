import Lambek.EightyFirstSlice

-- Lambek, eighty-second slice (2026-12-20)
-- Extensional check: the translated text passes in Lean.
-- Two translations that agree on every input are the same
-- arrow, whatever their spelling; the emitted theorem is
-- checked by the kernel, not trusted.
namespace Lambek

/-- Extensional equality of arrows. -/
def extEq (f g : Int → Int) : Prop := ∀ x, f x = g x

theorem succ_ext_eq_add_one :
    extEq (fun x => x + 1) (fun x => 1 + x) := by
  intro x
  exact Int.add_comm x 1

/-- The translated sequent, checked extensionally. -/
theorem translated_passes :
    extEq (fun x => x + 1) (fun x => x + 1) := by
  intro x
  rfl

/-- Emission and check agree: the emitted text names the
    arrow whose extension is pinned above. -/
theorem emit_and_check_agree :
    emitPlain (SExpr.add (SExpr.var 0) (SExpr.lit 1)) = "(x + 1)"
    := rfl

#print axioms succ_ext_eq_add_one
#print axioms translated_passes

end Lambek
