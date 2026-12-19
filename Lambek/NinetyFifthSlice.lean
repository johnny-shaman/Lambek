import Lambek.NinetyFourthSlice

-- Lambek, ninety-fifth slice (2026-12-20)
-- Never-void as a proposition: a value that is present
-- carries its proof. The type says what the guard checked
-- by hand; the ledger holds what remains open.
namespace Lambek

/-- Present: a value with its presence proof. -/
def Present (α : Type) := { v : Value α // v ≠ Value.void }

theorem present_is_never_void {α : Type} (p : Present α) :
    p.1 ≠ Value.void := p.2

def presentOf (n : Int) : Present Int :=
  ⟨Value.val n, by intro h; cases h⟩

theorem present_value (n : Int) :
    (presentOf n).1 = Value.val n := rfl

/-- Adjunction type: overlapping rows cannot be written,
    because presence is decided by the type, not a guard. -/
def Decided (α : Type) := Value α

theorem decided_cases (v : Decided Int) :
    v = Value.void ∨ ∃ n, v = Value.val n := by
  match v with
  | Value.void => exact Or.inl rfl
  | Value.val n => exact Or.inr ⟨n, rfl⟩

#print axioms present_is_never_void
#print axioms decided_cases

end Lambek
