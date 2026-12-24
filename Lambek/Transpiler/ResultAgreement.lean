import Lambek.Transpiler.ComparisonTier

-- Result agreement: interpreter and native agree
-- on asserted words. Open seats stay named.
namespace Lambek.Transpiler

/-- Ledger: seats that stay open. -/
axiom open_seat : String → String

/-- Agreement proposition shape. -/
def agrees (interp native : Int) : Prop := interp = native

/-- Agreement closes when values match. -/
theorem agrees_refl (v : Int) : agrees v v := rfl

end Lambek.Transpiler
