import Lambek.SeventhSlice

-- Lambek, eighth slice (2026-12-18)
-- Proof by computation, in its smallest form:
--   succ : [+ 1]
--   succ 0 = 1
-- Writing the proposition is already the derivation: the equation is
-- checked by reading (normalizing) the left-hand side. No tactic, no
-- separate proof script — the text, read as a proof, is the proof.
namespace Lambek

/-- `succ : [+ 1]` -/
def succ : Arrow := Arrow.addN 1

/-- `succ 0 = 1`, proved by computation alone. -/
theorem succ_zero : evalArrow succ (lit 0) = lit 1 := rfl

/-- The same proof with the rewrite made explicit:
    `rw succ [+ 1]`, then compute. In Sign a name and its contents are
    exchangeable (a definition is a snapshot), so whether the rewrite
    is implicit or written out, it is the same proof. -/
theorem succ_zero_rw : evalArrow succ (lit 0) = lit 1 := by
  show evalArrow (Arrow.addN 1) (lit 0) = lit 1
  rfl

/-- The same proposition, emitted as Lean text. -/
def emitSucc : String :=
  "def succ : Sign Int → Sign Int := " ++ emitArrow succ

set_option maxRecDepth 8192 in
theorem emitSucc_example :
    emitSucc = "def succ : Sign Int → Sign Int := (fun x => x.map (addValue (Value.val 1)))" := rfl

#print axioms succ_zero

end Lambek
