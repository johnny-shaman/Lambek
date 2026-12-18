import Lambek.SixtyNinthSlice

-- Lambek, seventieth slice (2026-12-18)
-- A fraction literal: `3/4` written attached is a fraction,
-- born as a rational. `3 / 4` with spaces is division, evaluated.
-- Attachment is birth, spacing is operation — the same discipline
-- as attached negatives and the literal births.
namespace Lambek

/-- A fraction literal, numerator and denominator as written. -/
structure Fraction where
  num : Int
  den : Int
deriving DecidableEq, Repr

/-- The value of the literal, as a pair kept exact. -/
def fractionValue (f : Fraction) : Int × Int := (f.num, f.den)

theorem fraction_literal : fractionValue ⟨3, 4⟩ = (3, 4) := rfl

/-- Division evaluates; the literal does not need to. -/
theorem division_evaluates : (3 : Int) / 4 = 0 := rfl

/-- Attached is a birth, spaced is an operation: the token
    streams differ. `3/4` is one literal; `3 / 4` is three tokens. -/
theorem attached_is_literal :
    tokenize 100 "3/4".toList = [Tok.fracLit 3 4] := rfl

theorem spaced_is_division :
    tokenize 100 "3 / 4".toList
      = [Tok.num 3, Tok.slash, Tok.num 4] := rfl

#print axioms fraction_literal
#print axioms division_evaluates
#print axioms attached_is_literal
#print axioms spaced_is_division

end Lambek
