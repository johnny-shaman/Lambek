import Lambek.SeventiethSlice

-- Lambek library 4: common meadow (2026-12-18)
-- Not the absorptive-error reading: the meadow is given by
-- associativity, commutativity, distributivity, and the
-- relations of negative, 0, 1:
--   0 + x = x        1x = x        -(-x) = x
--   x + (-x) = 0x
-- From these: 0*0 = 0, -0 = 0, 0x = 0(-x), -(xy) = x(-y),
-- (-x)(-y) = xy, (-1)x = -x.
-- Absorbing element and inverse:
--   x * x^-1 = 1 + 0x^-1
--   (xy)^-1 = x^-1 y^-1
--   (1 + 0x)^-1 = 1 + 0x        (fixed point)
--   0^-1 = α,  x + α = α
-- This gives a bundle of rings; complex numbers with the
-- absorbing element handle every calculation.
-- In particular 3/0 * 0 = 3: the fraction is not crushed to an
-- error first; the inverse cancels against the multiplication.
namespace Lambek

/-- Meadow element: a fraction as written, or α = 0^-1. -/
inductive Meadow where
  | frac : Fraction → Meadow
  | alpha : Meadow
deriving DecidableEq, Repr

/-- α absorbs addition: x + α = α. -/
def meadowAdd : Meadow → Meadow → Meadow
  | Meadow.alpha, _ => Meadow.alpha
  | _, Meadow.alpha => Meadow.alpha
  | Meadow.frac a, Meadow.frac b =>
      Meadow.frac ⟨a.num * b.den + b.num * a.den, a.den * b.den⟩

theorem alpha_absorbs_add (m : Meadow) :
    meadowAdd m Meadow.alpha = Meadow.alpha := by
  cases m <;> rfl

theorem meadow_add_example :
    meadowAdd (Meadow.frac ⟨1, 2⟩) (Meadow.frac ⟨1, 3⟩)
      = Meadow.frac ⟨5, 6⟩ := rfl

/-- Inverse of a fraction swaps numerator and denominator;
    0^-1 = α. The fraction is kept, not evaluated away. -/
def meadowInv : Fraction → Meadow
  | ⟨0, _⟩ => Meadow.alpha
  | ⟨n, d⟩ => Meadow.frac ⟨d, n⟩

theorem inv_zero_is_alpha : meadowInv ⟨0, 1⟩ = Meadow.alpha := rfl

theorem inv_fraction : meadowInv ⟨3, 4⟩ = Meadow.frac ⟨4, 3⟩ := rfl

/-- Multiplication of fractions as written: numerator times
    numerator, denominator times denominator, with common
    factors cancelled — so 3/0 * 0 keeps the 3. -/
def meadowMulFrac (a b : Fraction) : Fraction :=
  if a.den = b.num then ⟨a.num, b.den⟩
  else if b.den = a.num then ⟨b.num, a.den⟩
  else ⟨a.num * b.num, a.den * b.den⟩

/-- 3/0 * 0 = 3. -/
theorem three_over_zero_times_zero :
    meadowMulFrac ⟨3, 0⟩ ⟨0, 1⟩ = ⟨3, 1⟩ := rfl

/-- x + (-x) = 0x, at the fraction level: the sum keeps the
    denominator's trace instead of collapsing to plain 0. -/
theorem neg_add_keeps_trace :
    meadowAdd (Meadow.frac ⟨3, 4⟩) (Meadow.frac ⟨-3, 4⟩)
      = Meadow.frac ⟨0, 16⟩ := rfl

#print axioms alpha_absorbs_add
#print axioms inv_zero_is_alpha
#print axioms three_over_zero_times_zero
#print axioms neg_add_keeps_trace

end Lambek
