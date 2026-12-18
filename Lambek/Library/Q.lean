import Lambek.SeventiethSlice

-- Lambek library: Q (2026-12-18)
-- The rationals, born as fraction literals. `3/4` is a rational
-- as written; equality is cross-multiplication, so 2/4 = 1/2
-- without crushing either side first.
namespace Lambek

/-- Rational equality by cross-multiplication. -/
def qEq (a b : Fraction) : Bool :=
  a.num * b.den = b.num * a.den

theorem q_half : qEq ⟨2, 4⟩ ⟨1, 2⟩ = true := rfl

theorem q_not_equal : qEq ⟨1, 3⟩ ⟨1, 2⟩ = false := rfl

/-- Addition of rationals, as written. -/
def qAdd (a b : Fraction) : Fraction :=
  ⟨a.num * b.den + b.num * a.den, a.den * b.den⟩

theorem q_add_example : qEq (qAdd ⟨1, 2⟩ ⟨1, 3⟩) ⟨5, 6⟩ = true := rfl

/-- Multiplication of rationals. -/
def qMul (a b : Fraction) : Fraction :=
  ⟨a.num * b.num, a.den * b.den⟩

theorem q_mul_example : qEq (qMul ⟨2, 3⟩ ⟨3, 4⟩) ⟨1, 2⟩ = true := rfl

/-- Every integer is a rational with denominator 1. -/
def qOfInt (n : Int) : Fraction := ⟨n, 1⟩

theorem q_of_int : qEq (qOfInt 3) ⟨6, 2⟩ = true := rfl

#print axioms q_half
#print axioms q_add_example
#print axioms q_mul_example

end Lambek
