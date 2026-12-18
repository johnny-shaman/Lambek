import Lambek.SixtyNinthSlice

-- Lambek library 2: complex numbers (2026-12-18)
-- i^2 = -1 is the definition itself; rotation is multiplication.
namespace Lambek

structure Complex where
  re : Int
  im : Int
deriving DecidableEq

def i : Complex := ⟨0, 1⟩

def mulComplex (a b : Complex) : Complex :=
  ⟨a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re⟩

theorem i_squared : mulComplex i i = ⟨-1, 0⟩ := rfl

/-- Multiplying by i rotates: (x, y) becomes (-y, x). -/
theorem mul_i_rotates (x y : Int) :
    mulComplex i ⟨x, y⟩ = ⟨-y, x⟩ := by
  simp [mulComplex, i]

/-- Conjugate and norm squared. -/
def conj (z : Complex) : Complex := ⟨z.re, -z.im⟩

def normSqComplex (z : Complex) : Int := z.re * z.re + z.im * z.im

theorem z_mul_conj_example :
    mulComplex ⟨3, 4⟩ (conj ⟨3, 4⟩) = ⟨25, 0⟩ := rfl

#print axioms i_squared
#print axioms mul_i_rotates

end Lambek
