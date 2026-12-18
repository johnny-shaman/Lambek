import Lambek.SixtyNinthSlice

-- Lambek library 1: linear algebra (2026-12-18)
-- Library definitions transpile like any other definitions.
-- Vectors and matrices over the plain numbers; overloading `+`
-- for vectors uses ordinary addition grabbed by name first.
namespace Lambek

/-- Dot product. -/
def dot (a b : Vec) : Int := a.x * b.x + a.y * b.y

theorem dot_example : dot ⟨1, 2⟩ ⟨3, 4⟩ = 11 := rfl

/-- Scalar multiplication. -/
def scale (k : Int) (v : Vec) : Vec := ⟨k * v.x, k * v.y⟩

theorem scale_example : scale 3 ⟨1, 2⟩ = ⟨3, 6⟩ := rfl

/-- A 2x2 matrix acting on a vector. -/
structure Mat2 where
  a : Int
  b : Int
  c : Int
  d : Int

def matVec (m : Mat2) (v : Vec) : Vec :=
  ⟨m.a * v.x + m.b * v.y, m.c * v.x + m.d * v.y⟩

theorem matVec_identity :
    matVec ⟨1, 0, 0, 1⟩ ⟨5, 7⟩ = ⟨5, 7⟩ := rfl

/-- Determinant. -/
def det (m : Mat2) : Int := m.a * m.d - m.b * m.c

theorem det_identity : det ⟨1, 0, 0, 1⟩ = 1 := rfl

#print axioms dot_example
#print axioms matVec_identity
#print axioms det_identity

end Lambek

-- Vectors, continued: subtraction, norm squared, orthogonality.
namespace Lambek

def subVec (a b : Vec) : Vec := ⟨a.x - b.x, a.y - b.y⟩

theorem subVec_example : subVec ⟨5, 7⟩ ⟨2, 3⟩ = ⟨3, 4⟩ := rfl

def normSq (v : Vec) : Int := dot v v

theorem normSq_example : normSq ⟨3, 4⟩ = 25 := rfl

/-- Orthogonal: dot product zero. -/
theorem orthogonal_example : dot ⟨1, 0⟩ ⟨0, 1⟩ = 0 := rfl

/-- Vector addition commutes, componentwise. -/
theorem addVec_comm (a b : Vec) : addVec a b = addVec b a := by
  cases a; cases b
  simp [addVec, addOrdinary, Int.add_comm]

#print axioms subVec_example
#print axioms normSq_example
#print axioms orthogonal_example

end Lambek
