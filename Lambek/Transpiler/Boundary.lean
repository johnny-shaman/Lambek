import Lambek.Transpiler.Adjacency

-- Boundary descriptor reading for `||x||`: length and
-- forward/backward continuity, carried with the result
-- register. An empty vessel is present with length zero.
-- Void has no result seat, so its descriptor is absent;
-- its length contribution in an adjacent flow is still
-- zero. Present cannot be manufactured from absence.
namespace Lambek.Transpiler

/-- Boundary descriptor. `absent` is the descriptor of
    `!_`; `present` carries length and continuity. -/
inductive Boundary where
  | absent : Boundary
  | present (length : Nat) (forward backward : Bool) : Boundary
deriving DecidableEq, Repr

/-- Length projection. Absence contributes zero length
    without becoming an empty vessel. -/
def boundaryLength : Boundary → Nat
  | .absent => 0
  | .present n _ _ => n

/-- Result-register projection. -/
def boundaryPresent : Boundary → Bool
  | .absent => false
  | .present _ _ _ => true

/-- Adjacent boundary descriptors concatenate. Absence is
    the identity; present lengths add and continuity is
    kept only where both sides keep it. -/
def boundaryConcat : Boundary → Boundary → Boundary
  | .absent, b => b
  | a, .absent => a
  | .present n f₁ b₁, .present m f₂ b₂ =>
      .present (n + m) (f₁ && f₂) (b₁ && b₂)

/-- Present seats in a vessel tree. Void seats drop out of
    the flow; an empty vessel has no element seats. -/
def presentLen : STree → Nat
  | .void => 0
  | .nil => 0
  | .cons .void xs => presentLen xs
  | .cons _ xs => presentLen xs + 1
  | _ => 1

/-- Shape-level boundary descriptor. For a vessel, actual
    forward/backward continuity is a runtime fact supplied
    by the descriptor; void and empty vessel do not depend
    on it. Scalar and other single-result seats have one
    present seat in this model. -/
def boundaryOf (forward backward : Bool) : STree → Boundary
  | .void => .absent
  | .nil => .present 0 true true
  | t@(.cons _ _) => .present (presentLen t) forward backward
  | _ => .present 1 true true

/-- `||!_||` is absent: no descriptor result is created
    from absence. -/
theorem boundary_void_absent (forward backward : Bool) :
    boundaryOf forward backward .void = .absent :=
  rfl

/-- `||[]||` is present, length zero, continuous both ways. -/
theorem boundary_empty_present (forward backward : Bool) :
    boundaryOf forward backward .nil =
      .present 0 true true :=
  rfl

/-- Void and empty vessel have the same length projection
    but opposite result registers. They do not collapse. -/
theorem boundary_void_empty_distinguished
    (forward backward : Bool) :
    boundaryLength (boundaryOf forward backward .void) =
        boundaryLength (boundaryOf forward backward .nil) ∧
      boundaryPresent (boundaryOf forward backward .void) = false ∧
      boundaryPresent (boundaryOf forward backward .nil) = true :=
  ⟨rfl, rfl, rfl⟩

/-- Scalar zero is one present seat, distinct from both
    void and the empty vessel. -/
theorem boundary_zero_present (forward backward : Bool) :
    boundaryOf forward backward (.num 0) =
      .present 1 true true :=
  rfl

/-- Absence is the left identity for adjacent descriptors. -/
theorem boundaryConcat_absent_left (b : Boundary) :
    boundaryConcat .absent b = b :=
  rfl

/-- Absence is also the right identity. -/
theorem boundaryConcat_absent_right (b : Boundary) :
    boundaryConcat b .absent = b := by
  cases b <;> rfl

/-- Adjacent descriptor lengths add, including absence. -/
theorem boundaryConcat_length (a b : Boundary) :
    boundaryLength (boundaryConcat a b) =
      boundaryLength a + boundaryLength b := by
  cases a <;> cases b <;> simp [boundaryConcat, boundaryLength]

/-- Adjacent result presence is the disjunction of the
    two result registers. -/
theorem boundaryConcat_present (a b : Boundary) :
    boundaryPresent (boundaryConcat a b) =
      (boundaryPresent a || boundaryPresent b) := by
  cases a <;> cases b <;> simp [boundaryConcat, boundaryPresent]

/-- In an adjacent flow, `||!_||` changes neither the
    descriptor nor its length: contribution zero, result
    still absent on its own. -/
theorem boundary_void_adjacent_identity
    (forward backward : Bool) (b : Boundary) :
    boundaryConcat (boundaryOf forward backward .void) b = b ∧
      boundaryLength
          (boundaryConcat (boundaryOf forward backward .void) b) =
        boundaryLength b :=
  ⟨rfl, rfl⟩

/-- A void element drops from vessel length; the remaining
    present element still counts. -/
theorem presentLen_void_element :
    presentLen (.cons .void (.cons (.num 7) .nil)) = 1 :=
  rfl

end Lambek.Transpiler
