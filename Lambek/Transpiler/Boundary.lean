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

/-- Result register at shape level: void is absent, every
    other seat shape here has a result seat. -/
def resultPresent : STree → Bool
  | .void => false
  | _ => true

/-- The boundary descriptor preserves the result register:
    length and continuity are read, present is not created
    or erased by taking the boundary. -/
theorem boundaryOf_preserves_result
    (forward backward : Bool) (t : STree) :
    boundaryPresent (boundaryOf forward backward t) =
      resultPresent t := by
  cases t <;> rfl

/-- A descriptor whose result register is absent is the
    absent descriptor itself. -/
theorem absent_of_result_absent (d : Boundary)
    (h : boundaryPresent d = false) :
    d = .absent := by
  cases d with
  | absent => rfl
  | present n f b => simp [boundaryPresent] at h

/-- Forced form, result side: any boundary operator that
    preserves the result register sends `!_` to absent.
    A present length-zero descriptor would manufacture a
    result from absence. -/
theorem boundary_void_forced_by_result_preservation
    (norm : STree → Boundary)
    (h : ∀ t, boundaryPresent (norm t) = resultPresent t) :
    norm .void = .absent :=
  absent_of_result_absent (norm .void) (by rw [h]; rfl)

/-- Forced form, adjacency side: the unique descriptor
    that is a left identity for every adjacent descriptor
    is absent. In particular no present descriptor, even
    length zero, is that identity. -/
theorem identity_forces_absent (d : Boundary)
    (h : ∀ b, boundaryConcat d b = b) :
    d = .absent := by
  have h' := h .absent
  cases d with
  | absent => rfl
  | present n f b => simp [boundaryConcat] at h'

/-- Void drops out of an adjacent flow, so its boundary
    descriptor is the adjacency identity; by uniqueness
    that descriptor is absent and contributes length 0. -/
theorem boundary_void_forced_by_adjacency_identity
    (norm : STree → Boundary)
    (h : ∀ b, boundaryConcat (norm .void) b = b) :
    norm .void = .absent ∧ boundaryLength (norm .void) = 0 := by
  have h_absent : norm .void = .absent :=
    identity_forces_absent (norm .void) h
  exact ⟨h_absent, by rw [h_absent]; rfl⟩

/-- The empty-vessel descriptor is present length zero,
    but it is not the adjacency identity over all
    descriptors: concatenating it with absence stays
    present. Empty vessel and void therefore remain
    distinct at the descriptor level. -/
theorem empty_descriptor_not_identity :
    boundaryConcat (.present 0 true true) .absent ≠ .absent := by
  simp [boundaryConcat]

/-- Nested vessel seat: `[[1 2] 3]`, also the data of a
    comma factor form `([1 2], 3)`. The row vessel stands
    as one element/factor, so boundary length is two. -/
theorem boundary_nested_length (forward backward : Bool) :
    boundaryLength
        (boundaryOf forward backward
          (.cons
            (.cons (.num 1) (.cons (.num 2) .nil))
            (.cons (.num 3) .nil))) = 2 :=
  rfl

/-- Flat vessel seat: `[1 2 3]`. Boundary length is three. -/
theorem boundary_flat_length (forward backward : Bool) :
    boundaryLength
        (boundaryOf forward backward
          (.cons (.num 1)
            (.cons (.num 2) (.cons (.num 3) .nil)))) = 3 :=
  rfl

/-- Adjacency in a flow is a different seat: `[1 2]`
    adjacent to singleton `[3]` concatenates flat, with
    length three. Flattening belongs to the flow seat,
    not to equality. -/
theorem adjacency_flow_flattens_to_three :
    vesselConcat
        (.cons (.num 1) (.cons (.num 2) .nil))
        (.cons (.num 3) .nil)
      = .cons (.num 1)
          (.cons (.num 2) (.cons (.num 3) .nil)) ∧
      vesselLen
        (vesselConcat
          (.cons (.num 1) (.cons (.num 2) .nil))
          (.cons (.num 3) .nil)) = 3 :=
  ⟨rfl, rfl⟩

/-- Comma factors keep multidimensional rows: two factors,
    whether the row is written with brackets or as a plain
    factor flow `1 2, 3 4` at the factor seat. -/
theorem comma_rows_two_factors :
    ([.cons (.num 1) (.cons (.num 2) .nil),
      .cons (.num 3) (.cons (.num 4) .nil)] : List STree).length = 2 :=
  rfl

/-- Equality necessity check. Deep data equality must be a
    congruence for boundary length (and likewise length
    and get): equal data cannot have boundary lengths two
    and three. Therefore nested/factor data `[[1 2] 3]`
    cannot be deep-equal to flat data `[1 2 3]`; the
    `!_` answer is forced by the seat distinction, not
    by an extra vessel-identity rule in equality.
    Abolishing it while keeping nested length two and
    flat length three would break congruence. -/
theorem equality_congruence_forces_nested_ne_flat
    (eq : STree → STree → Bool) (forward backward : Bool)
    (h : ∀ a b, eq a b = true →
      boundaryLength (boundaryOf forward backward a) =
        boundaryLength (boundaryOf forward backward b)) :
    eq
        (.cons
          (.cons (.num 1) (.cons (.num 2) .nil))
          (.cons (.num 3) .nil))
        (.cons (.num 1)
          (.cons (.num 2) (.cons (.num 3) .nil))) ≠ true := by
  intro heq
  have hlen := h _ _ heq
  rw [boundary_nested_length, boundary_flat_length] at hlen
  omega

end Lambek.Transpiler
