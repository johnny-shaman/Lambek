import Lambek.FortyNinthSlice

-- Lambek, fiftieth slice (2026-12-18)
-- Proof by adjunction alone, made formal. An adjunction is two
-- directions with a unit and a counit satisfying the triangle
-- identities: going there and back is the identity, both ways.
-- In Lambek the two directions are reading and emitting; here
-- the shape is pinned on delay/force, Sign's own adjunction:
-- `$` lifts, `@` forces, and the triangles commute.
namespace Lambek

/-- An adjunction between two kinds of things, as data:
    functors both ways, unit, counit, triangle identities. -/
structure Adjunction (C D : Type) where
  F : C → D
  G : D → C
  unit : (c : C) → C
  counit : (d : D) → D
  triangle_left : ∀ c, G (F c) = c
  triangle_right : ∀ d, F (G d) = d

/-- Delay/force as an adjunction on computations: `$` and `@`
    are inverse readings, and both triangles are `rfl`. -/
def delayForceAdjunction : Adjunction (Sign Int) (Delay Int) where
  F := delay
  G := force
  unit := fun x => force (delay x)
  counit := fun d => delay (force d)
  triangle_left := fun _ => rfl
  triangle_right := fun d => by
    funext u
    cases u
    rfl

theorem adjunction_triangles :
    (∀ x : Sign Int, force (delay x) = x)
      ∧ (∀ d : Delay Int, delay (force d) = d) :=
  ⟨delayForceAdjunction.triangle_left,
   delayForceAdjunction.triangle_right⟩

#print axioms adjunction_triangles

end Lambek
