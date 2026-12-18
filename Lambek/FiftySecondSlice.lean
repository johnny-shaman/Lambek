import Lambek.FiftyFirstSlice

-- Lambek, fifty-second slice (2026-12-18)
-- Lawvere's fixed point theorem, inside Lambek. If a point-surjective
-- map `A → (A → B)` exists, every endomap on `B` has a fixed point.
-- In Sign this is not an exotic import: a name and its contents are
-- exchangeable, recursion is the trivial rewrite applied to itself,
-- and self-reference by completeness is exactly the fixed point
-- Lawvere guarantees. Diagonalization, Cantor, Gödel, and the
-- Y combinator are all this one theorem wearing different clothes.
namespace Lambek

/-- Lawvere's fixed point theorem. Given `φ : A → (A → B)` that is
    point-surjective (every `g : A → B` is `φ a` for some `a`),
    every `f : B → B` has a fixed point. -/
theorem lawvere_fixed_point {A B : Type}
    (φ : A → (A → B))
    (hφ : ∀ g : A → B, ∃ a, φ a = g)
    (f : B → B) :
    ∃ b, f b = b := by
  obtain ⟨a, ha⟩ := hφ (fun x => f (φ x x))
  exact ⟨φ a a, (congrFun ha a).symm⟩

/-- The diagonal is the whole proof: `φ a a`, self-application.
    In Sign, self-application is a definition calling its own
    name — the trivial rewrite, and the fixed point is the
    recursion itself. -/
theorem diagonal_is_fixed_point {A B : Type}
    (φ : A → (A → B)) (a : A) (f : B → B)
    (ha : φ a = fun x => f (φ x x)) :
    f (φ a a) = φ a a :=
  (congrFun ha a).symm

#print axioms lawvere_fixed_point
#print axioms diagonal_is_fixed_point

end Lambek
