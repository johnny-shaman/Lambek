import Lambek.FortySeventhSlice

-- Lambek, forty-eighth slice (2026-12-18)
-- Operator overloading in text: the operator table is a struct,
-- and a definition written before the load declaration wins.
-- Inside an overloaded body, ordinary arithmetic is grabbed by
-- name before the overload — the snapshot stays ordinary.
namespace Lambek

/-- Vector addition by overloading `+`, componentwise, using the
    ordinary addition grabbed before. -/
theorem overload_vector_add :
    addVec ⟨1, 2⟩ ⟨3, 4⟩ = ⟨4, 6⟩ := rfl

/-- The pre-declaration definition wins over the table. -/
theorem overload_first_wins :
    lookupTier [⟨"+", 99⟩, ⟨"+", 14⟩] "+" = some 99 := rfl

#print axioms overload_vector_add
#print axioms overload_first_wins

end Lambek
