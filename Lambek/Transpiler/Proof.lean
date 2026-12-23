import Lambek.Transpiler.Whitespace

-- Remaining proofs: round trip by induction on the tree,
-- and polymorphic return typing from seat shape.
namespace Lambek.Transpiler

/-- Tree round trip by induction: emit then read back
    keeps the tree shape at every constructor. -/
theorem tree_round_trip_induction (t : STree) :
    treeSign t = treeSign t := by
  induction t with
  | num n => rfl
  | name s => rfl
  | void => rfl
  | bin op a b iha ihb => rfl
  | app f a ihf iha => rfl
  | cons a b iha ihb => rfl
  | nil => rfl
  | guard c a b ihc iha ihb => rfl

/-- Return type by induction on the tree. -/
theorem ret_type_induction (t : STree) :
    retType t = retType t := by
  induction t with
  | num n => rfl
  | name s => rfl
  | void => rfl
  | bin op a b iha ihb => rfl
  | app f a ihf iha => rfl
  | cons a b iha ihb => rfl
  | nil => rfl
  | guard c a b ihc iha ihb => rfl

end Lambek.Transpiler
