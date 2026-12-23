import Lambek.TwoHundredFortiethSlice

-- Lambek, two-hundred-forty-first slice (2026-12-23)
-- Polymorphic return typing: the return type is read
-- from the seat shape, by induction on the tree.
namespace Lambek

/-- Return type of a tree, generally. -/
def retType : STree → String
  | .num _ => "Int"
  | .name _ => "α"
  | .void => "List Int"
  | .bin _ _ _ => "Int"
  | .app _ _ => "α"
  | .cons _ _ => "List Int"
  | .nil => "List Int"
  | .guard _ a _ => retType a

/-- Guard return type follows the branch. -/
theorem guard_ret_type (c a b : STree) :
    retType (.guard c a b) = retType a := rfl

/-- Cons return type is a list. -/
theorem cons_ret_type (a b : STree) :
    retType (.cons a b) = "List Int" := rfl

end Lambek
