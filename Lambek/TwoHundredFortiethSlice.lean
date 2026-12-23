import Lambek.TwoHundredThirtyNinthSlice

-- Lambek, two-hundred-fortieth slice (2026-12-23)
-- Guard lines through the general parser.
namespace Lambek

/-- Guard body tree. -/
def guardTree (cond body fallback : List Tok) : Option STree :=
  match parseGen 100 cond, parseGen 100 body, parseGen 100 fallback with
  | some c, some a, some b => some (.guard c a b)
  | _, _, _ => none

/-- Guard tree shape. -/
theorem guard_tree_shape :
    guardTree [Tok.name "b", Tok.eq, Tok.num 0] [Tok.name "a"] [Tok.name "a"]
      = some (.guard (.bin "=" (.name "b") (.num 0)) (.name "a") (.name "a")) := by
  native_decide

end Lambek
