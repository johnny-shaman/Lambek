import Lambek.HundredTwentyNinthSlice

-- Lambek, hundred-thirtieth slice (2026-12-21)
-- The reverse-compiler board measured that a
-- nested product outruns its type: `p : 1,2,3`
-- emits `(1, (2, 3))` under `Int × Int`. The type
-- counts the nesting. Wiring this into every
-- emit path is the next step; the shape is here.
namespace Lambek

/-- Type of a body, counting product nesting. -/
def typeOfBodyNested : SExpr → String
  | SExpr.pair a b =>
      "(" ++ typeOfBodyNested a ++ " × " ++ typeOfBodyNested b ++ ")"
  | SExpr.seqCons _ _ => "List Int"
  | SExpr.seqNil => "List Int"
  | SExpr.mouth _ (SExpr.mouth _ _) => "Int → Int → Int"
  | SExpr.mouth _ _ => "Int → Int"
  | _ => "Int"

/-- A threefold product is typed threefold. -/
theorem nested_product_typed :
    typeOfBodyNested
        (SExpr.pair (SExpr.lit 1)
          (SExpr.pair (SExpr.lit 2) (SExpr.lit 3)))
      = "(Int × (Int × Int))" := rfl

end Lambek
