import Lambek.TwoHundredTwentyEighthSlice

-- Lambek, two-hundred-twenty-ninth slice (2026-12-23)
-- Bracket and get in the tree parser.
namespace Lambek

/-- Split at top-level comma. -/
def splitComma : List Tok → Nat → List Tok → Option (List Tok × List Tok)
  | [], _, _ => none
  | Tok.comma :: rest, 0, acc => some (acc.reverse, rest)
  | Tok.lbrack :: rest, d, acc => splitComma rest (d + 1) (Tok.lbrack :: acc)
  | Tok.rbrack :: rest, d + 1, acc => splitComma rest d (Tok.rbrack :: acc)
  | t :: rest, d, acc => splitComma rest d (t :: acc)

/-- Bracket contents to tree. -/
theorem bracket_tree :
    splitComma [Tok.name "a", Tok.comma, Tok.num 0] 0 []
      = some ([Tok.name "a"], [Tok.num 0]) := rfl

end Lambek
