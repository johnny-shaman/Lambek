import Lambek.TwoHundredThirtySeventhSlice

-- Lambek, two-hundred-thirty-eighth slice (2026-12-23)
-- Bracket and get in the general parser, fuel-bounded.
namespace Lambek

/-- Parse with brackets and get, fuel-bounded. -/
def parseGen : Nat → List Tok → Option STree
  | 0, _ => none
  | _ + 1, [] => none
  | _ + 1, [Tok.lbrack, Tok.rbrack] => some .nil
  | fuel + 1, Tok.lbrack :: rest =>
      match rest.reverse with
      | Tok.rbrack :: inner =>
          match splitComma inner.reverse 0 [] with
          | some (a, b) =>
              match parseGen fuel a, parseGen fuel b with
              | some x, some y => some (.cons x y)
              | _, _ => none
          | none => parseGen fuel inner.reverse
      | _ => none
  | fuel + 1, a :: Tok.apos :: rest =>
      match parseAtom a, parseGen fuel rest with
      | some x, some y => some (.bin "'" x y)
      | _, _ => none
  | _ + 1, toks => parseToks toks

/-- Bracket cons parses. -/
theorem parse_bracket_cons :
    parseGen 10 [Tok.lbrack, Tok.name "a", Tok.comma, Tok.num 0, Tok.rbrack]
      = some (.cons (.name "a") (.num 0)) := by native_decide

/-- Get parses. -/
theorem parse_get_gen :
    parseGen 10 [Tok.name "cell", Tok.apos, Tok.num 1]
      = some (.bin "'" (.name "cell") (.num 1)) := by native_decide

end Lambek
