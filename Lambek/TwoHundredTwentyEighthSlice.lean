import Lambek.TwoHundredTwentySeventhSlice

-- Lambek, two-hundred-twenty-eighth slice (2026-12-23)
-- Parser returns a tree: tokens to STree generally.
namespace Lambek

/-- Parse an atom token. -/
def parseAtom : Tok → Option STree
  | Tok.num v => some (.num v)
  | Tok.name nm => some (.name nm)
  | Tok.void => some .void
  | _ => none

/-- Operator text of a token. -/
def opText : Tok → Option String
  | Tok.plus => some "+"
  | Tok.minus => some "-"
  | Tok.star => some "*"
  | Tok.slash => some "/"
  | Tok.percent => some "%"
  | Tok.lt => some "<"
  | Tok.gt => some ">"
  | Tok.eq => some "="
  | Tok.amp => some "&&"
  | Tok.bar => some "||"
  | _ => none

/-- Parse a token list to a tree: binary operator
    binds, adjacency applies left to right. -/
def parseToks : List Tok → Option STree
  | [] => none
  | [t] => parseAtom t
  | a :: op :: rest =>
      match parseAtom a, opText op with
      | some x, some o =>
          match parseToks rest with
          | some y => some (.bin o x y)
          | none => none
      | some x, none =>
          match parseToks (op :: rest) with
          | some y => some (.app x y)
          | none => none
      | none, _ => none

/-- Guard line to tree. -/
theorem parse_guard_tree :
    parseToks [Tok.name "b", Tok.eq, Tok.num 0]
      = some (.bin "=" (.name "b") (.num 0)) := rfl

/-- Application tree. -/
theorem parse_app_tree :
    parseToks [Tok.name "foo", Tok.name "a"]
      = some (.app (.name "foo") (.name "a")) := rfl

end Lambek
