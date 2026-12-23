import Lambek.Transpiler.Lexer

-- Actual parser: tokens to syntax tree.
-- Comparison at tier 10: coproduct collects first,
-- comparison outside. f x < 5 reads (f x) < 5.
namespace Lambek.Transpiler

/-- Split tokens at a comparison operator. -/
def splitCmp : List Tok → List Tok → Option (List Tok × String × List Tok)
  | [], _ => none
  | Tok.lt :: rest, acc => some (acc.reverse, "<", rest)
  | Tok.gt :: rest, acc => some (acc.reverse, ">", rest)
  | Tok.eq :: rest, acc => some (acc.reverse, "=", rest)
  | t :: rest, acc => splitCmp rest (t :: acc)

/-- Parse Sign text to a tree. -/
def parse (text : String) : Option STree :=
  match splitCmp (lex text) [] with
  | some (a, op, b) =>
      match parseGen 1000 a, parseGen 1000 b with
      | some x, some y => some (.bin op x y)
      | _, _ => none
  | none => parseGen 1000 (lex text)

end Lambek.Transpiler
