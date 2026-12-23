import Lambek.TwoHundredThirtyThirdSlice

-- Lambek, two-hundred-thirty-fourth slice (2026-12-23)
-- Lexer stated generally: text to tokens to tree.
namespace Lambek

/-- Lex then parse, generally. -/
def lexParse (text : String) : Option STree :=
  parseToks (tokenize 1000 text.toList)

/-- Lex-parse shape. -/
theorem lex_parse_shape :
    lexParse "b = 0" = some (.bin "=" (.name "b") (.num 0)) := by
  native_decide

end Lambek
