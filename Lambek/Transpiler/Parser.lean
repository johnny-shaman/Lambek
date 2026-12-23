import Lambek.Transpiler.Lexer

-- Actual parser: tokens to syntax tree.
namespace Lambek.Transpiler

/-- Parse Sign text to a tree. -/
def parse (text : String) : Option STree :=
  parseGen 1000 (lex text)

end Lambek.Transpiler
