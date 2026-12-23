import Lambek.TwoHundredFortyFifthSlice

-- Actual lexer: Sign text to tokens.
namespace Lambek.Transpiler

/-- Lex Sign text to tokens. -/
def lex (text : String) : List Tok :=
  tokenize 100000 text.toList

end Lambek.Transpiler
