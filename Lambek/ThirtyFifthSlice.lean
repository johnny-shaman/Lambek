import Lambek.ThirtyFourthSlice

-- Lambek, thirty-fifth slice (2026-12-18)
-- Extending the reader: mouths `x? x + 1`, products `3, 4`,
-- sequences by adjacency `1 2 3`. Adjacency gathers (the
-- coproduct); the comma bundles without mixing (the product);
-- application still binds weakest, inside the coproduct.
namespace Lambek

/-- Parse an extended expression: mouth, product, sequence,
    application, addition — in that gathering order. -/
def parseExt (fuel : Nat) : List Tok → Option (SExpr × List Tok)
  | Tok.name param :: Tok.question :: rest =>
      match fuel with
      | 0 => none
      | fuel + 1 =>
          match parseExt fuel rest with
          | some (body, rest') => some (SExpr.mouth param body, rest')
          | none => none
  | toks =>
      match parseApp fuel toks with
      | some (lhs, Tok.comma :: rest) =>
          match fuel with
          | 0 => some (lhs, Tok.comma :: rest)
          | fuel + 1 =>
              match parseExt fuel rest with
              | some (rhs, rest') => some (SExpr.pair lhs rhs, rest')
              | none => some (lhs, Tok.comma :: rest)
      | other => other

theorem parse_mouth_text :
    parseExt 10 (tokenize 100 "x? x + 1".toList)
      = some (SExpr.mouth "x"
          (SExpr.add (SExpr.call "x" SExpr.void) (SExpr.lit 1)), [])
      := by native_decide

theorem parse_product_text :
    parseExt 10 (tokenize 100 "3, 4".toList)
      = some (SExpr.pair (SExpr.lit 3) (SExpr.lit 4), [])
      := by native_decide

/-- A sequence gathers by adjacency, and `!_` in a seat drops. -/
theorem read_sequence :
    resolveSeats [Value.val (1 : Int), Value.void, Value.val 3]
      = [1, 3] := rfl

#print axioms read_sequence

end Lambek
