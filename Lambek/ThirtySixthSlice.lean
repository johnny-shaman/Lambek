import Lambek.ThirtyFifthSlice

-- Lambek, thirty-sixth slice (2026-12-18)
-- Sequences and vessels in text: `1 2 3` gathers by adjacency,
-- `[1 !_ 3]` is a vessel whose seats resolve, dropping absence.
-- The vessel is the sequence made into one seat; resolving it
-- gives `1 3`. Map over a vessel fires per present seat.
namespace Lambek

/-- Parse a vessel: `[` seats `]`, seats by adjacency. -/
def parseVessel (fuel : Nat) : List Tok → Option (SExpr × List Tok)
  | Tok.lbrack :: rest =>
      match parseSeats fuel rest with
      | some (seats, Tok.rbrack :: rest') => some (seats, rest')
      | _ => none
  | _ => none
where
  parseSeats : Nat → List Tok → Option (SExpr × List Tok)
    | 0, _ => none
    | _ + 1, Tok.rbrack :: rest => some (SExpr.seqNil, Tok.rbrack :: rest)
    | fuel + 1, toks =>
        match parsePrimary toks with
        | some (seat, rest) =>
            match parseSeats fuel rest with
            | some (seats, rest') => some (SExpr.seqCons seat seats, rest')
            | none => some (SExpr.seqCons seat SExpr.seqNil, rest)
        | none => none

theorem parse_vessel_text :
    parseVessel 10 (tokenize 100 "[1 2 3]".toList)
      = some (SExpr.seqCons (SExpr.lit 1)
          (SExpr.seqCons (SExpr.lit 2)
            (SExpr.seqCons (SExpr.lit 3) SExpr.seqNil)), [])
      := by native_decide

/-- Resolving the vessel `[1 !_ 3]` drops the absent seat: `1 3`. -/
theorem vessel_resolves :
    resolveSeats [Value.val (1 : Int), Value.void, Value.val 3]
      = [1, 3] := rfl

/-- Emitting a vessel as plain Lean: a list. -/
theorem emit_vessel :
    emitPlain (SExpr.seqCons (SExpr.lit 1)
        (SExpr.seqCons (SExpr.lit 3) SExpr.seqNil))
      = "(1 :: (3 :: []))" := rfl

#print axioms vessel_resolves
#print axioms emit_vessel

end Lambek
