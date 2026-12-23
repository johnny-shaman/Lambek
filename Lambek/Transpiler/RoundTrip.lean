import Lambek.Transpiler.Emit

-- Both round trips through the tree:
-- Sign -> tree -> Lean -> tree -> Sign
-- Lean -> tree -> Sign -> tree -> Lean
-- Sign -> tree -> Sign is not needed.
namespace Lambek.Transpiler

/-- Lean text back to a tree (emit dialect). -/
def parseLean (text : String) : Option STree :=
  parseGen 1000 ((lex text).filter
    (fun t => t != Tok.lparen && t != Tok.rparen))

/-- Sign round trip through Lean. -/
def signRoundTrip (text : String) : Option String :=
  match toLean text with
  | some lean =>
      match parseLean lean with
      | some t => some (treeSign t)
      | none => none
  | none => none

/-- Lean round trip through Sign. -/
def leanRoundTrip (text : String) : Option String :=
  match parseLean text with
  | some t =>
      match parse (treeSign t) with
      | some t2 => some (emitTree t2)
      | none => none
  | none => none

/-- Sign round trip closes on a guard shape. -/
theorem sign_round_trip_guard :
    signRoundTrip "b = 0" = some "b = 0" := by native_decide

end Lambek.Transpiler
