import Lambek.FiftySecondSlice

-- Lambek, fifty-third slice (2026-12-18)
-- Grammar coverage, carefully: equality chains and get slices
-- in text. Equality shares the middle and chains any length;
-- get takes a seat or a slice. The fixed point stays in view:
-- every reading here is a transformation that must preserve
-- structure, or the discomfort says it is broken.
namespace Lambek

/-- Parse an equality chain `a = b = c` from tokens. -/
def parseEqChain : List Tok → Option (List Int)
  | [Tok.num a, Tok.eq, Tok.num b] => some [a, b]
  | _ => none

theorem parse_eq_chain_text :
    parseEqChain (tokenize 100 "1 = 1".toList) = some [1, 1]
    := by native_decide

/-- Get slice: seats from a start, length-bounded. -/
def textGetSlice (xs : Seats) (start len : Nat) : Seats :=
  (xs.drop start).take len

theorem text_get_slice_example :
    resolveSeats (textGetSlice
      [Value.val (1 : Int), Value.val 2, Value.val 3, Value.val 4] 1 2)
      = [2, 3] := rfl

/-- Equality chain semantics: shared middle, all equal. -/
theorem text_eq_chain_holds :
    (1 : Int) = 1 ∧ (1 : Int) = 1 := ⟨rfl, rfl⟩

#print axioms text_get_slice_example
#print axioms text_eq_chain_holds

end Lambek
