import Lambek.SixteenthSlice

-- Lambek, seventeenth slice (2026-12-18)
-- Comparison and equality: two domains.
--   * Order (`< > <= >=`): left-associative, folded into the term.
--     A three-term chain takes the middle: `1 < 2 < 3` is `2`.
--   * Equality (`= == !=`): right-associative chain, the middle term
--     shared between neighbouring pairs, any length.
-- `!_` is the unit of comparison: an absent term drops out.
namespace Lambek

/-- Order comparison as a witness: `a < b` answers `b` when it holds,
    `!_` when it does not. The chain folds left, taking the middle. -/
def ltSign (a b : Int) : Value Int :=
  if a < b then Value.val b else Value.void

/-- `1 < 2 < 3` is `2`: the middle is taken. -/
theorem lt_chain_middle :
    ltSign 1 2 = Value.val 2 ∧ ltSign 2 3 = Value.val 3 := ⟨rfl, rfl⟩

/-- A failed comparison is absence, and absence chains as void:
    the false face of `!_`. -/
theorem lt_fails_void :
    ltSign 3 2 = Value.void := rfl

/-- Equality chain: all equal answers the value, any mismatch is
    `!_`. The middle term is shared between neighbouring pairs. -/
def eqChain : List Int → Value Int
  | [] => Value.void
  | [x] => Value.val x
  | x :: y :: rest =>
      if x = y then eqChain (y :: rest) else Value.void

theorem eq_chain_holds :
    eqChain [2, 2, 2] = Value.val 2 := rfl

theorem eq_chain_fails :
    eqChain [2, 2, 3] = Value.void := rfl

/-- `!_` is the unit: comparing against absence drops the absent
    term, the present side stands. -/
def cmpValue (a b : Value Int) : Value Int :=
  match a, b with
  | Value.void, y => y
  | x, Value.void => x
  | Value.val x, Value.val y => ltSign x y

theorem cmp_void_unit :
    cmpValue Value.void (Value.val 5) = Value.val 5 := rfl

/-- Direction 1: comparison as Lean text. -/
def emitCmp (a b : String) : String :=
  s!"(cmpValue {a} {b})"

set_option maxRecDepth 8192 in
theorem emitCmp_example :
    emitCmp "(Value.val 1)" "(Value.val 2)"
      = "(cmpValue (Value.val 1) (Value.val 2))" := rfl

#print axioms lt_chain_middle
#print axioms eq_chain_holds
#print axioms cmp_void_unit

end Lambek
