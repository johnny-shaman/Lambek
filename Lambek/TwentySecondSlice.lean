import Lambek.TwentyFirstSlice

-- Lambek, twenty-second slice (2026-12-18)
-- Recursion: a definition that calls itself. The copy discipline —
-- one deep copy taken before the recursion, overwritten inside, the
-- entry snapshot being what the outside sees — is what makes the
-- self-call safe to read as the same text again. A recursion that
-- never arrives is `Part` absence, strict in the outer layer.
namespace Lambek

/-- Countdown sum: `sumTo n = n + (n-1) + ... + 0`, by recursion on
    the mouth. The base case is the void chain's fall-through. -/
def sumTo : Nat → Int
  | 0 => 0
  | n + 1 => (n + 1 : Int) + sumTo n

theorem sumTo_zero : sumTo 0 = 0 := rfl

theorem sumTo_five : sumTo 5 = 15 := rfl

/-- The recursion equation itself, as a proposition proved by
    reading: `sumTo (n+1) = (n+1) + sumTo n`. -/
theorem sumTo_step (n : Nat) :
    sumTo (n + 1) = (n + 1 : Int) + sumTo n := rfl

/-- Factorial, the same shape. -/
def fact : Nat → Int
  | 0 => 1
  | n + 1 => (n + 1 : Int) * fact n

theorem fact_five : fact 5 = 120 := rfl

/-- Direction 1: recursion as Lean text. The self-call is the name,
    and the name is its contents — the trivial rewrite again, which
    is why the emitted recursion needs no fixpoint operator. -/
def emitRec (name body : String) : String :=
  s!"def {name} := {body}"

set_option maxRecDepth 8192 in
theorem emitRec_example :
    emitRec "sumTo" "(fun n => n + sumTo (n - 1))"
      = "def sumTo := (fun n => n + sumTo (n - 1))" := rfl

#print axioms sumTo_five
#print axioms sumTo_step
#print axioms fact_five

end Lambek
