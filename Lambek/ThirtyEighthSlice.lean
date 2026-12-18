import Lambek.ThirtySeventhSlice

-- Lambek, thirty-eighth slice (2026-12-18)
-- Comparison and get in text: `1 < 2 < 3` takes the middle,
-- equality chains share the middle, `xs ' 0` takes a seat.
-- Two domains, as before: order folds, equality chains.
namespace Lambek

/-- Parse `a < b` from tokens. -/
def parseLt : List Tok → Option (Int × Int)
  | [Tok.num a, Tok.lt, Tok.num b] => some (a, b)
  | _ => none

theorem parse_lt_text :
    parseLt (tokenize 100 "1 < 2".toList) = some (1, 2)
    := by native_decide

/-- Parse `xs ' n` get from tokens. -/
def parseGet : List Tok → Option (String × Nat)
  | [Tok.name name, Tok.apos, Tok.num n] => some (name, n.toNat)
  | _ => none

theorem parse_get_text :
    parseGet (tokenize 100 "xs ' 0".toList) = some ("xs", 0)
    := by native_decide

/-- The order domain: a three-term chain takes the middle. -/
theorem cmp_chain_middle :
    ltSign 1 2 = Value.val 2 := rfl

theorem cmp_chain_fails :
    ltSign 3 2 = Value.void := rfl

/-- Get: a seat by position; outside is absence. -/
theorem get_seat :
    nthSeat [Value.val (10 : Int), Value.val 20] 1 = Value.val 20 := rfl

theorem get_outside :
    nthSeat [Value.val (10 : Int)] 5 = Value.void := rfl

#print axioms cmp_chain_middle
#print axioms cmp_chain_fails
#print axioms get_seat
#print axioms get_outside

end Lambek
