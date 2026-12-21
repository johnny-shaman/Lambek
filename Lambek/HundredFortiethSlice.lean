import Lambek.HundredThirtyNinthSlice

-- Lambek, hundred-fortieth slice (2026-12-22)
-- The exponent-stepping reading is not discarded:
-- gathering `a^0, a^1, a^2, …` makes the seat
-- index the discrete logarithm. Reading the
-- position of a value in that gathering is
-- exactly log_a, present when the value is a
-- power and absence when it is not. The two
-- readings of `~^` are inverse arrows: apply
-- repeatedly, or enumerate exponents and read
-- the seat back.
namespace Lambek

/-- Discrete logarithm by seat reading: the
    exponent whose power is the value, if any. -/
def dlog (a v : Int) : Nat → Nat → Option Nat
  | _, 0 => none
  | e, fuel + 1 =>
      if a ^ e = v then some e
      else if a ^ e > v then none
      else dlog a v (e + 1) fuel

/-- 65536 is 2 to the 16th: the seat reads back. -/
theorem dlog_example :
    dlog 2 65536 0 100 = some 16 := rfl

/-- A non-power is absence, not a guessed seat. -/
theorem dlog_non_power :
    dlog 2 100 0 100 = none := rfl

/-- The gathering and the reading agree: the
    value at seat e has logarithm e. -/
theorem dlog_power_seat :
    dlog 2 (2 ^ 10) 0 100 = some 10 := rfl

end Lambek
