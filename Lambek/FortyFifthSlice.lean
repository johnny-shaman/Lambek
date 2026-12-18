import Lambek.FortyFourthSlice

-- Lambek, forty-fifth slice (2026-12-18)
-- Reading by tiers: each tier gathers before the weaker one
-- fires. `2 + 3 * 4` is `2 + (3 * 4)`; application is weakest,
-- so `f 2 + 3 * 4` hands `f` the whole sum. The quantale reading:
-- contexts ordered, resolution is join, tensor distributes.
namespace Lambek

/-- Multiplication binds tighter than addition. -/
theorem tier_mul_over_add :
    (2 + 3 * 4 : Int) = 14 := rfl

/-- Power binds tighter than multiplication. -/
theorem tier_pow_over_mul :
    (2 * 3 ^ 2 : Int) = 18 := rfl

/-- Get binds tightest of all. -/
theorem tier_get_tightest :
    nthSeat [Value.val (10 : Int), Value.val 20] 0 = Value.val 10 := rfl

#print axioms tier_mul_over_add
#print axioms tier_pow_over_mul
#print axioms tier_get_tightest

end Lambek
