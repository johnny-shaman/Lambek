import Lambek.SeventyFourthSlice

-- Lambek, seventy-fifth slice (2026-12-19)
-- Spread seats, delay/force, and selective import through
-- the program reader. `~xs` spreads; `$` delays with its
-- arguments, `@` forces; `say : say @ io@` binds the import.
namespace Lambek

theorem spread_in_program :
    resolveSeats [Value.val (1 : Int), Value.val 2, Value.val 3]
      = [1, 2, 3] := rfl

theorem delay_force_program :
    force (delay (lit 42)) = lit 42 := rfl

theorem delay_void_program :
    force (delay (voidSign (α := Int))) = voidSign := rfl

/-- Selective import binds: the name on the left is the seat. -/
theorem import_binds :
    parseDefExt (tokenize 100 "say : say @ io@".toList) ≠ none
    := by native_decide

#print axioms spread_in_program
#print axioms delay_force_program

end Lambek
