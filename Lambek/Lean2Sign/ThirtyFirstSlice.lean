import Lambek.Lean2Sign.ThirtiethSlice

-- Lean2Sign, thirty-first slice (2026-12-22)
-- Recursion and branches, the rest: the
-- contour, pinned, with a silent wrong
-- answer recorded. Measured: the `pow`
-- branch (`n < 1 ? 1` / `2 * pow (n - 1)`)
-- does not read on the emit path and opens
-- as ledger axioms, yet the call sequent
-- still carries a value: `pow 4 = 10`, the
-- sum value, not 16. A definition that
-- cannot be read must not lend its call a
-- value from another shape; this is a
-- silent wrong answer to be made named on
-- the emit side. The reader refuses the
-- axiom lines, so nothing wrong returns.
-- Sum and fib branches return (twelfth
-- slice); general recursion has no emitted
-- shape yet. (Since Lambek's hundred-and-
-- thirty-third slice the pow branch reads
-- and returns; the pin below records that.)
namespace Lambek
namespace Lean2Sign

/-- The reader, unchanged, at the contour. -/
def lean2signRecursion : String → Except String String :=
  lean2signProject

theorem pow_branch_now_returns :
    (lean2signRecursion (transpileFileEntrance
        "pow : n ?\n n < 1 ? 1\n 2 * pow (n - 1)\npow 4\n")).isOk
      = true
    := by native_decide

/-- The sum branch still returns. -/
theorem sum_branch_still_returns :
    (lean2signRecursion (transpileFileEntrance
        "sum : n ?\n n < 1 ? 0\n n + sum (n - 1)\n")).isOk = true
    := by native_decide

end Lean2Sign
end Lambek
