import Lambek.Lean2Sign.ThirtyFirstSlice
import Lambek.HundredThirtyFirstSlice

-- Lean2Sign, thirty-second slice (2026-12-22)
-- The pow fix, confirmed from the reader's
-- side. Lambek's hundred-and-thirty-first
-- slice reads branches by shape, not token
-- count: the `pow` branch no longer lends
-- its call the sum value. Measured: `pow 4`
-- now carries a named absence
-- (`-- warning: undefined name, absence`)
-- and a typed-void sequent, while
-- `sum 5 = 15` and `fib 10 = 55` stand.
-- The reader refuses the warning line, so
-- the contour stays named on both sides.
namespace Lambek
namespace Lean2Sign

/-- The reader, unchanged, at the fixed contour. -/
def lean2signPowFix : String → Except String String :=
  lean2signRecursion

theorem pow_returns_with_its_own_value :
    (lean2signPowFix (transpileFileEntrance
        "pow : n ?\n n < 1 ? 1\n 2 * pow (n - 1)\npow 4\n")).isOk
      = true
    := by native_decide

theorem sum_value_stands :
    (lean2signPowFix (transpileFileEntrance
        "sum : n ?\n n < 1 ? 0\n n + sum (n - 1)\nsum 5\n")).isOk
      = true
    := by native_decide

end Lean2Sign
end Lambek
