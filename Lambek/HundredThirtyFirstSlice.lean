import Lambek.HundredThirtiethSlice

-- Lambek, hundred-thirty-first slice (2026-12-22)
-- The reverse board measured a silent wrong
-- answer: the `pow` branch does not read and
-- opens as ledger axioms, yet `pow 4` carried
-- `= 10`, the sum value. The root was in slice
-- 120: a branch body of eight tokens was called
-- a sum by its token count alone, and `2 * pow
-- (n - 1)` has eight tokens. A shape is read by
-- its shape, not by its length. `branchKinds`
-- now matches the sum and fib shapes themselves,
-- names included, and the sum reading in slice
-- 125 checks its names the same way. An unread
-- definition lends its call no value: the call
-- is named absence, and the ledger stays open
-- where the reading stopped. (Slice 133 later
-- reads the `pow` shape itself; the pin below
-- keeps an unread eight-token body.)
namespace Lambek

/-- `pow` lends its call no borrowed value. -/
theorem pow_call_borrows_no_value :
    transpileFileEntrance
        "pow : n ?\n n < 1 ? 1\n pow (n - 1) * 2\npow 4\n"
      = "import Lambek\nopen Lambek\nnamespace Signet\naxiom unread0_open : Sign Int\naxiom unread1_open : Sign Int\naxiom unread2_open : Sign Int\n-- warning: undefined name, absence\ntheorem sequence0 : (voidSign : Sign Int) = (voidSign : Sign Int) := rfl\nend Signet\n"
    := by native_decide

/-- The sum branch still reads, value and all. -/
theorem sum_branch_still_reads :
    transpileFileEntrance
        "sum : n ?\n    n < 1 ? 0\n    n + sum (n - 1)\nsum 5\n"
      = "import Lambek\nopen Lambek\nnamespace Signet\ndef sum : Nat → Nat := fun n => evalSumRead 1 0 (n + 1) n\ntheorem sequence0 : (sum 5) = 15 := rfl\nend Signet\n"
    := by native_decide

/-- The fib branch still reads, value and all. -/
theorem fib_branch_still_reads :
    transpileFileEntrance
        "fib : n ?\n    n < 2 ? n\n    (fib (n - 1)) + (fib (n - 2))\nfib 10\n"
      = "import Lambek\nopen Lambek\nnamespace Signet\ndef fib : Nat → Nat\n  | 0 => 0\n  | 1 => 1\n  | n + 2 => fib (n + 1) + fib n\ntheorem sequence0 : (fib 10) = 55 := rfl\nend Signet\n"
    := by native_decide

end Lambek
