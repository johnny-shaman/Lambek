import Lambek.HundredEightySixthSlice

-- Lambek, hundred-eighty-seventh slice (2026-12-22)
-- The `bkEmptyGo` recursive guard reads.
namespace Lambek

/-- Recursive guard reads. -/
theorem recursive_guard_reads :
    transpileFileEntrance
        "bkEmptyGo : n [~acc] ?\n\tn > 0 : bkEmptyGo (n - 1) [bkNil, acc]\n\tacc\n"
      = "import Lambek\nopen Lambek\nnamespace Signet\naxiom bkNil_open : List Int\ndef bkEmptyGo : Nat → List Int → List Int | 0, acc => acc | n + 1, acc => bkEmptyGo n (bkNil_open ++ acc)\nend Signet\n"
    := by native_decide

end Lambek
