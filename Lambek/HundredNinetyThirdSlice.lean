import Lambek.HundredNinetySecondSlice

-- Lambek, hundred-ninety-third slice (2026-12-23)
-- The `findBk` present guard reads.
namespace Lambek

/-- Find guard reads. -/
theorem find_guard_reads :
    transpileFileEntrance
        "#findBk : [~bk] [~acc] ?\n\tacc ' 1 : findBkGo bk ((acc ' 0) % 64) acc\n\t-1\n"
      = "import Lambek\nopen Lambek\nnamespace Signet\naxiom findBk_branch_open : List Int → List Int → Int\ndef findBk : List Int → List Int → Int := fun bk acc => if 1 < acc.length then findBk_branch_open bk acc else -1\nend Signet\n"
    := by native_decide

end Lambek
