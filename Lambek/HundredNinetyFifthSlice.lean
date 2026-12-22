import Lambek.HundredNinetyFourthSlice

-- Lambek, hundred-ninety-fifth slice (2026-12-23)
-- The `findBkIn` present guard reads.
namespace Lambek

/-- Find-in guard reads. -/
theorem find_in_guard_reads :
    transpileFileEntrance
        "findBkIn : cell acc ?\n\tcell ' 1 : findBkInGo (bkEq (cell ' 0) acc) cell acc\n\t-1\n"
      = "import Lambek\nopen Lambek\nnamespace Signet\naxiom findBkIn_branch_open : List Int → List Int → Int\ndef findBkIn : List Int → List Int → Int := fun cell acc => if 1 < cell.length then findBkIn_branch_open cell acc else -1\nend Signet\n"
    := by native_decide

end Lambek
