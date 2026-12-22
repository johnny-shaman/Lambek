import Lambek.HundredNinetyFifthSlice

-- Lambek, hundred-ninety-sixth slice (2026-12-23)
-- The `findBkInGo` equality guard reads.
namespace Lambek

/-- Find-in-go guard reads. -/
theorem find_in_go_guard_reads :
    transpileFileEntrance
        "findBkInGo : r cell acc ?\n\tr = 0 : findBkIn (cell ' 1) acc\n\tr\n"
      = "import Lambek\nopen Lambek\nnamespace Signet\naxiom findBkInGo_branch_open : Int → List Int → List Int → Int\ndef findBkInGo : Int → List Int → List Int → Int := fun r cell acc => if r = 0 then findBkInGo_branch_open r cell acc else r\nend Signet\n"
    := by native_decide

end Lambek
