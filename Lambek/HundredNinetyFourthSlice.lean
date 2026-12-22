import Lambek.HundredNinetyThirdSlice

-- Lambek, hundred-ninety-fourth slice (2026-12-23)
-- The `findBkGo` equality guard reads.
namespace Lambek

/-- Find-go guard reads. -/
theorem find_go_guard_reads :
    transpileFileEntrance
        "findBkGo : bk k acc ?\n\tk = 0 : findBkIn (bk ' 0) acc\n\tfindBkGo (bk ' 1) (k - 1) acc\n"
      = "import Lambek\nopen Lambek\nnamespace Signet\naxiom findBkGo_branch_open : List Int → Int → List Int → Int\naxiom findBkGo_fallback_open : List Int → Int → List Int → Int\ndef findBkGo : List Int → Int → List Int → Int := fun bk k acc => if k = 0 then findBkGo_branch_open bk k acc else findBkGo_fallback_open bk k acc\nend Signet\n"
    := by native_decide

end Lambek
