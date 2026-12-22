import Lambek.HundredEightyEighthSlice

-- Lambek, hundred-eighty-ninth slice (2026-12-22)
-- The `bkOf` call body reads.
namespace Lambek

/-- Call body reads. -/
theorem call_body_reads :
    transpileFileEntrance
        "#bkOf : [~tab] ?\n\tbkOfGo tab 1 bkEmpty\n"
      = "import Lambek\nopen Lambek\nnamespace Signet\naxiom bkOfGo_open : List Int → Int → List Int → List Int\naxiom bkEmpty_open : List Int\ndef bkOf : List Int → List Int := fun tab => bkOfGo_open tab 1 bkEmpty_open\nend Signet\n"
    := by native_decide

end Lambek
