import Lambek.TwoHundredTwentyFifthSlice

-- Lambek, two-hundred-twenty-sixth slice (2026-12-23)
-- General body reading: guard lines become an
-- if-chain, read from the lines themselves.
namespace Lambek

/-- General guard body reads. -/
theorem general_body_reads :
    transpileFileEntrance
        "foo : [~a] b [~c] d ?\n\td = 0 : a\n\tfoo a b c (d - 1)\n"
      = "import Lambek\nopen Lambek\nnamespace Signet\ndef foo : List Int → Int → List Int → Int → List Int := fun a b c d => if d = 0 then a else foo a b c ( d - 1 )\nend Signet\n"
    := by native_decide

end Lambek
