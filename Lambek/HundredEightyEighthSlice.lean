import Lambek.HundredEightySeventhSlice

-- Lambek, hundred-eighty-eighth slice (2026-12-22)
-- The `bkNil` slice-get body reads.
namespace Lambek

/-- Slice-get body reads. -/
theorem slice_get_body_reads :
    transpileFileEntrance
        "bkNil : (push [0] 0) ' 1~\n"
      = "import Lambek\nopen Lambek\nnamespace Signet\naxiom push_open : List Int → Int → List Int\ndef bkNil : List Int := (push_open [0] 0).drop 1\nend Signet\n"
    := by native_decide

end Lambek
