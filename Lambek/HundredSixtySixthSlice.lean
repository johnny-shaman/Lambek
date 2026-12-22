import Lambek.HundredSixtyFifthSlice

-- Lambek, hundred-sixty-sixth slice (2026-12-22)
-- A guarded branch whose bodies are calls
-- reads: branch calls open by name in the
-- ledger, the guard selects by present.
-- This is the `convGo` shape in `lexer.sn`.
namespace Lambek

/-- Guarded call branch reads. -/
theorem guarded_call_branch_reads :
    transpileFileEntrance
        "convGo : [~s] ?\n\ts ' 512 : convSpan s 0 (len s)\n\tconvBlock s 0\n"
      = "import Lambek\nopen Lambek\nnamespace Signet\naxiom convSpan_open : List Int → Int → Int → List Int\naxiom convBlock_open : List Int → Int → List Int\ndef convGo : List Int → List Int := fun s => if 512 < s.length then convSpan_open s 0 s.length else convBlock_open s 0\nend Signet\n"
    := by native_decide

end Lambek
