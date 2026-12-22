import Lambek.HundredSixtySeventhSlice

-- Lambek, hundred-sixty-eighth slice (2026-12-22)
-- A guarded branch with a slice argument
-- reads: the `cbFwd` shape in `lexer.sn`.
namespace Lambek

/-- Slice-argument guard branch reads. -/
theorem slice_guard_branch_reads :
    transpileFileEntrance
        "cbFwd : [~b] [~tl] ?\n\tb ' 8 : cbFwd b ' 8~ tl\n\ttl\n"
      = "import Lambek\nopen Lambek\nnamespace Signet\naxiom cbFwd_open : List Int → List Int → List Int\ndef cbFwd : List Int → List Int → List Int := fun b tl => if 8 < b.length then cbFwd_open (b.drop 8) tl else tl\nend Signet\n"
    := by native_decide

end Lambek
