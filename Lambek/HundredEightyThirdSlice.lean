import Lambek.HundredEightySecondSlice

-- Lambek, hundred-eighty-third slice (2026-12-22)
-- A guard chain reads: each branch body
-- is a named open axiom, thresholds kept.
namespace Lambek

/-- Guard chain reads. -/
theorem guard_chain_reads :
    transpileFileEntrance
        "cbFwd : [~b] [~tl] ?\n\tb ' 8 : [b ' 0, tl]\n\tb ' 7 : [b ' 0, tl]\n\t[b ' 0, tl]\n"
      = "import Lambek\nopen Lambek\nnamespace Signet\naxiom cbFwd_branch8_open : List Int → List Int → List Int\naxiom cbFwd_branch7_open : List Int → List Int → List Int\naxiom cbFwd_fallback_open : List Int → List Int → List Int\ndef cbFwd : List Int → List Int → List Int := fun b tl => if 8 < b.length then cbFwd_branch8_open b tl else if 7 < b.length then cbFwd_branch7_open b tl else cbFwd_fallback_open b tl\nend Signet\n"
    := by native_decide

end Lambek
