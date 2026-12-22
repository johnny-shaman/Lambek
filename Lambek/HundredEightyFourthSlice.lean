import Lambek.HundredEightyThirdSlice

-- Lambek, hundred-eighty-fourth slice (2026-12-22)
-- The `convBlockF` guard shape reads:
-- a digit-and-suffix callee name.
namespace Lambek

/-- Suffixed callee guard reads. -/
theorem suffixed_callee_guard_reads :
    transpileFileEntrance
        "convBlockF : [~b] [~tl] ?\n\tb ' 32 : convJoinF (take32F b) tl\n\tcbFwdF b tl\n"
      = "import Lambek\nopen Lambek\nnamespace Signet\naxiom convJoinF_open : List Int → List Int → List Int\naxiom take32F_open : List Int → List Int\naxiom cbFwdF_open : List Int → List Int → List Int\ndef convBlockF : List Int → List Int → List Int := fun b tl => if 32 < b.length then convJoinF_open (take32F_open b) tl else cbFwdF_open b tl\nend Signet\n"
    := by native_decide

end Lambek
