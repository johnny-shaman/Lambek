import Lambek.HundredEightiethSlice

-- Lambek, hundred-eighty-first slice (2026-12-22)
-- The `convBlock` guard shape reads.
namespace Lambek

/-- Block guard reads. -/
theorem block_guard_reads :
    transpileFileEntrance
        "convBlock : [~b] [~tl] ?\n\tb ' 32 : convJoin (take32 b) tl\n\tcbFwd b tl\n"
      = "import Lambek\nopen Lambek\nnamespace Signet\naxiom convJoin_open : List Int → List Int → List Int\naxiom take32_open : List Int → List Int\naxiom cbFwd_open : List Int → List Int → List Int\ndef convBlock : List Int → List Int → List Int := fun b tl => if 32 < b.length then convJoin_open (take32_open b) tl else cbFwd_open b tl\nend Signet\n"
    := by native_decide

end Lambek
