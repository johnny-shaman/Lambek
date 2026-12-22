import Lambek.HundredSixtyThirdSlice

-- Lambek, hundred-sixty-fourth slice (2026-12-22)
-- Multi-seat definitions read: two spread
-- seats before the question, the shape the
-- real `lexer.sn` writes 21 times.
namespace Lambek

/-- Multi-seat definition reads. -/
theorem multi_seat_reads :
    transpileFileEntrance
        "convBlock : [~b] [~tl] ?\n\tb\nconvBlock [1 2] [3]\n"
      = "import Lambek\nopen Lambek\nnamespace Signet\ndef convBlock : List Int → List Int → List Int := fun b tl => b\ntheorem sequence0 : (convBlock [1, 2] [3]) = [1, 2] := rfl\nend Signet\n"
    := by native_decide

end Lambek
