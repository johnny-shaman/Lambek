import Lambek.HundredSixtySixthSlice

-- Lambek, hundred-sixty-seventh slice (2026-12-22)
-- A nested seat definition reads: the
-- `convJoin` seat shape in `lexer.sn`.
-- Inner destructuring beyond the named
-- seats is dropped in emission, recorded.
namespace Lambek

/-- Nested seat definition reads. -/
theorem nested_seat_reads :
    transpileFileEntrance
        "convJoin : [[~cells] [~rest] ~x] [~tl] ?\n\tcells\n"
      = "import Lambek\nopen Lambek\nnamespace Signet\ndef convJoin : List Int → List Int → List Int := fun cells tl => cells\nend Signet\n"
    := by native_decide

end Lambek
