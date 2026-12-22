import Lambek.HundredSeventyEighthSlice

-- Lambek, hundred-seventy-ninth slice (2026-12-22)
-- The `convSpan` guard shape reads:
-- spread seat, index, count, a `>` guard
-- with call branches.
namespace Lambek

/-- Span guard reads. -/
theorem span_guard_reads :
    transpileFileEntrance
        "convSpan : [~s] i n ?\n\tn > 512 : convChunk s i (i + 511) (i + 512) (n - 512)\n\tconvLast s i (i + n - 1)\n"
      = "import Lambek\nopen Lambek\nnamespace Signet\naxiom convChunk_open : List Int → Int → Int → Int → Int → List Int\naxiom convLast_open : List Int → Int → Int → List Int\ndef convSpan : List Int → Int → Int → List Int := fun s i n => if n > 512 then convChunk_open s i (i + 511) (i + 512) (n - 512) else convLast_open s i (i + n - 1)\nend Signet\n"
    := by native_decide

end Lambek
