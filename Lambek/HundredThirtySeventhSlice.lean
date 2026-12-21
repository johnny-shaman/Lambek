import Lambek.HundredThirtySixthSlice

-- Lambek, hundred-thirty-seventh slice (2026-12-22)
-- Slice get reads: `g ' [0 ~ 1]` and the open
-- `g ' 1~` were ledger axioms while index get
-- read (slice 115). The slice is inclusive, as
-- ranges are, and the sequent carries the sliced
-- value Lean checks. A vessel the file does not
-- define still ledgers; nothing is invented.
namespace Lambek

/-- Closed and open slices carry their values. -/
theorem slice_get_reads :
    transpileFileEntrance "g : [10 20 30]\ng ' [0 ~ 1]\ng ' 1~\n"
      = "import Lambek\nopen Lambek\nnamespace Signet\ndef g : List Int := (10 :: (20 :: (30 :: [])))\ntheorem sequence0 : ((g.drop 0).take 2) = [10, 20] := rfl\ntheorem sequence1 : (g.drop 1) = [20, 30] := rfl\nend Signet\n"
    := by native_decide

end Lambek
