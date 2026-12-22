import Lambek.HundredSeventyThirdSlice

-- Lambek, hundred-seventy-fourth slice (2026-12-22)
-- A mixed seat reads: a plain seat beside
-- a spread seat, the `n [~acc]` shape.
namespace Lambek

/-- Mixed seat reads, both ways. -/
theorem mixed_seat_reads :
    transpileFileEntrance
        "keepAcc : n [~acc] ?\n\tacc\nkeepAcc 3 [1, 2]\n"
      = "import Lambek\nopen Lambek\nnamespace Signet\ndef keepAcc : Int → List Int → List Int := fun n acc => acc\ntheorem sequence0 : (keepAcc 3 [1, 2]) = [1, 2] := rfl\nend Signet\n"
    := by native_decide

end Lambek
