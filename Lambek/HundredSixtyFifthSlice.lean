import Lambek.HundredSixtyFourthSlice

-- Lambek, hundred-sixty-fifth slice (2026-12-22)
-- A hash-prefixed definition reads: the
-- body call opens by name in the ledger.
-- The hash itself is dropped in emission;
-- that loss is recorded, not hidden.
namespace Lambek

/-- Hash definition reads. -/
theorem hash_definition_reads :
    transpileFileEntrance
        "#convAll : [~s] ?\n\tconvGo s\n"
      = "import Lambek\nopen Lambek\nnamespace Signet\naxiom convGo_open : List Int → List Int\ndef convAll : List Int → List Int := fun s => convGo_open s\nend Signet\n"
    := by native_decide

end Lambek
