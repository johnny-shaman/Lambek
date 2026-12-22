import Lambek.HundredFiftySecondSlice

-- Lambek, hundred-fifty-third slice (2026-12-22)
-- The operator table reads: `operators : [+ : 14]`
-- carries the tier as data.
namespace Lambek

/-- Operator table definition. -/
theorem operator_table_reads :
    transpileFileEntrance "operators : [+ : 14]\n"
      = "import Lambek\nopen Lambek\nnamespace Signet\ndef operators : Int := 14\nend Signet\n"
    := by native_decide

end Lambek
