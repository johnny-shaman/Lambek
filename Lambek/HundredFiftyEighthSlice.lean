import Lambek.HundredFiftySeventhSlice

-- Lambek, hundred-fifty-eighth slice (2026-12-22)
-- The module line reads: `tools@~` opens the
-- module in the ledger, named.
namespace Lambek

/-- Module line. -/
theorem module_line_reads :
    transpileFileEntrance "tools@~\n"
      = "import Lambek\nopen Lambek\nnamespace Signet\naxiom tools_open : Int → Int\nend Signet\n"
    := by native_decide

end Lambek
