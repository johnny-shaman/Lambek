import Lambek.HundredFiftiethSlice

-- Lambek, hundred-fifty-first slice (2026-12-22)
-- Selective import reads: `say : say @ io@`
-- opens the imported name in the ledger and
-- binds it. The opening is named, never silent.
namespace Lambek

/-- Selective import definition. -/
theorem selective_import_reads :
    transpileFileEntrance "say : say @ io@\n"
      = "import Lambek\nopen Lambek\nnamespace Signet\naxiom say_open : Int → Int\ndef say : Int → Int := say_open\nend Signet\n"
    := by native_decide

end Lambek
