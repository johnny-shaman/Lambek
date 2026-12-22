import Lambek.HundredFiftyFirstSlice

-- Lambek, hundred-fifty-second slice (2026-12-22)
-- IO reads: `0x1000 # 65` writes once and
-- `@0x1000` reads once. The outside is named
-- in the ledger, never silent.
namespace Lambek

/-- IO write and read. -/
theorem io_reads :
    transpileFileEntrance "0x1000 # 65\n@0x1000\n"
      = "import Lambek\nopen Lambek\nnamespace Signet\naxiom write_open : Address → Int → Address\ntheorem sequence0 : (write_open ⟨4096⟩ 65) = (write_open ⟨4096⟩ 65) := rfl\naxiom read_open : Address → Int\ntheorem sequence1 : (read_open ⟨4096⟩) = (read_open ⟨4096⟩) := rfl\nend Signet\n"
    := by native_decide

end Lambek
