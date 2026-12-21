import Lambek.HundredFortiethSlice

-- Lambek, hundred-forty-first slice (2026-12-22)
-- The exponent descriptor form, as written:
-- `[2 ~^ [0 ~+ 1] ~ 100000000]` gathers the
-- powers of two by exponent seats 0, 1, 2, …
-- to the end mouth. The seat index is the
-- discrete logarithm (slice 140): reading the
-- position of 65536 in this gathering answers 16.
namespace Lambek

/-- Powers gathered by exponent descriptor. -/
theorem power_exp_range_reads :
    transpileFileEntrance "[2 ~^ [0 ~+ 1] ~ 100000000]\n"
      = "import Lambek\nopen Lambek\nnamespace Signet\ntheorem sequence0 : (powerExpVals 2 0 1 100000000 1000) = [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144, 524288, 1048576, 2097152, 4194304, 8388608, 16777216, 33554432, 67108864] := rfl\nend Signet\n"
    := by native_decide

end Lambek
