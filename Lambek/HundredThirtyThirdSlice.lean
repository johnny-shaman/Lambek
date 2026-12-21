import Lambek.HundredThirtySecondSlice

-- Lambek, hundred-thirty-third slice (2026-12-22)
-- The multiplication branch reads: `pow` was
-- first a silent wrong answer (slice 131), then
-- named absence; now its shape is read itself --
-- threshold, base, and multiplier -- and the
-- call carries its own value, 16. The reading
-- is by shape, names included, as slice 131
-- settled: an unread eight-token body still
-- lends its call no value.
namespace Lambek

/-- `pow 4` is 16, read from its own shape. -/
theorem pow_branch_reads :
    transpileFileEntrance
        "pow : n ?\n    n < 1 ? 1\n    2 * pow (n - 1)\npow 4\n"
      = "import Lambek\nopen Lambek\nnamespace Signet\ndef pow : Nat → Nat := fun n => evalPowRead 1 1 2 (n + 1) n\ntheorem sequence0 : (pow 4) = 16 := rfl\nend Signet\n"
    := by native_decide

/-- The threshold and multiplier are read, not
    fixed: `tri` below is 3 * 3 * 3 * 1. -/
theorem pow_shape_is_read :
    transpileFileEntrance
        "tri : n ?\n    n < 1 ? 1\n    3 * tri (n - 1)\ntri 3\n"
      = "import Lambek\nopen Lambek\nnamespace Signet\ndef tri : Nat → Nat := fun n => evalPowRead 1 1 3 (n + 1) n\ntheorem sequence0 : (tri 3) = 27 := rfl\nend Signet\n"
    := by native_decide

end Lambek
