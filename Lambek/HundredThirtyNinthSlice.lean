import Lambek.HundredThirtyEighthSlice

-- Lambek, hundred-thirty-ninth slice (2026-12-22)
-- Comparison and `&` read as bare lines. The
-- tokenizer dropped `&` and `>` silently before;
-- they are tokens now. A comparison answers the
-- right side when it holds and absence when it
-- does not, as slice 17 modeled for `<`. `&` is
-- the selector: present selects the right side.
namespace Lambek

/-- `<=`, `==`, and `&` carry their values. -/
theorem comparison_and_reads :
    transpileFileEntrance "1 <= 2\n3 == 3\n3 & 4\n"
      = "import Lambek\nopen Lambek\nnamespace Signet\ntheorem sequence0 : (leSign 1 2) = Value.val 2 := rfl\ntheorem sequence1 : (eqSign 3 3) = Value.val 3 := rfl\ntheorem sequence2 : (andSign (Value.val 3) (Value.val 4)) = Value.val 4 := rfl\nend Signet\n"
    := by native_decide

/-- A failed comparison is absence. -/
theorem comparison_fails_void :
    transpileFileEntrance "2 <= 1\n"
      = "import Lambek\nopen Lambek\nnamespace Signet\ntheorem sequence0 : (leSign 2 1) = Value.void := rfl\nend Signet\n"
    := by native_decide

end Lambek
