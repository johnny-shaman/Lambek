import Lambek.Lean2Sign.TwentiethSlice

-- Lean2Sign, twenty-first slice (2026-12-22)
-- Indented blocks: the contour, pinned.
-- Measured:
--   * The indented branches of sum and fib
--     already round-trip (twelfth slice).
--   * An indented body, `f : x ?` with
--     `    x + 1` below, emits the definition
--     but the following `f 3` collapses to the
--     void sequent: the call is lost, where
--     the one-line writing gives `f 3 = 4`.
--   * An indented structure, `point :` with
--     fields below, is unread; the fields emit
--     as plain definitions.
--   * A general indented branch under a seat
--     is likewise unread.
-- Pinned so the contour is visible when the
-- emit side learns these shapes.
namespace Lambek
namespace Lean2Sign

/-- The reader, unchanged, at the contour. -/
def lean2signIndent : String → Except String String :=
  lean2signOperators

/-- The indented body loses its call: the
    emitted warning line is refused rather
    than read past. -/
theorem indented_body_call_lost :
    (lean2signIndent (transpileFileEntrance
        "f : x ?\n    x + 1\nf 3\n")).isOk = false
    := by native_decide

/-- The indented structure is unread. -/
theorem indented_struct_unread :
    (lean2signIndent (transpileFileEntrance
        "point :\n    x : 3\n    y : 4\n")).isOk = false
    := by native_decide

/-- The indented branches still return. -/
theorem indented_branch_still_returns :
    lean2signIndent (transpileFileEntrance
        "sum : n ?\n    n < 1 ? 0\n    n + sum (n - 1)\nsum 5\n")
      = .ok "sum : n ?\n    n < 1 ? 0\n    n + sum (n - 1)\nsum 5\n"
    := by native_decide

end Lean2Sign
end Lambek
