import Lambek.Lean2Sign.NineteenthSlice

-- Lean2Sign, twentieth slice (2026-12-22)
-- Operator table and overload: the contour.
-- Measured: `operators : [+ : 14]` and the
-- overload `+ : x y ? x - y` do not read on
-- the emit path; both open as ledger axioms,
-- and a following `3 + 4` stays ordinary
-- addition. The table is a structure in the
-- semantics and a definition before the load
-- wins, but that shape is not emitted yet.
-- Pinned as with the earlier contours.
namespace Lambek
namespace Lean2Sign

/-- The reader, unchanged, at the contour. -/
def lean2signOperators : String → Except String String :=
  lean2signIO

/-- The operator table opens as a ledger
    axiom. -/
theorem operator_table_unread :
    (lean2signOperators (transpileFileEntrance
        "operators : [+ : 14]\n")).isOk = false
    := by native_decide

/-- The overload is likewise unread, and
    ordinary addition is untouched. -/
theorem overload_unread :
    (lean2signOperators (transpileFileEntrance
        "+ : x y ? x - y\n3 + 4\n")).isOk = false
    := by native_decide

/-- Earlier slices still read through. -/
theorem operators_entrance_keeps_earlier :
    lean2signOperators (transpileFileEntrance
        "3 + 4\nhalf : 3/4\n")
      = .ok "3 + 4\nhalf : 3/4\n"
    := by native_decide

end Lean2Sign
end Lambek
