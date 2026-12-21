import Lambek.Lean2Sign.EighteenthSlice

-- Lean2Sign, nineteenth slice (2026-12-22)
-- IO: the contour, pinned.
-- Measured: `0x1000 # 65`, `@0x1000` and
-- `say : x ? 0x1000 # x` do not read on the
-- emit path; all open as ledger axioms. IO is
-- the one place that does not close, and it
-- carries no type; its emitted shape is not
-- here yet, so the contour is pinned as with
-- delay, reference seats and import.
namespace Lambek
namespace Lean2Sign

/-- The reader, unchanged, at the contour. -/
def lean2signIO : String → Except String String :=
  lean2signImport

/-- A write opens as a ledger axiom. -/
theorem io_write_unread :
    (lean2signIO (transpileFileEntrance
        "0x1000 # 65\n")).isOk = false
    := by native_decide

/-- A read is likewise unread. -/
theorem io_read_unread :
    (lean2signIO (transpileFileEntrance
        "@0x1000\n")).isOk = false
    := by native_decide

/-- Earlier slices still read through. -/
theorem io_entrance_keeps_earlier :
    lean2signIO (transpileFileEntrance
        "f : x ? x + 1\nf 3\nhalf : 3/4\n")
      = .ok "f : x ? x + 1\nf 3\nhalf : 3/4\n"
    := by native_decide

end Lean2Sign
end Lambek
