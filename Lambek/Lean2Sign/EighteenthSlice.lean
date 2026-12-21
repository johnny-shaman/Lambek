import Lambek.Lean2Sign.SeventeenthSlice

-- Lean2Sign, eighteenth slice (2026-12-22)
-- Import: the contour, pinned.
-- Measured: the selective import
-- `say : say @ io@` and the module name `Foo@`
-- do not read on the emit path; both open as
-- ledger axioms. A bare `import io` reads as
-- an ordinary application of names, which is
-- what it is in a language with no reserved
-- words. The binding is the left of the colon,
-- and that shape is not emitted yet.
-- As with delay and reference seats, this
-- slice pins the contour so the change shows
-- here when the emit side learns import.
namespace Lambek
namespace Lean2Sign

/-- The reader, unchanged, at the contour. -/
def lean2signImport : String → Except String String :=
  lean2signReference

/-- The selective import opens as a ledger
    axiom. -/
theorem selective_import_unread :
    (lean2signImport (transpileFileEntrance
        "say : say @ io@\n")).isOk = false
    := by native_decide

/-- The module name alone is likewise unread. -/
theorem module_name_unread :
    (lean2signImport (transpileFileEntrance
        "Foo@\n")).isOk = false
    := by native_decide

/-- Earlier slices still read through. -/
theorem import_entrance_keeps_earlier :
    lean2signImport (transpileFileEntrance
        "f : x ? x + 1\nf 3\nhalf : 3/4\n")
      = .ok "f : x ? x + 1\nf 3\nhalf : 3/4\n"
    := by native_decide

end Lean2Sign
end Lambek
