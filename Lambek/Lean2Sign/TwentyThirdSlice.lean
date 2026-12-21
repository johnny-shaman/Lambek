import Lambek.Lean2Sign.TwentySecondSlice

-- Lean2Sign, twenty-third slice (2026-12-22)
-- A self-host fragment: the contour, pinned.
-- Measured against lexer.sn of the self-host
-- compiler: `isDigit : n ? (n >= 48) & (n <= 57) & n`
-- and the import line `tools@~` do not read on
-- the emit path; both open as ledger axioms.
-- The shapes the self-host actually writes --
-- `&`, `>=`, spread seats `[~s]` -- are not
-- emitted yet, so the real file does not pass
-- through whole. Pinned as with the earlier
-- contours; the library files (previous slice)
-- are the part of the real corpus that closes.
namespace Lambek
namespace Lean2Sign

/-- The reader, unchanged, at the contour. -/
def lean2signSelfhost : String → Except String String :=
  lean2signReal

/-- The lexer fragment opens as a ledger
    axiom. -/
theorem selfhost_fragment_unread :
    (lean2signSelfhost (transpileFileEntrance
        "isDigit : n ? (n >= 48) & (n <= 57) & n\n")).isOk = false
    := by native_decide

/-- The import line is likewise unread. -/
theorem selfhost_import_unread :
    (lean2signSelfhost (transpileFileEntrance
        "tools@~\n")).isOk = false
    := by native_decide

/-- The library files still return. -/
theorem selfhost_entrance_keeps_library :
    lean2signSelfhost (transpileFileEntrance
        "dot : x y ? x * y\n")
      = .ok "dot : x y ? x * y\n"
    := by native_decide

end Lean2Sign
end Lambek
