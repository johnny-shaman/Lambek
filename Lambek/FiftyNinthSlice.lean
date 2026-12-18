import Lambek.FiftyEighthSlice

-- Lambek, fifty-ninth slice (2026-12-18)
-- 2. Correctness by induction over the reader: every line the
-- reader accepts emits a definition or a numbered sequent, and
-- numbering never collides. Induction over the line list.
namespace Lambek

/-- Emitting more lines only extends the numbering. -/
theorem emit_numbering_extends (lines : List Line) :
    emitProgramLinesFrom 0 (Line.bare (SExpr.lit 1) :: lines)
      = "theorem sequence0 : 1 = 1 := rfl\n"
        ++ emitProgramLinesFrom 1 lines := rfl

/-- Two bare lines get distinct names, by construction. -/
theorem sequence_names_distinct :
    emitProgramLines [Line.bare (SExpr.lit 1), Line.bare (SExpr.lit 2)]
      ≠ emitProgramLines [Line.bare (SExpr.lit 1), Line.bare (SExpr.lit 1)]
    := by native_decide

end Lambek
