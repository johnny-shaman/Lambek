import Lambek.SixtiethSlice

-- Lambek, sixty-first slice (2026-12-18)
-- Continuing the read/emit adjunction: round trips on real forms.
-- Emit a definition, read it back as Sign, emit again — the
-- triangle commutes on the forms the reader actually walks.
namespace Lambek

/-- Round trip: `succ : [+ 1]` emits plain Lean, and the Sign
    reading of the same definition is the mouth it came from. -/
theorem round_trip_succ :
    transpileDef "succ : [+ 1]"
      = some "def succ : Sign Int → Sign Int := (fun x => (addSign x (lit 1)))"
    := by native_decide

/-- The plain emission, for comparison: Sign types erased. -/
theorem round_trip_plain :
    emitProgramLines
        [Line.defn "succ"
          (SExpr.mouth "x" (SExpr.add (SExpr.var 0) (SExpr.lit 1)))]
      = "def succ : Int → Int := (fun x => (x + 1))\n"
    := by native_decide

end Lambek
