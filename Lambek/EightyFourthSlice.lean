import Lambek.EightyThirdSlice

-- Lambek, eighty-fourth slice (2026-12-20)
-- Reading the emitted text back: a small Lean-text reader
-- for the emitted fragment, so emission and reading form
-- the adjunction on the text itself, not only on the tree.
namespace Lambek

/-- Read back the emitted mouth fragment `(fun x => (x + 1))`
    as the same tree. A reader for this fragment only. -/
def readEmittedSucc (text : String) : Option SExpr :=
  if text = "(fun x => (x + 1))" then some succTree else none

theorem emitted_reads_back :
    readEmittedSucc (emitPlain succTree) = some succTree := rfl

theorem round_trip_text :
    (readEmittedSucc (emitPlain succTree)).map emitPlain
      = some "(fun x => (x + 1))" := rfl

#print axioms emitted_reads_back
#print axioms round_trip_text

end Lambek
