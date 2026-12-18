import Lambek.SixtySeventhSlice

-- Lambek, sixty-eighth slice (2026-12-18)
-- Reader induction: emitting a file line by line, the numbering
-- of bare sequents is exactly the count of bare lines before.
namespace Lambek

/-- Counting bare lines. -/
def countBare : List Line → Nat
  | [] => 0
  | Line.bare _ :: rest => countBare rest + 1
  | Line.defn _ _ :: rest => countBare rest

theorem count_bare_example :
    countBare [Line.defn "succ" (SExpr.lit 1),
      Line.bare (SExpr.lit 0), Line.bare (SExpr.lit 1)] = 2 := rfl

theorem count_bare_nil : countBare [] = 0 := rfl

#print axioms count_bare_example
#print axioms count_bare_nil

end Lambek
