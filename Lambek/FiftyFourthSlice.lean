import Lambek.FiftyThirdSlice

-- Lambek, fifty-fourth slice (2026-12-18)
-- Grammar coverage: composition and the operator table as data.
-- Composition reads left to right; the table is a struct whose
-- entries carry symbol and tier, replaceable before the load
-- declaration. Indentation blocks gather by depth: deeper lines
-- belong to the line above.
namespace Lambek

/-- Composition, left to right: `succ` then `[+ 2]` is `[+ 3]`. -/
theorem composition_left_to_right :
    evalArrow (Arrow.comp succ (Arrow.addN 2)) (lit 0) = lit 3 := rfl

/-- The operator table, as data. -/
def operatorTable : List OpEntry :=
  [⟨"apply", 10⟩, ⟨"adjacency", 11⟩, ⟨"range", 12⟩,
   ⟨"compare", 13⟩, ⟨"+", 14⟩, ⟨"*", 15⟩, ⟨"^", 16⟩, ⟨"'", 18⟩]

theorem operator_table_tiers :
    lookupTier operatorTable "+" = some 14
      ∧ lookupTier operatorTable "'" = some 18 := ⟨rfl, rfl⟩

/-- Indentation: depth of a line is its leading
    spaces, a tab counting as four. -/
def indentDepth (line : String) : Nat :=
  (line.toList.takeWhile (fun c => c == ' ' || c == '\t')).foldl
    (fun acc c => acc + if c == '\t' then 4 else 1) 0

theorem indent_depth :
    indentDepth "    x" = 4 := by native_decide

#print axioms composition_left_to_right
#print axioms operator_table_tiers

end Lambek
