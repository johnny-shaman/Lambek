import Lambek.Transpiler.Whitespace

-- Remaining proofs, stated honestly.
-- The round trip propositions are parse (treeSign t) = some t
-- and parseLean (emitTree t) = some t. They do not close yet:
-- the parser drops parentheses and bracket shape, so the
-- failing shapes stay named in the ledger below.
namespace Lambek.Transpiler

/-- Ledger: round trip does not close on every tree yet. -/
axiom round_trip_open : STree → String

/-- Atom round trip closes. -/
theorem atom_round_trip :
    parse (treeSign (.name "b")) = some (.name "b") := by native_decide

/-- Number round trip closes. -/
theorem num_round_trip :
    parse (treeSign (.num 7)) = some (.num 7) := by native_decide

/-- Void round trip closes. -/
theorem void_round_trip :
    parse (treeSign .void) = some .void := by native_decide

/-- Nil round trip closes. -/
theorem nil_round_trip :
    parse (treeSign .nil) = some .nil := by native_decide

/-- Binary round trip closes on numbers. -/
theorem bin_round_trip :
    parse (treeSign (.bin "+" (.num 1) (.num 2)))
      = some (.bin "+" (.num 1) (.num 2)) := by native_decide

/-- Comparison round trip: application inside. -/
theorem cmp_round_trip :
    parse (treeSign (.bin "<" (.app (.name "f") (.name "x")) (.num 5)))
      = some (.bin "<" (.app (.name "f") (.name "x")) (.num 5)) := by
  native_decide

end Lambek.Transpiler
