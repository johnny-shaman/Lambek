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

end Lambek.Transpiler
