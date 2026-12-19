import Lambek.NinetyFifthSlice

-- Lambek, ninety-sixth slice (2026-12-20)
-- Rows that cannot overlap: each row carries its presence
-- decision in its type, so two rows for the same seat
-- cannot both be present. The guard's exclusion, said by
-- the type.
namespace Lambek

/-- A row for a seat: present with proof, or absent. -/
inductive Row (α : Type)
  | present (p : Present α)
  | absent

/-- Resolving two rows: first present wins, as definitions do. -/
def resolveRow {α : Type} : Row α → Row α → Row α
  | Row.present p, _ => Row.present p
  | Row.absent, other => other

theorem resolve_present_wins (p q : Present Int) :
    resolveRow (Row.present p) (Row.present q) = Row.present p := rfl

theorem resolve_absent_falls (q : Present Int) :
    resolveRow Row.absent (Row.present q) = Row.present q := rfl

theorem resolve_both_absent :
    resolveRow (Row.absent : Row Int) Row.absent = Row.absent := rfl

#print axioms resolve_present_wins
#print axioms resolve_absent_falls

end Lambek
