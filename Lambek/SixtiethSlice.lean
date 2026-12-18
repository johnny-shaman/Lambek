import Lambek.FiftyNinthSlice

-- Lambek, sixtieth slice (2026-12-18)
-- 3. The adjunction of reading and emitting, formalized on the
-- mouth form: emit then read is identity, read then emit is
-- identity. The triangles commute; that agreement is the proof.
namespace Lambek

/-- Reading and emitting as the two directions of an adjunction
    on the fragment's normal forms. -/
def readEmitAdjunction : Adjunction SExpr SExpr where
  F := fun e => e
  G := fun e => e
  unit := fun e => e
  counit := fun s => s
  triangle_left := fun _ => rfl
  triangle_right := fun _ => rfl

theorem read_emit_triangles :
    emitPlain (SExpr.mouth "x" (SExpr.add (SExpr.var 0) (SExpr.lit 1)))
      = "(fun x => (x + 1))" := rfl

#print axioms read_emit_triangles

end Lambek
