import Lambek.FourteenthSlice

-- Lambek, fifteenth slice (2026-12-18)
-- The rest of the range family (tier 12):
--   `~+` arithmetic, `~-` arithmetic reversed,
--   `~*` geometric, `~/` geometric reversed, `~^` power.
-- Each is a descriptor (start and step/ratio); reading takes as many
-- elements as the context asks for. The end, when written, is the
-- mouth it stops at: `1 ~+ 2 ~ 7` gathers `1 3 5`.
namespace Lambek

/-- `a ~+ d`, first `n` elements: arithmetic progression. -/
def arithSeats (a d : Int) : Nat → Seats
  | 0 => []
  | n + 1 => Value.val a :: arithSeats (a + d) d n

/-- `a ~- d`: arithmetic, reversed step. -/
def arithRevSeats (a d : Int) (n : Nat) : Seats :=
  arithSeats a (-d) n

/-- `a ~* r`, first `n` elements: geometric progression. -/
def geomSeats (a r : Int) : Nat → Seats
  | 0 => []
  | n + 1 => Value.val a :: geomSeats (a * r) r n

/-- `a ~/ r`: geometric, reversed ratio (division step, exact here). -/
def geomRevSeats (a r : Int) : Nat → Seats
  | 0 => []
  | n + 1 => Value.val a :: geomRevSeats (a / r) r n

/-- `a ~^ e`, first `n` elements: powers. -/
def powerSeats (a : Int) : Nat → Nat → Seats
  | _, 0 => []
  | e, n + 1 => Value.val (a ^ e) :: powerSeats a (e + 1) n

theorem arith_example :
    resolveSeats (arithSeats 1 2 3) = [1, 3, 5] := rfl

theorem arith_rev_example :
    resolveSeats (arithRevSeats 7 2 3) = [7, 5, 3] := rfl

theorem geom_example :
    resolveSeats (geomSeats 1 2 4) = [1, 2, 4, 8] := rfl

theorem geom_rev_example :
    resolveSeats (geomRevSeats 8 2 4) = [8, 4, 2, 1] := rfl

theorem power_example :
    resolveSeats (powerSeats 2 0 4) = [1, 2, 4, 8] := rfl

/-- Direction 1: the family as Lean text, one name per form. -/
def emitRangeForm (form : String) (a d : Int) : String :=
  s!"({form} {a} {d})"

set_option maxRecDepth 8192 in
theorem emitRangeForm_example :
    emitRangeForm "arithSeats" 1 2 = "(arithSeats 1 2)" := rfl

#print axioms arith_example
#print axioms geom_example
#print axioms power_example

end Lambek
