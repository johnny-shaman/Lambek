import Lambek.EightyFifthSlice

-- Lambek, eighty-sixth slice (2026-12-20)
-- Emitted addition and multiplication read back:
-- `(x + 1)` and `(x * 2)` as trees, round trip on text.
namespace Lambek

/-- Read the emitted binary fragment with atom operands. -/
def readEmittedBinary (text : String) : Option SExpr :=
  match text.splitOn " + " with
  | [lhs, rhs] =>
      match readEmittedAtom (lhs.drop 1).toString, readEmittedAtom (rhs.take (rhs.length - 1)).toString with
      | some a, some b => some (SExpr.add a b)
      | _, _ => none
  | _ =>
      match text.splitOn " * " with
      | [lhs, rhs] =>
          match readEmittedAtom (lhs.drop 1).toString,
                readEmittedAtom (rhs.take (rhs.length - 1)).toString with
          | some a, some b => some (SExpr.mul a b)
          | _, _ => none
      | _ => none

theorem read_emitted_add :
    readEmittedBinary "(x + 1)"
      = some (SExpr.add (SExpr.var 0) (SExpr.lit 1))
    := by native_decide

theorem read_emitted_mul :
    readEmittedBinary "(x * 2)"
      = some (SExpr.mul (SExpr.var 0) (SExpr.lit 2))
    := by native_decide

theorem binary_round_trip :
    (readEmittedBinary
      (emitPlain (SExpr.add (SExpr.var 0) (SExpr.lit 1)))).map emitPlain
      = some "(x + 1)" := by native_decide

end Lambek
