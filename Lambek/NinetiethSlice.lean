import Lambek.EightyNinthSlice

-- Lambek, ninetieth slice (2026-12-20)
-- Two mouths in text: `dot : x ? y ? x * y` keeps its body.
-- Multiplication binds tighter than application; both
-- parameters substitute, outer as var 1, inner as var 0,
-- and emission names them from the mouths.
namespace Lambek

/-- Substitute two parameters: inner var 0, outer var 1. -/
def substTwo (outer inner : String) : SExpr → SExpr
  | SExpr.call name SExpr.void =>
      if name = inner then SExpr.var 0
      else if name = outer then SExpr.var 1
      else SExpr.call name SExpr.void
  | SExpr.mul a b => SExpr.mul (substTwo outer inner a)
      (substTwo outer inner b)
  | SExpr.add a b => SExpr.add (substTwo outer inner a)
      (substTwo outer inner b)
  | e => e

/-- Read `x * y` where both sides are bare names. -/
def parseNameMul : List Tok → Option SExpr
  | [Tok.name a, Tok.star, Tok.name b] =>
      some (SExpr.mul (SExpr.call a SExpr.void)
        (SExpr.call b SExpr.void))
  | _ => none

theorem dot_body_reads :
    parseNameMul (tokenize 100 "x * y".toList)
      = some (SExpr.mul (SExpr.call "x" SExpr.void)
          (SExpr.call "y" SExpr.void))
    := by native_decide

theorem dot_substitutes :
    substTwo "x" "y"
        (SExpr.mul (SExpr.call "x" SExpr.void)
          (SExpr.call "y" SExpr.void))
      = SExpr.mul (SExpr.var 1) (SExpr.var 0) := rfl

end Lambek
