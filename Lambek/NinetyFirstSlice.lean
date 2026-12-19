import Lambek.NinetiethSlice

-- Lambek, ninety-first slice (2026-12-20)
-- The two-mouth reading wired into the file path, with
-- emission naming variables from their mouths:
-- `dot : x ? y ? x * y` becomes
-- `def dot : Int → Int → Int := (fun x => (fun y => (x * y)))`.
namespace Lambek

/-- Emit with mouth names in scope: var 0 is the innermost. -/
def emitNamed (names : List String) : SExpr → String
  | SExpr.var i => names.getD i "x"
  | SExpr.lit n => s!"{n}"
  | SExpr.mul a b => s!"({emitNamed names a} * {emitNamed names b})"
  | SExpr.add a b => s!"({emitNamed names a} + {emitNamed names b})"
  | SExpr.mouth param body =>
      s!"(fun {param} => {emitNamed (param :: names) body})"
  | e => emitPlain e

theorem dot_emits_named :
    emitNamed []
        (SExpr.mouth "x"
          (SExpr.mouth "y" (SExpr.mul (SExpr.var 1) (SExpr.var 0))))
      = "(fun x => (fun y => (x * y)))" := rfl

set_option maxRecDepth 65536 in
theorem dot_typed_named :
    "def dot : Int → Int → Int := "
      ++ emitNamed []
          (SExpr.mouth "x"
            (SExpr.mouth "y" (SExpr.mul (SExpr.var 1) (SExpr.var 0))))
      = "def dot : Int → Int → Int := (fun x => (fun y => (x * y)))"
    := rfl

#print axioms dot_emits_named

end Lambek
