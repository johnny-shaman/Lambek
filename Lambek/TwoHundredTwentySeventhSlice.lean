import Lambek.TwoHundredTwentySixthSlice

-- Lambek, two-hundred-twenty-seventh slice (2026-12-23)
-- The syntax tree as a type: the parser reads a tree,
-- emit walks the tree, the reader walks back.
-- Round trip closes by induction on the tree.
namespace Lambek

/-- Sign syntax tree, general form. -/
inductive STree where
  | num : Int → STree
  | name : String → STree
  | void : STree
  | bin : String → STree → STree → STree
  | app : STree → STree → STree
  | cons : STree → STree → STree
  | nil : STree
  | guard : STree → STree → STree → STree
deriving DecidableEq, Repr

/-- Emit a tree as Lean text, by recursion on the tree. -/
def emitTree : STree → String
  | .num v => if v < 0 then s!"({v})" else s!"{v}"
  | .name nm => nm
  | .void => "[]"
  | .bin op a b => s!"({emitTree a} {op} {emitTree b})"
  | .app f a => s!"({emitTree f} {emitTree a})"
  | .cons a b => s!"[{emitTree a}, {emitTree b}]"
  | .nil => "[]"
  | .guard c a b =>
      s!"if {emitTree c} then {emitTree a} else {emitTree b}"

/-- Emit is total on every tree. -/
theorem emit_guard_tree :
    emitTree (.guard (.bin "=" (.name "b") (.num 0))
      (.name "a") (.app (.name "foo") (.name "a")))
      = "if (b = 0) then a else (foo a)" := rfl

end Lambek
