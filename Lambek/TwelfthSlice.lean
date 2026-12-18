import Lambek.EleventhSlice

-- Lambek, twelfth slice (2026-12-18)
-- The product: `a, b`. Two values bound together without mixing.
-- Arrival is strict (both sides must arrive), absence inside a
-- component stays inside that component: `!_, 2` is a pair whose
-- first component is absent, not an absent pair.
namespace Lambek

/-- A product value: components keep their own presence. -/
def ProdSign (α β : Type) : Type := Part (Value α × Value β)

/-- `a, b` on computations. -/
def pairSign (x : Sign Int) (y : Sign Int) : ProdSign Int Int :=
  ⟨x.Dom ∧ y.Dom, fun h => (x.get h.1, y.get h.2)⟩

/-- First projection: the component, with its own presence. -/
def fstSign (p : ProdSign Int Int) : Sign Int :=
  p.map Prod.fst

/-- Second projection. -/
def sndSign (p : ProdSign Int Int) : Sign Int :=
  p.map Prod.snd

/-- `1, 2` projected back: the first component is 1. -/
theorem pair_fst :
    (fstSign (pairSign (lit 1) (lit 2))).get ⟨trivial, trivial⟩
      = Value.val 1 := rfl

theorem pair_snd :
    (sndSign (pairSign (lit 1) (lit 2))).get ⟨trivial, trivial⟩
      = Value.val 2 := rfl

/-- `!_, 2`: the pair arrives, the first component is absent,
    the second is untouched. Absence does not leak across the comma. -/
theorem pair_void_fst :
    (fstSign (pairSign voidSign (lit 2))).get ⟨trivial, trivial⟩
      = Value.void := rfl

theorem pair_void_snd :
    (sndSign (pairSign voidSign (lit 2))).get ⟨trivial, trivial⟩
      = Value.val 2 := rfl

/-- Direction 1: the product as Lean text. -/
def emitPair (a b : String) : String :=
  s!"(pairSign {a} {b})"

set_option maxRecDepth 8192 in
theorem emitPair_example :
    emitPair "(lit 1)" "(lit 2)" = "(pairSign (lit 1) (lit 2))" := rfl

#print axioms pair_fst
#print axioms pair_void_snd

end Lambek
