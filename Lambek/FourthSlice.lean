import Lambek.ThirdSlice

-- Lambek, fourth slice (2026-12-18)
-- Arrows enter the fragment: `_` (identity), `[+ n]` (partial
-- application), and composition. Same shape as before: `evalArrow`
-- is the semantics, `emitArrow` is the transpiled text.
namespace Lambek

/-- Arrow fragment: identity, partial application of `+`, composition.
    Composition is written left-to-right, as the value flows. -/
inductive Arrow where
  | id : Arrow
  | addN : Int → Arrow
  | comp : Arrow → Arrow → Arrow

/-- Direction 2: an arrow is a function on computations. -/
def evalArrow : Arrow → Sign Int → Sign Int
  | Arrow.id => fun x => x
  | Arrow.addN n => fun x => x.map (addValue (Value.val n))
  | Arrow.comp f g => fun x => evalArrow g (evalArrow f x)

/-- Direction 1: the arrow transpiled to Lean text. -/
def emitArrow : Arrow → String
  | Arrow.id => "(fun x => x)"
  | Arrow.addN n => s!"(fun x => x.map (addValue (Value.val {n})))"
  | Arrow.comp f g => s!"(fun x => {emitArrow g} ({emitArrow f} x))"

/-- `_` really is identity, on any computation. -/
theorem evalArrow_id (x : Sign Int) : evalArrow Arrow.id x = x := rfl

/-- Composition with `_` on the left changes nothing. -/
theorem evalArrow_comp_id_left (f : Arrow) (x : Sign Int) :
    evalArrow (Arrow.comp Arrow.id f) x = evalArrow f x := rfl

/-- `[+ 2]` then `[+ 3]`, applied to 5, is 10. -/
theorem evalArrow_comp_add :
    evalArrow (Arrow.comp (Arrow.addN 2) (Arrow.addN 3)) (lit 5) = lit 10 := rfl

/-- Survival flows through composition: `[+ 2]` then `[+ 3]` on `!_`
    is 5. Neither step brings the other down. -/
theorem evalArrow_comp_void :
    evalArrow (Arrow.comp (Arrow.addN 2) (Arrow.addN 3)) voidSign = lit 5 := rfl

/-- The emitted text for `[+ 2]`, pinned. -/
theorem emitArrow_add2 :
    emitArrow (Arrow.addN 2)
      = "(fun x => x.map (addValue (Value.val 2)))" := rfl

#print axioms evalArrow_comp_void
#print axioms emitArrow_add2

end Lambek
