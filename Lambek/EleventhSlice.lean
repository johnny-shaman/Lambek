import Lambek.TenthSlice

-- Lambek, eleventh slice (2026-12-18)
-- The mouth: `x ? x + 1`. A named parameter, and a body that uses the
-- name. From here on it is steady work: transpile ordinary Sign, one
-- construct at a time, each with its semantics and its emitted text.
namespace Lambek

/-- A body fragment with a variable: the inside of a mouth. The
    variable is an index (0 is the mouth's parameter); the name is
    kept for emission, where it is written back as a name. -/
inductive Body where
  | var : Nat → Body
  | lit : Int → Body
  | void : Body
  | add : Body → Body → Body

/-- Direction 2: evaluate a body under an environment. An unbound
    variable is `!_` as a value, as with unknown definitions. -/
def lookupEnv : List (Sign Int) → Nat → Sign Int
  | [], _ => voidSign
  | x :: _, 0 => x
  | _ :: rest, i + 1 => lookupEnv rest i

def evalBody (env : List (Sign Int)) : Body → Sign Int
  | Body.var i => lookupEnv env i
  | Body.lit n => lit n
  | Body.void => voidSign
  | Body.add a b => addSign (evalBody env a) (evalBody env b)

/-- Direction 1: a body as Lean text. Variable 0 is written with the
    mouth's parameter name. -/
def emitBody (param : String) : Body → String
  | Body.var 0 => param
  | Body.var i => s!"x{i}"
  | Body.lit n => s!"(lit {n})"
  | Body.void => "voidSign"
  | Body.add a b => s!"(addSign {emitBody param a} {emitBody param b})"

/-- A mouth: one named parameter and a body. `x ? x + 1` is
    `Mouth.mk "x" (Body.add (Body.var 0) (Body.lit 1))`. -/
structure Mouth where
  param : String
  body : Body

/-- Calling a mouth binds the parameter name to the argument. -/
def callMouth (m : Mouth) (x : Sign Int) : Sign Int :=
  evalBody [x] m.body

/-- A mouth transpiled: a Lean function, parameter name kept. -/
def emitMouth (m : Mouth) : String :=
  s!"(fun {m.param} => {emitBody m.param m.body})"

/-- `x ? x + 1`, applied to 41, is 42. -/
theorem mouth_inc :
    (callMouth ⟨"x", Body.add (Body.var 0) (Body.lit 1)⟩ (lit 41)).get
        ⟨trivial, trivial⟩
      = Value.val 42 := rfl

/-- The mouth on `!_`: survival, `x ? x + 1` applied to absence is 1. -/
theorem mouth_inc_void :
    (callMouth ⟨"x", Body.add (Body.var 0) (Body.lit 1)⟩ voidSign).get
        ⟨trivial, trivial⟩
      = Value.val 1 := rfl

set_option maxRecDepth 8192 in
theorem emitMouth_example :
    emitMouth ⟨"x", Body.add (Body.var 0) (Body.lit 1)⟩
      = "(fun x => (addSign x (lit 1)))" := rfl

#print axioms mouth_inc
#print axioms mouth_inc_void

end Lambek
