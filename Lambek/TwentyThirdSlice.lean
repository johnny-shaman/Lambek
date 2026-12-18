import Lambek.TwentySecondSlice

-- Lambek, twenty-third slice (2026-12-18)
-- Parameter blocks, reference passing, and defaults. A parenthesized
-- mouth `(x y)` receives one vessel and destructures it — one
-- parenthesis, one reference, one arity step that cannot be split.
-- A parameter may carry a default (`x : 0`): absent argument, the
-- default stands; present argument, it wins.
namespace Lambek

/-- A parameter with a default value. -/
structure Param where
  name : String
  default : Value Int

/-- Binding a parameter: a present argument wins, an absent one
    falls to the default. The void chain, at the mouth. -/
def bindParam (p : Param) (arg : Value Int) : Value Int :=
  match arg with
  | Value.val _ => arg
  | Value.void => p.default

theorem bind_present_wins :
    bindParam ⟨"x", Value.val 0⟩ (Value.val 5) = Value.val 5 := rfl

theorem bind_absent_default :
    bindParam ⟨"x", Value.val 0⟩ Value.void = Value.val 0 := rfl

/-- Reference passing: a parenthesized mouth receives the vessel
    whole and destructures it inside. `(x y) ? x + y` applied to the
    pair `3, 4` is `7`. One parenthesis is one arity step. -/
theorem ref_destructure :
    (addSign (fstSign (pairSign (lit 3) (lit 4)))
      (sndSign (pairSign (lit 3) (lit 4)))).get
        ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩
      = Value.val 7 := rfl

/-- Direction 1: a parameter block as Lean text, defaults kept. -/
def emitParam (p : Param) : String :=
  s!"({p.name} : Sign Int := {match p.default with
    | Value.val n => s!"(lit {n})"
    | Value.void => "voidSign"})"

set_option maxRecDepth 8192 in
theorem emitParam_example :
    emitParam ⟨"x", Value.val 0⟩ = "(x : Sign Int := (lit 0))" := rfl

#print axioms bind_present_wins
#print axioms bind_absent_default
#print axioms ref_destructure

end Lambek
