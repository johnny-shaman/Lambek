import Lambek.FourthSlice

-- Lambek, fifth slice (2026-12-18)
-- Definitions: a name bound to an arrow, called later. Two Sign rules
-- are encoded from the start:
--   * first definition wins — a later definition of the same name does
--     not override the first;
--   * a definition is a snapshot — what was grabbed stays grabbed.
-- In this fragment arrows are closed, so the snapshot is automatic;
-- the first-wins rule is the part that needs pinning.
namespace Lambek

/-- A program fragment: definitions in order. -/
def Program : Type := List (String × Arrow)

/-- Look a name up. First match wins. -/
def lookup : Program → String → Option Arrow
  | [], _ => none
  | (name, arrow) :: rest, target =>
      if name = target then some arrow else lookup rest target

/-- Direction 2: call a defined name on a computation. An unknown name
    is `!_` as a value — the computation arrives, the value is absent. -/
def call (prog : Program) (name : String) (x : Sign Int) : Sign Int :=
  match lookup prog name with
  | some arrow => evalArrow arrow x
  | none => voidSign

/-- Direction 1: definitions transpiled to Lean declarations, in order.
    Duplicate names are dropped after the first, matching first-wins;
    emitting both would make Lean reject the second or shadow the
    first, neither of which is Sign's rule. -/
def emitProgram : Program → List String → String
  | [], _ => ""
  | (name, arrow) :: rest, seen =>
      if seen.contains name then emitProgram rest seen
      else s!"def {name} : Sign Int → Sign Int := {emitArrow arrow}\n"
        ++ emitProgram rest (name :: seen)

def emitDefs (prog : Program) : String := emitProgram prog []

/-- A defined name, called: `inc` is `[+ 1]`, so `inc 41 = 42`. -/
theorem call_inc :
    call [("inc", Arrow.addN 1)] "inc" (lit 41) = lit 42 := rfl

/-- First definition wins: the second `inc` does not override. -/
theorem call_first_wins :
    call [("inc", Arrow.addN 1), ("inc", Arrow.addN 100)] "inc" (lit 41)
      = lit 42 := rfl

/-- An unknown name is `!_`, not a crash and not non-arrival. -/
theorem call_unknown :
    call [("inc", Arrow.addN 1)] "dec" (lit 41) = voidSign := rfl

-- The emitted declarations, pinned: the duplicate is dropped.
set_option maxRecDepth 8192 in
theorem emitDefs_example :
    emitDefs [("inc", Arrow.addN 1), ("inc", Arrow.addN 100)]
      = "def inc : Sign Int → Sign Int := (fun x => x.map (addValue (Value.val 1)))\n"
      := rfl

#print axioms call_first_wins
#print axioms emitDefs_example

end Lambek
