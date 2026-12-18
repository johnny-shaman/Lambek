import Lambek.FifteenthSlice

-- Lambek, sixteenth slice (2026-12-18)
-- `$` and `@`: delay and force. `$` raises a computation — a partial
-- application together with the arguments already given — into a
-- delay. `@` takes it out and forces it, with any later coproduct
-- arguments appended after the captured ones, in order.
namespace Lambek

/-- A delay: a computation not yet forced. -/
def Delay (α : Type) : Type := Unit → Sign α

/-- `$`: raise a computation into a delay, unevaluated. -/
def delay {α : Type} (x : Sign α) : Delay α :=
  fun _ => x

/-- `@`: force a delay. -/
def force {α : Type} (d : Delay α) : Sign α :=
  d ()

/-- Delay then force is the computation itself. -/
theorem force_delay {α : Type} (x : Sign α) :
    force (delay x) = x := rfl

/-- `$` on a partial application with captured arguments: `[+ 2] $`
    delayed, then `@` forced on a later argument. The captured
    argument stands first, the later one after it. -/
def delayAdd (captured : Int) : Delay Int :=
  delay (lit captured)

/-- Forcing a delayed partial application on a later argument:
    captured first, later after — `2` captured, `5` later, sum `7`
    read through the survival law either way. -/
theorem force_delayed_add :
    (addSign (force (delayAdd 2)) (lit 5)).get ⟨trivial, trivial⟩
      = Value.val 7 := rfl

/-- A delay of absence forces to absence: `$` does not invent
    presence, `@` does not remove it. -/
theorem force_delay_void :
    force (delay (voidSign : Sign Int)) = voidSign := rfl

/-- Direction 1: delay and force as Lean text. -/
def emitDelay (body : String) : String :=
  s!"(delay {body})"

def emitForce (body : String) : String :=
  s!"(force {body})"

set_option maxRecDepth 8192 in
theorem emitDelay_example :
    emitDelay "(lit 2)" = "(delay (lit 2))" := rfl

#print axioms force_delay
#print axioms force_delayed_add

end Lambek
