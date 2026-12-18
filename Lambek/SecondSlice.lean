import Lambek.FirstSlice

-- Lambek, second slice (2026-12-18)
-- Two layers, kept apart:
--   * `Part` is strict: a computation that never arrives stays absent.
--   * `Value.void` (`!_`) is a known absence inside a value, and
--     arithmetic follows the survival law: `7 + !_ = 7`.
-- Collapsing the two layers into one strict `Part` was tried before
-- and hurt: one `!_` would bring the whole computation down, against
-- the binding law (`g !_ = g`) and the survival law.
namespace Lambek

/-- A Sign value, once the computation has arrived: either `!_` or a
    present payload. The tag is decidable, unlike `Part.Dom`, which is
    what makes the survival law definable without classical logic. -/
inductive Value (α : Type) where
  | void : Value α
  | val : α → Value α
deriving DecidableEq

/-- A Sign computation: partiality outside, `!_` inside. -/
def Sign (α : Type) : Type := Part (Value α)

/-- `!_` as a value: the computation arrives, the value is absent. -/
def voidSign {α : Type} : Sign α := Part.some Value.void

/-- A literal value. -/
def lit {α : Type} (a : α) : Sign α := Part.some (Value.val a)

/-- Addition on values, survival law: `!_` binds nothing, the operation
    stands on the present operands. `!_ + !_ = !_`. -/
def addValue : Value Int → Value Int → Value Int
  | Value.void, y => y
  | x, Value.void => x
  | Value.val a, Value.val b => Value.val (a + b)

/-- `[+ 2]` on computations: strict in arrival (`Part.map` keeps `Dom`),
    survival inside the value. -/
def add2Sign (x : Sign Int) : Sign Int :=
  x.map (addValue (Value.val 2))

/-- Arrival is preserved exactly: non-arrival stays non-arrival. -/
theorem add2Sign_dom {x : Sign Int} : (add2Sign x).Dom ↔ x.Dom := Iff.rfl

/-- But a known `!_` does not bring `[+ 2]` down: the 2 survives. -/
theorem add2Sign_void : add2Sign voidSign = lit 2 := rfl

/-- `[+ 2] 5 = 7`, as before. -/
theorem add2Sign_five : add2Sign (lit 5) = lit 7 := rfl

/-- The survival law itself, at the value layer. -/
theorem survival : addValue (Value.val 7) Value.void = Value.val 7 := rfl

#print axioms add2Sign_void
#print axioms survival

end Lambek
