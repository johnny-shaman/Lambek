-- Lambek, first slice (hand-translated, 2026-12-12)
-- Partiality is received by `Part` (decided). Presence is the proposition
-- `Part.Dom` itself.
namespace Lambek

/-- `Part` is not in Lean core (it lives in Batteries/Mathlib), so the
    first slice defines the same structure locally: a domain proposition
    and a getter defined on it. -/
structure Part (α : Type) where
  Dom : Prop
  get : Dom → α

def Part.some {α : Type} (a : α) : Part α := ⟨True, fun _ => a⟩

def Part.map {α β : Type} (x : Part α) (f : α → β) : Part β :=
  ⟨x.Dom, fun h => f (x.get h)⟩

/-- A Sign value of type `T` is a Lean `Part ⟦T⟧`.
    Being present is the proposition `Dom`. -/
def present {α : Type} (x : Part α) : Prop := x.Dom

/-- `!_`: a `Part` with empty domain. Absence itself. -/
def void {α : Type} : Part α := ⟨False, fun h => h.elim⟩

/-- `_` (identity): what enters the mouth comes out as-is. -/
def idSign {α : Type} (x : Part α) : Part α := x

/-- `[+ 2]`: partial application. Absent stays absent. -/
def add2 (x : Part Int) : Part Int := x.map (· + 2)

/-- Presence preservation: `[+ 2]` does not change being present.
    The proof is the definition itself (`Iff.rfl`). -/
theorem add2_present {x : Part Int} : (add2 x).Dom ↔ x.Dom := Iff.rfl

/-- `[+ 2] 5 = 7`, read as a proof. -/
theorem prog : add2 (Part.some 5) = Part.some 7 := rfl

/-- What `*.st` leaves open (`?`, the outside of IO) is posited as an axiom.
    The trust boundary is audited by `#print axioms`. -/
axiom external : Part Int

theorem external_add2_present : (add2 external).Dom ↔ external.Dom := Iff.rfl

#print axioms add2_present
#print axioms external_add2_present

end Lambek
