import Lambek.TwentyFourthSlice

-- Lambek, twenty-fifth slice (2026-12-18)
-- Operator overloading. The operator table is a struct
-- (`operators.sn`), loaded by default; a definition written before
-- the load declaration wins over the table. Overloading `+` for
-- vectors needs ordinary addition inside the body: grab it by name
-- before overloading — a definition is a snapshot, so what was
-- grabbed stays ordinary. That is the decided resolution, over
-- deciding by birth of the operands.
namespace Lambek

/-- A two-component vector, for the overload example. -/
structure Vec where
  x : Int
  y : Int

/-- Ordinary addition, grabbed by name before the overload. -/
def addOrdinary (a b : Int) : Int := a + b

/-- `+` overloaded for vectors; the body uses the grabbed ordinary
    addition, component by component. -/
def addVec (a b : Vec) : Vec :=
  ⟨addOrdinary a.x b.x, addOrdinary a.y b.y⟩

theorem addVec_example :
    addVec ⟨1, 2⟩ ⟨10, 20⟩ = ⟨11, 22⟩ := rfl

/-- The grabbed name stays ordinary after the overload exists:
    snapshot, not a view. -/
theorem grabbed_stays_ordinary :
    addOrdinary 1 2 = 3 := rfl

/-- An operator table entry: symbol, tier, associativity.
    A partial table written before the load declaration replaces
    the tiers it names; the rest of the table stands. -/
structure OpEntry where
  symbol : String
  tier : Nat

def lookupTier : List OpEntry → String → Option Nat
  | [], _ => none
  | e :: rest, target =>
      if e.symbol = target then some e.tier else lookupTier rest target

/-- First entry wins: the pre-declared table is consulted first. -/
theorem predeclaration_wins :
    lookupTier [⟨"+", 99⟩, ⟨"+", 14⟩] "+" = some 99 := rfl

/-- Direction 1: an overload as Lean text. -/
def emitOverload (symbol impl : String) : String :=
  s!"(overload \"{symbol}\" {impl})"

set_option maxRecDepth 8192 in
theorem emitOverload_example :
    emitOverload "+" "addVec" = "(overload \"+\" addVec)" := rfl

#print axioms addVec_example
#print axioms predeclaration_wins

end Lambek
