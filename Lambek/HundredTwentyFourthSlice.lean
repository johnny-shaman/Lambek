import Lambek.HundredTwentyThirdSlice

-- Lambek, hundred-twenty-fourth slice (2026-12-21)
-- Where the type calculation actually has to happen.
-- A literal's birth is decided while parsing (slice 43):
-- a bare number is analysis, a character, address or
-- word is algebra. No literal seat is born as a generic
-- A waiting for inference, and copying the structure
-- that plain Sign already shows into a *.st file adds
-- no opening of its own. What does not close is IO.
-- An address first written with infix `#` is the place
-- where type calculation is owed; plain uses of an
-- address open nothing, and a later infix `#` at the
-- same address does not open it again. So a program
-- with no infix `#` has an empty ledger: there is
-- nothing for a *.st file to carry. Transpiling to
-- Lean is the essential direction; proving the
-- transpiler accompanies it, and this slice only pins
-- where the opening sites are.
namespace Lambek

/-- The side a literal is born on, decided at parse
    time from its spelling. -/
def birthSide : LitKind → SeatSide
  | .number => .analysis
  | .char => .algebra
  | .address => .algebra
  | .word => .algebra
  | .string => .algebra

/-- Number and address are different births, told
    apart by the parser, not by later inference. -/
theorem number_and_address_births_differ :
    birthSide .number ≠ birthSide .address := by
  decide

/-- Every literal kind has its side already: the
    parse leaves no generic seat behind. -/
theorem every_literal_birth_is_decided (k : LitKind) :
    birthSide k = .analysis ∨ birthSide k = .algebra := by
  cases k <;> first | exact Or.inl rfl | exact Or.inr rfl

/-- Uses of an address in a text. Only the infix `#`
    use is an IO opening; a plain use is just reading
    the structure plain Sign already shows. -/
inductive AddrUse where
  | plain : Nat → AddrUse
  | infixWrite : Nat → AddrUse
deriving DecidableEq

/-- Opening sites: the first infix `#` at each
    address, in order of appearance. -/
def openingSitesGo : List AddrUse → List Nat → List Nat
  | [], _ => []
  | .plain _ :: rest, seen => openingSitesGo rest seen
  | .infixWrite a :: rest, seen =>
      if seen.contains a then openingSitesGo rest seen
      else a :: openingSitesGo rest (a :: seen)

def openingSites (uses : List AddrUse) : List Nat :=
  openingSitesGo uses []

/-- The ledger a text carries is exactly its opening
    sites. Structure copied from plain Sign is not
    an entry in it. -/
def ledgerOf (uses : List AddrUse) : List Nat :=
  openingSites uses

/-- No infix `#`, no opening: the ledger is empty,
    whatever literals and structure the text has. -/
theorem no_infix_write_no_openings
    (uses : List AddrUse) (seen : List Nat)
    (h : ∀ a, AddrUse.infixWrite a ∉ uses) :
    openingSitesGo uses seen = [] := by
  induction uses generalizing seen with
  | nil => rfl
  | cons u rest ih =>
      cases u with
      | plain a =>
          exact ih seen (fun b hb => h b (List.mem_cons_of_mem _ hb))
      | infixWrite a =>
          exact absurd List.mem_cons_self (h a)

theorem ledger_empty_without_io (uses : List AddrUse)
    (h : ∀ a, AddrUse.infixWrite a ∉ uses) :
    ledgerOf uses = [] :=
  no_infix_write_no_openings uses [] h

/-- The first infix `#` at an address opens it once;
    writing there again does not reopen it, and a
    different address is its own opening. -/
theorem first_infix_write_opens_once :
    openingSites
        [.infixWrite 0x1000, .plain 0x1000,
         .infixWrite 0x1000, .infixWrite 0x2000]
      = [0x1000, 0x2000] := rfl

#print axioms number_and_address_births_differ
#print axioms every_literal_birth_is_decided
#print axioms ledger_empty_without_io
#print axioms first_infix_write_opens_once

end Lambek
