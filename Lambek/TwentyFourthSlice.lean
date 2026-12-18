import Lambek.TwentyThirdSlice

-- Lambek, twenty-fourth slice (2026-12-18)
-- IO: `#` writes once, `@` reads once. Looping is the recursion /
-- map side's business (`[0x... #,]` writes per element); `#` itself
-- is a single write. A successful write answers the destination
-- address; if the place or the value is `!_`, nothing is written
-- and the answer is `!_`. The outside of IO is an axiom: the world
-- is given, not derived, and the ledger says so.
namespace Lambek

/-- An address: integer-born, control side. -/
structure Addr where
  raw : Nat

/-- `#`: one write. Success answers the address written to;
    absent place or absent value writes nothing and answers `!_`. -/
def writeOnce (place : Value Addr) (value : Value Int) :
    Value Addr :=
  match place, value with
  | Value.val addr, Value.val _ => Value.val addr
  | _, _ => Value.void

theorem write_success :
    (match writeOnce (Value.val ⟨0x1000⟩) (Value.val 42) with
     | Value.val addr => addr.raw
     | Value.void => 0) = 0x1000 := rfl

theorem write_void_value :
    writeOnce (Value.val ⟨0x1000⟩) Value.void = Value.void := rfl

theorem write_void_place :
    writeOnce Value.void (Value.val 42) = Value.void := rfl

/-- `@[addr]`: one read. What the world gives is an axiom — the
    trust boundary, named. -/
axiom worldRead : Addr → Sign Int

/-- Reading is present-or-absent like everything else; the axiom is
    the only place the outside enters, and `#print axioms` audits it. -/
theorem read_is_sign (addr : Addr) :
    (worldRead addr).Dom ∨ ¬ (worldRead addr).Dom :=
  Classical.em _

#print axioms write_success
#print axioms read_is_sign

/-- Direction 1: IO as Lean text. -/
def emitWrite (place value : String) : String :=
  s!"(writeOnce {place} {value})"

set_option maxRecDepth 8192 in
theorem emitWrite_example :
    emitWrite "addr" "(Value.val 42)"
      = "(writeOnce addr (Value.val 42))" := rfl

end Lambek
