import Lambek.NinetySixthSlice

-- Lambek, ninety-seventh slice (2026-12-20)
-- Weakening $/@: $x is an arrow to x's seat, not a copy.
-- Writing through it respects x's type. Where the type is
-- decided decides the adjudication:
--   statically decided   -> a mismatched write cannot be written
--   compile-time decided -> the same, once the compiler knows
--   decided only at run  -> the VM checks; mismatch falls
--                           through as !_ and the seat is unchanged
namespace Lambek

/-- A seat: a present value. $x points here. -/
def Seat (α : Type) := Present α

/-- Writing through the seat. The value must have the seat's
    type, so a mismatched write has no term at this layer.
    Presence is carried through the write. -/
def writeSeat {α : Type} (_seat : Seat α) (v : α) : Seat α :=
  ⟨Value.val v, by intro h; cases h⟩

theorem writeSeat_present {α : Type} (seat : Seat α) (v : α) :
    (writeSeat seat v).1 = Value.val v := rfl

/-- The example: x : 8, $x # 10, then x > 9. -/
def seatX : Seat Int := presentOf 8

theorem write_then_read :
    (writeSeat seatX 10).1 = Value.val 10 := rfl

theorem write_then_greater :
    ∃ n : Int, (writeSeat seatX 10).1 = Value.val n ∧ n > 9 :=
  ⟨10, rfl, by decide⟩

/-- What the VM sees when the type is not decided earlier:
    a tagged value. -/
inductive DynValue
  | int (n : Int)
  | text (s : String)

/-- VM-side check for an Int seat. A mismatch is absence
    (the !_ fall-through), not a write. -/
def vmWriteInt (seat : Seat Int) : DynValue → Value Int
  | DynValue.int n => (writeSeat seat n).1
  | DynValue.text _ => Value.void

theorem vm_write_int (seat : Seat Int) (n : Int) :
    vmWriteInt seat (DynValue.int n) = Value.val n := rfl

theorem vm_mismatch_falls_through (seat : Seat Int) (s : String) :
    vmWriteInt seat (DynValue.text s) = Value.void := rfl

#print axioms writeSeat_present
#print axioms write_then_greater
#print axioms vm_mismatch_falls_through

end Lambek
