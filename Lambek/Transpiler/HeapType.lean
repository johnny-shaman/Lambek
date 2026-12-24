import Lambek.Transpiler.InputDomain

-- Heap: type at write time does not move.
-- A type once emitted at an address is remembered.
namespace Lambek.Transpiler

/-- Heap cell with remembered type. -/
structure HeapCell where
  addr : Nat
  ty : SType

/-- Write fixes the type. -/
def writeCell (addr : Nat) (ty : SType) : HeapCell :=
  ⟨addr, ty⟩

/-- Type does not move after write. -/
theorem heap_type_fixed (addr : Nat) (ty : SType) :
    (writeCell addr ty).ty = ty := rfl

end Lambek.Transpiler
