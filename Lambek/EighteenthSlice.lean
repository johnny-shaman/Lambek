import Lambek.SeventeenthSlice

-- Lambek, eighteenth slice (2026-12-18)
-- Structs: `[x: 1 y: 2]`. A struct is anonymous — its name is not a
-- type; the structure itself is the type, and the field names carry
-- what a type ledger needs. Equality is deep data equality only:
-- same fields, same values, same thing.
namespace Lambek

/-- A struct value: named fields, in order. -/
abbrev Struct : Type := List (String × Value Int)

/-- Field access by name. First field wins, as with definitions;
    a missing field is `!_`, not a crash. -/
def getField : Struct → String → Value Int
  | [], _ => Value.void
  | (name, value) :: rest, target =>
      if name = target then value else getField rest target

theorem struct_get_x :
    getField [("x", Value.val 1), ("y", Value.val 2)] "x"
      = Value.val 1 := rfl

theorem struct_get_y :
    getField [("x", Value.val 1), ("y", Value.val 2)] "y"
      = Value.val 2 := rfl

/-- A missing field is absence. -/
theorem struct_get_missing :
    getField [("x", Value.val 1)] "z" = Value.void := rfl

/-- Deep data equality: same structure, same values — equal,
    whatever either was called. There is no nominal type to compare. -/
theorem struct_deep_eq :
    ([("x", Value.val 1), ("y", Value.val 2)] : Struct)
      = [("x", Value.val 1), ("y", Value.val 2)] := rfl

/-- Direction 1: a struct as Lean text, fields kept by name. -/
def emitStruct (fields : List (String × String)) : String :=
  "[" ++ String.intercalate ", "
    (fields.map fun (name, value) => s!"(\"{name}\", {value})") ++ "]"

set_option maxRecDepth 8192 in
theorem emitStruct_example :
    emitStruct [("x", "Value.val 1"), ("y", "Value.val 2")]
      = "[(\"x\", Value.val 1), (\"y\", Value.val 2)]" := rfl

#print axioms struct_get_x
#print axioms struct_get_missing

end Lambek
