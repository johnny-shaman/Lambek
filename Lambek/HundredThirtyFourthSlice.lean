import Lambek.HundredThirtyThirdSlice

-- Lambek, hundred-thirty-fourth slice (2026-12-22)
-- Struct projection reads: `point ' x` was a
-- ledger axiom while the struct definition itself
-- read (slice 113). The field pairs carry the
-- type, and projection is the lens side: the
-- bare line carries the field's value, checked
-- by Lean. An absent field is named absence,
-- as slice 18 modeled, not an invented value.
namespace Lambek

/-- Projection carries the field's value. -/
theorem struct_projection_reads :
    transpileFileEntrance "point : [x: 3 y: 4]\npoint ' x\n"
      = "import Lambek\nopen Lambek\nnamespace Signet\nstructure pointStruct where\n  x : Int\n  y : Int\ndef point : pointStruct := { x := 3, y := 4 }\ntheorem sequence0 : (point.x) = 3 := rfl\nend Signet\n"
    := by native_decide

/-- An absent field is named absence. -/
theorem struct_absent_field_is_absence :
    transpileFileEntrance "point : [x: 3 y: 4]\npoint ' z\n"
      = "import Lambek\nopen Lambek\nnamespace Signet\nstructure pointStruct where\n  x : Int\n  y : Int\ndef point : pointStruct := { x := 3, y := 4 }\n-- warning: absent field, absence\ntheorem sequence0 : (voidSign : Sign Int) = (voidSign : Sign Int) := rfl\nend Signet\n"
    := by native_decide

end Lambek
