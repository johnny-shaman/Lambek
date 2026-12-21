import Lambek.HundredFortyFourthSlice

-- Lambek, hundred-forty-fifth slice (2026-12-22)
-- An indented structure reads: `point :` with
-- fields deeper is the same anonymous product
-- as the vessel writing, and projection carries
-- its value.
namespace Lambek

/-- Indented structure and projection. -/
theorem indented_struct_reads :
    transpileFileEntrance "point :\n    x : 3\n    y : 4\npoint ' x\n"
      = "import Lambek\nopen Lambek\nnamespace Signet\nstructure pointStruct where\n  x : Int\n  y : Int\ndef point : pointStruct := { x := 3, y := 4 }\ntheorem sequence0 : (point.x) = 3 := rfl\nend Signet\n"
    := by native_decide

end Lambek
