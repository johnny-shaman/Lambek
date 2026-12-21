import Lambek.HundredThirtyFirstSlice

-- Lambek, hundred-thirty-second slice (2026-12-22)
-- Slice 130 counted nested product types in a
-- model function; this slice wires the counting
-- into emit. `typeOfBody` itself now recurses on
-- product factors, so every emit path that asks
-- it carries the nesting. A twofold product is
-- unchanged; a threefold product no longer
-- wears a twofold type over a threefold value,
-- which Lean would have refused -- or worse,
-- read as another shape.
namespace Lambek

/-- A threefold product is typed threefold. -/
theorem threefold_product_typed :
    transpileFileEntrance "p : 1,2,3\n"
      = "import Lambek\nopen Lambek\nnamespace Signet\ndef p : Int × (Int × Int) := (1, (2, 3))\nend Signet\n"
    := by native_decide

/-- A twofold product is unchanged. -/
theorem twofold_product_unchanged :
    transpileFileEntrance "p : 1,2\n"
      = "import Lambek\nopen Lambek\nnamespace Signet\ndef p : Int × Int := (1, 2)\nend Signet\n"
    := by native_decide

end Lambek
