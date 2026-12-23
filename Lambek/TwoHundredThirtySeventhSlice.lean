import Lambek.TwoHundredThirtySixthSlice

-- Lambek, two-hundred-thirty-seventh slice (2026-12-23)
-- Absorption manifest: per-shape skeleton slices are
-- absorbed by the general pipeline (slices 225-236).
-- They remain as selfhost-facing pins; new work goes
-- to the general form, not per-shape tables.
namespace Lambek

/-- General pipeline covers the guard shape. -/
theorem absorbed_guard_shape :
    signToLean "b = 0" = some "(b = 0)" := by native_decide

end Lambek
