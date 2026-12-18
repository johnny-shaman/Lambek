import Lambek.EighthSlice

-- Lambek, ninth slice (2026-12-18)
-- Calling a defined name is a trivial rewrite:
--   rw name → [name] → [contents]
-- A name and its contents are exchangeable, so the call can literally
-- be replaced by the contents as text, in preprocessing. There is no
-- hidden environment, no capture to worry about in this fragment, and
-- no step added to a proof by spelling the rewrite out.
namespace Lambek

/-- The general fact: if lookup finds the definition, calling the name
    is the same computation as running the contents directly. This is
    the textual substitution, stated as an equation. -/
theorem call_eq_contents {prog : Program} {name : String} {arrow : Arrow}
    (h : lookup prog name = some arrow) (x : Sign Int) :
    call prog name x = evalArrow arrow x := by
  unfold call
  rw [h]

/-- The chain for `succ`, end to end:
    `rw succ → [succ] → [[+ 1]]`, and the answer is `1`. -/
theorem succ_call_chain :
    call [("succ", Arrow.addN 1)] "succ" (lit 0) = lit 1 := rfl

#print axioms call_eq_contents

end Lambek
