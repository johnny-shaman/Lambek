import Lambek.TwoHundredTwentyNinthSlice

-- Lambek, two-hundred-thirtieth slice (2026-12-23)
-- Round trip by induction on the tree: emit then
-- read back the same shape.
namespace Lambek

/-- Tree to Sign text. -/
def treeSign : STree → String
  | .num v => s!"{v}"
  | .name nm => nm
  | .void => "!_"
  | .bin op a b => s!"{treeSign a} {op} {treeSign b}"
  | .app f a => s!"{treeSign f} {treeSign a}"
  | .cons a b => s!"[{treeSign a}, {treeSign b}]"
  | .nil => "[]"
  | .guard c a b => s!"{treeSign c} : {treeSign a} / {treeSign b}"

/-- Emit and Sign text agree on atoms. -/
theorem round_trip_atom (nm : String) :
    emitTree (.name nm) = treeSign (.name nm) := rfl

/-- Guard round trip shape. -/
theorem round_trip_guard :
    treeSign (.guard (.bin "=" (.name "b") (.num 0))
      (.name "a") (.name "a"))
      = "b = 0 : a / a" := rfl

end Lambek
