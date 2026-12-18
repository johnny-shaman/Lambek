import Lambek.Library.Graph

-- Lambek library 5: knots (2026-12-18)
-- A knot is a graph that closes on itself, built by importing
-- the simple graph library: crossings where one strand passes
-- over another, on arrows from the graph. Reidemeister moves
-- are the rewrites that keep the knot.
namespace Lambek

/-- A crossing: which strand passes over, and its sign. -/
structure Crossing where
  over : String
  under : String
  sign : Int
deriving DecidableEq, Repr

abbrev KnotDiagram := List Crossing

/-- Writhe: the sum of crossing signs. -/
def writhe (k : KnotDiagram) : Int :=
  k.foldl (fun acc c => acc + c.sign) 0

/-- The trefoil: three crossings, all of one sign. -/
def trefoil : KnotDiagram :=
  [⟨"a", "b", 1⟩, ⟨"b", "c", 1⟩, ⟨"c", "a", 1⟩]

theorem trefoil_writhe : writhe trefoil = 3 := rfl

/-- The unknot has no crossings. -/
theorem unknot_writhe : writhe [] = 0 := rfl

/-- A Reidemeister I move adds a twist: writhe changes by the
    twist's sign, the knot does not. -/
theorem reidemeister_one :
    writhe (⟨"a", "a", 1⟩ :: trefoil) = writhe trefoil + 1 := rfl

/-- Mirror image flips every sign. -/
def mirror (k : KnotDiagram) : KnotDiagram :=
  k.map (fun c => ⟨c.over, c.under, -c.sign⟩)

theorem mirror_trefoil_writhe : writhe (mirror trefoil) = -3 := rfl

#print axioms trefoil_writhe
#print axioms mirror_trefoil_writhe

/-- The trefoil as a graph: strands a→b→c→a close on themselves. -/
def trefoilGraph : Graph :=
  [⟨"a", "b"⟩, ⟨"b", "c"⟩, ⟨"c", "a"⟩]

theorem trefoil_closes :
    step trefoilGraph "a" = ["b"]
      ∧ step trefoilGraph "c" = ["a"] := by
  constructor <;> native_decide

end Lambek
