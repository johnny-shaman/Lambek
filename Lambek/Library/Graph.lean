import Lambek.SixtyNinthSlice

-- Lambek library 3: graphs (2026-12-18)
-- A graph is a gathering of arrows. Sign is at home here:
-- vertices are where arrows meet, paths are composition.
namespace Lambek

/-- An arrow between named vertices. -/
structure ArrowG where
  src : String
  dst : String
deriving DecidableEq, Repr

abbrev Graph := List ArrowG

/-- Outgoing arrows of a vertex. -/
def outOf (g : Graph) (v : String) : Graph :=
  g.filter (fun a => a.src = v)

/-- A path composes arrows head to tail. -/
def composes (a b : ArrowG) : Bool := a.dst = b.src

theorem path_composes :
    composes ⟨"a", "b"⟩ ⟨"b", "c"⟩ = true := rfl

theorem path_breaks :
    composes ⟨"a", "b"⟩ ⟨"x", "c"⟩ = false := by native_decide

/-- Reachability in one step is an arrow; absence is `!_`. -/
def step (g : Graph) (v : String) : List String :=
  (outOf g v).map ArrowG.dst

theorem step_example :
    step [⟨"a", "b"⟩, ⟨"a", "c"⟩, ⟨"b", "c"⟩] "a" = ["b", "c"]
    := by native_decide

theorem step_absent :
    step [⟨"a", "b"⟩] "z" = [] := by native_decide

#print axioms path_composes

end Lambek

-- Simple graph, kept simple: degree and two-step reachability.
namespace Lambek

/-- Out-degree of a vertex. -/
def outDegree (g : Graph) (v : String) : Nat := (outOf g v).length

theorem out_degree_example :
    outDegree [⟨"a", "b"⟩, ⟨"a", "c"⟩, ⟨"b", "c"⟩] "a" = 2 := rfl

/-- Two steps: follow arrows twice. -/
def step2 (g : Graph) (v : String) : List String :=
  (step g v).flatMap (step g)

theorem step2_example :
    step2 [⟨"a", "b"⟩, ⟨"b", "c"⟩, ⟨"a", "c"⟩] "a" = ["c"]
    := by native_decide

#print axioms out_degree_example

end Lambek
