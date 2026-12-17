import Lambek.SixthSlice

-- Lambek, seventh slice (2026-12-18)
-- Coproduct resolution as a small quantale. Contexts are ordered by
-- binding strength; function application is the weakest, inside the
-- coproduct. Resolution is the join (the stronger context wins), and
-- composing contexts is the tensor. In this smallest model the tensor
-- is the join itself, so distributivity — resolve-then-compose equals
-- compose-then-resolve — is a theorem, not a hope. A missing resolution
-- stage breaks exactly this law by choosing priorities locally.
namespace Lambek

/-- Binding contexts, weakest first. Application binds weakest, inside
    the coproduct; adjacency gathers before application fires. List
    operations (`push` / `unshift` / `concat`) live at the adjacency
    layer: one monoid, one tier. -/
inductive Context where
  | application : Context
  | adjacency : Context
  | range : Context
  | comparison : Context
  | addition : Context
  | get : Context
deriving DecidableEq

/-- Binding strength as a rank. -/
def Context.rank : Context → Nat
  | .application => 0
  | .adjacency => 1
  | .range => 2
  | .comparison => 3
  | .addition => 4
  | .get => 5

/-- Resolution: the stronger context wins. This is the join. -/
def resolve (a b : Context) : Context :=
  if a.rank ≤ b.rank then b else a

/-- Composing contexts: the tensor. In the smallest model, composing
    two contexts is resolved by the stronger of the two. -/
def tensor (a b : Context) : Context := resolve a b

/-- Application is the unit: composing with it changes nothing,
    because it is the weakest context there is. -/
theorem tensor_application_left (a : Context) :
    tensor Context.application a = a := by
  cases a <;> rfl

theorem tensor_application_right (a : Context) :
    tensor a Context.application = a := by
  cases a <;> rfl

/-- Resolution is commutative: the order contexts are presented in
    does not change the outcome. -/
theorem resolve_comm (a b : Context) :
    resolve a b = resolve b a := by
  cases a <;> cases b <;> rfl

/-- The quantale law: tensor distributes over join.
    Resolve-then-compose equals compose-then-resolve. This is the law
    a missing resolution stage breaks, site by site. -/
theorem tensor_distributes (a b c : Context) :
    tensor a (resolve b c) = resolve (tensor a b) (tensor a c) := by
  cases a <;> cases b <;> cases c <;> rfl

/-- Adjacency beats application: the coproduct gathers first,
    application fires last. `[+ 2,] !_ 7` gathers `!_ 7` into a
    sequence (void drops, leaving `[7]`) before the map applies. -/
theorem adjacency_beats_application :
    resolve Context.application Context.adjacency = Context.adjacency := rfl

#print axioms tensor_distributes
#print axioms tensor_application_left

end Lambek
