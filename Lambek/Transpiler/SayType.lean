import Lambek.Transpiler.HeapType

-- Say: destination wants a type.
-- Same as input domain: countable or continuous.
namespace Lambek.Transpiler

/-- Say domain: countable or continuous approximation. -/
inductive SayDomain where
  | countable : SayDomain
  | continuous : SayDomain

/-- Destination decides say domain. -/
def sayDomainOf (dest : String) : SayDomain :=
  if dest = "0u" then .countable else .continuous

/-- Countable destination. -/
theorem say_countable : sayDomainOf "0u" = .countable := rfl

/-- Continuous destination. -/
theorem say_continuous : sayDomainOf "num" = .continuous := rfl

end Lambek.Transpiler
