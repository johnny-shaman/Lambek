import Lambek.Transpiler.HigherType

-- Input domain: the operator after the input decides.
-- Char operator handles 0u..., numeric handles numbers.
namespace Lambek.Transpiler

/-- Domain from following operator. -/
inductive Domain where
  | charDomain : Domain
  | numericDomain : Domain

/-- Operator decides domain. -/
def domainOf (op : String) : Domain :=
  if op = "0u" then .charDomain else .numericDomain

/-- Char operator gives char domain. -/
theorem char_domain : domainOf "0u" = .charDomain := rfl

/-- Numeric operator gives numeric domain. -/
theorem numeric_domain : domainOf "+" = .numericDomain := rfl

end Lambek.Transpiler
