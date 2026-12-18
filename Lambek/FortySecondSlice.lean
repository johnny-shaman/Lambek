import Lambek.FortyFirstSlice

-- Lambek, forty-second slice (2026-12-18)
-- Toward the full grammar: the remaining operator tiers.
-- Addition 14, multiplication 15, power 16, get 18 — each tier
-- binds tighter than the one below, application weakest of all.
-- Attached negatives: `-3` is a negative literal, `-x` negation,
-- binary `-` takes spaces on both sides.
namespace Lambek

/-- Tier order, weakest to tightest, as data. -/
def tierOf : String → Nat
  | "apply" => 10
  | "adjacency" => 11
  | "range" => 12
  | "compare" => 13
  | "add" => 14
  | "mul" => 15
  | "pow" => 16
  | "get" => 18
  | _ => 0

theorem tiers_ordered :
    tierOf "apply" < tierOf "adjacency"
      ∧ tierOf "adjacency" < tierOf "range"
      ∧ tierOf "range" < tierOf "compare"
      ∧ tierOf "compare" < tierOf "add"
      ∧ tierOf "add" < tierOf "mul"
      ∧ tierOf "mul" < tierOf "pow"
      ∧ tierOf "pow" < tierOf "get" := by decide

/-- Attached negative literal reads as one number. -/
theorem negative_literal :
    tokenize 100 "-3".toList = [Tok.num (-3)] := by native_decide

theorem binary_minus :
    tokenize 100 "5 - 3".toList
      = [Tok.num 5, Tok.minus, Tok.num 3] := by native_decide

#print axioms tiers_ordered

end Lambek
