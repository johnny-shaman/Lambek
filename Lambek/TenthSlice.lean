import Lambek.NinthSlice

-- Lambek, tenth slice (2026-12-18)
-- Diagram commutativity. The square:
--        succ
--     n -----> n+1
--     |         |
-- [+2]|         |[+2]
--     v         v
--    n+2 ----> n+3
--        succ
-- Two paths around it, same answer:
--   succ then [+ 2]  =  [+ 2] then succ
-- Because calling a name is the trivial rewrite to its contents, both
-- paths normalize to the same text; commutativity is checked by
-- reading, not by a separate diagram chase. This is why Sign should
-- be strong on commuting diagrams: a diagram is a set of paths, and
-- paths that read the same are the same proof.
namespace Lambek

/-- The square commutes on a present value. -/
theorem square_commutes_lit (n : Int) :
    evalArrow (Arrow.comp succ (Arrow.addN 2)) (lit n)
      = evalArrow (Arrow.comp (Arrow.addN 2) succ) (lit n) := by
  show lit (2 + (1 + n)) = lit (1 + (2 + n))
  congr 1
  exact Int.add_left_comm 2 1 n

/-- The square commutes on absence too: survival flows around both
    paths and arrives at the same place. -/
theorem square_commutes_void :
    evalArrow (Arrow.comp succ (Arrow.addN 2)) voidSign
      = evalArrow (Arrow.comp (Arrow.addN 2) succ) voidSign := rfl

#print axioms square_commutes_lit
#print axioms square_commutes_void

end Lambek
