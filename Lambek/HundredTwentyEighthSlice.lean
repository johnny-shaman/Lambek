import Lambek.HundredTwentySeventhSlice

-- Lambek, hundred-twenty-eighth slice (2026-12-21)
-- Lambek transpiles the types too; the binary
-- should not carry them. If it did, every seat
-- would pay for its proof at run time: present
-- flags checked where proof already settled it,
-- type rows copied where the structure was
-- already in the text. That is the *.st
-- explosion wearing a binary coat. Erasure is
-- the point: proof in Lambek, nothing in the
-- binary, and the two agree because the proof
-- was about the erased thing.
namespace Lambek

/-- Cost of carrying a proof into the binary:
    one word per seat, paid forever. -/
def carriedCost (seats : Nat) : Nat := seats

/-- Cost after erasure. -/
def erasedCost (_seats : Nat) : Nat := 0

/-- Erasure never costs more, and carrying grows
    with every seat. -/
theorem erasure_is_free (seats : Nat) :
    erasedCost seats ≤ carriedCost seats := Nat.zero_le _

theorem carrying_grows (seats : Nat) :
    carriedCost seats < carriedCost (seats + 1) :=
  Nat.lt_succ_self seats

end Lambek
