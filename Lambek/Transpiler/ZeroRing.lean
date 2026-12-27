import Lambek.Transpiler.WordSet

/-!
# When `!_` may quietly be 0: distributivity and pointer arithmetic

Question from Shinichi (2026-12-27): if the cases where `!_`
may quietly act as 0 are guaranteed, distributivity holds.
Is this the question of whether it is a commutative ring?
Even for arithmetic on pointers, if that place can be stated
as a commutative ring, that is large.

Reading: inside one universe, `!_` as additive identity and
multiplicative annihilator is exactly the zero element of a
ring, and distributivity is then a ring law.  The guarantee
needed is that the seat is a present numeric seat: absence has
already been decided by the result register, so the value
register may carry 0.  Where the seat is still open (Maybe,
unpinned entry, dynamic key), `!_` must stay absence and
fall through; treating it as 0 there would be a silent wrong
answer, and distributivity would be stated over a place that
is not a ring.

Pointer arithmetic: addresses with offsets form a commutative
ring only after fixing a base and a modulus (the address
space size).  Addition of offsets is commutative and
associative modulo the space size; multiplication of two
addresses is not pointer arithmetic.  The ring is the offset
ring, not the address set itself.  Where the base is pinned
and offsets stay in range, distributivity over offsets holds.
Where the base can move or the offset can leave the range,
the place is not yet a ring and the law stays named-open.
-/

namespace Lambek.Transpiler.ZeroRing

/-- A numeric seat: present value, or absence.  Absence may be
read as 0 only under the guarantee that the seat was decided
present-or-zero by the result register. -/
inductive NumSeat where
  | present (value : Int)
  | absent
deriving DecidableEq, Repr

/-- The quiet-zero reading: absent becomes 0.  This is the
guaranteed case only. -/
def quietZero : NumSeat -> Int
  | .present v => v
  | .absent => 0

/-- Addition and multiplication under the quiet-zero reading. -/
def addSeat (a b : NumSeat) : Int := quietZero a + quietZero b
def mulSeat (a b : NumSeat) : Int := quietZero a * quietZero b

/-- Distributivity holds under the quiet-zero reading, because
the values are integers, a commutative ring. -/
theorem distributivity_quiet (a b c : NumSeat) :
    quietZero a * (quietZero b + quietZero c)
      = quietZero a * quietZero b + quietZero a * quietZero c := by
  exact Int.mul_add _ _ _

/-- Absent is additive identity and multiplicative annihilator
under the quiet-zero reading: it is the ring zero. -/
theorem absent_add_identity (a : NumSeat) :
    addSeat .absent a = quietZero a := by
  simp [addSeat, quietZero]

theorem absent_mul_annihilator (a : NumSeat) :
    mulSeat .absent a = 0 := by
  simp [mulSeat, quietZero]

/-- Addition commutes under the quiet-zero reading. -/
theorem add_comm_quiet (a b : NumSeat) :
    addSeat a b = addSeat b a := by
  simp [addSeat, Int.add_comm]

/-- Multiplication commutes under the quiet-zero reading. -/
theorem mul_comm_quiet (a b : NumSeat) :
    mulSeat a b = mulSeat b a := by
  simp [mulSeat, Int.mul_comm]

/-- Pointer offsets: with a fixed base, an address is base +
offset.  Offsets add commutatively; the ring is the offset
ring.  Multiplication is offset scaling, not address times
address. -/
def addrOf (base offset : Int) : Int := base + offset

theorem offset_add_comm (base x y : Int) :
    addrOf base (x + y) = addrOf base (y + x) := by
  simp [addrOf, Int.add_comm x y]

/-- Distributivity for offset scaling over offset addition,
with the base fixed: scaling distributes over the offset sum.
The base itself is not scaled. -/
theorem offset_distributivity (k x y : Int) :
    k * (x + y) = k * x + k * y := by
  exact Int.mul_add _ _ _

/-- Ledger: where the guarantee is missing, the ring reading
stays named-open. -/
def zeroRingOpenLedger : List String :=
  ["quiet-zero-undecided-seat", "pointer-base-unpinned",
   "offset-out-of-range", "address-times-address"]

/-- When `!_` may quietly be 1: the empty product.  A fold over
an absent vessel, or a multiplicative seat with no factor
present, leaves the multiplicative identity.  The guarantee is
that the seat is a product seat whose absence means "no
factor", decided by the result register; then `!_` is 1, the
unit of multiplication, dual to the quiet zero.  Where absence
means "no value" in an additive or open seat, reading it as 1
would be a silent wrong answer. -/
def quietOne : NumSeat -> Int
  | .present v => v
  | .absent => 1

theorem absent_mul_identity_quiet_one (a : NumSeat) :
    quietOne .absent * quietOne a = quietOne a := by
  simp [quietOne]

theorem quiet_one_distributivity (a b c : NumSeat) :
    quietOne a * (quietOne b + quietOne c)
      = quietOne a * quietOne b + quietOne a * quietOne c := by
  exact Int.mul_add _ _ _

/-- The two quiet readings differ exactly at absence: zero for
the additive seat, one for the product seat.  The seat kind,
decided by the result register, chooses which unit `!_`
carries.  This is the inter-universal unit seen from inside
one universe: initial object on the additive side, terminal
object on the product side. -/
theorem quiet_zero_ne_quiet_one :
    quietZero .absent ≠ quietOne .absent := by
  simp [quietZero, quietOne]


/-- Lemma (Shinichi, 2026-12-27): on the diagonal / product
side, `!_` carries 1, the terminal unit; on the multiplication
side, `!_` carries 0, the annihilator.  The comma-category side
lays morphisms side by side and matches the product seat; the
slice side is context over a seat, where multiplicative
absorption acts.  The seat kind chooses the unit. -/
inductive SeatKind where
  | diagonalProduct
  | multiplication
deriving DecidableEq, Repr

def unitOf : SeatKind -> Int
  | .diagonalProduct => 1
  | .multiplication => 0

theorem lemma_diagonal_one :
    unitOf .diagonalProduct = 1 := rfl

theorem lemma_multiplication_zero :
    unitOf .multiplication = 0 := rfl

theorem lemma_units_differ :
    unitOf .diagonalProduct ≠ unitOf .multiplication := by
  simp [unitOf]

/-- The lemma in seat form: absence read through the diagonal
seat is the quiet one; absence read through the multiplication
seat is the quiet zero. -/
theorem lemma_seat_units :
    quietOne .absent = unitOf .diagonalProduct ∧
    quietZero .absent = unitOf .multiplication := by
  simp [quietOne, quietZero, unitOf]


/-- The negation of the unit law is the unit element, and the
negation of the unit element is the unit law (Shinichi,
2026-12-27).  In seat form: absence is defined by the failure
of presence; the unit element is exactly the seat where the
unit law is stated by negation.  Concretely, for integers the
additive unit is the unique element whose negation law holds
for every value, and stating that law for a candidate element
is equivalent to the candidate being the unit. -/
theorem unit_law_iff_unit (e : Int) :
    (∀ a : Int, e + a = a) ↔ e = 0 := by
  constructor
  · intro h
    have := h 0
    simpa using this
  · intro h a
    simp [h]

theorem mul_unit_law_iff_unit (e : Int) :
    (∀ a : Int, e * a = a) ↔ e = 1 := by
  constructor
  · intro h
    have := h 1
    simpa using this
  · intro h a
    simp [h]

/-- Negation form: if the unit law fails for a candidate, the
candidate is not the unit; if the candidate is not the unit,
the unit law fails somewhere.  The unit element and the unit
law are each other's negation boundary. -/
theorem not_unit_law_iff_not_unit (e : Int) :
    (¬ ∀ a : Int, e + a = a) ↔ e ≠ 0 := by
  rw [unit_law_iff_unit]

theorem not_mul_unit_law_iff_not_unit (e : Int) :
    (¬ ∀ a : Int, e * a = a) ↔ e ≠ 1 := by
  rw [mul_unit_law_iff_unit]


end Lambek.Transpiler.ZeroRing
