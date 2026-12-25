import Lambek.Transpiler.Boundary

-- A function may return a scalar seat on one path and a
-- range seat on another. The caller does not branch on a
-- type tag and does not guess one return shape. It offers
-- both continuations, and the present registers select:
-- scalar value present for the integer seat, address
-- present for the string vessel seat. A mismatched seat
-- projection is absent, so the wrong continuation falls
-- through instead of reinterpreting the bits.
namespace Lambek.Transpiler

/-- The two return seats in the integer-or-string case.
    Character codes stand for the string's characters. -/
inductive ReturnSeat where
  | scalar (value : Int)
  | range (chars : List Nat)
deriving DecidableEq

/-- Value-register present: the scalar seat is occupied. -/
def scalarPresent : ReturnSeat → Bool
  | .scalar _ => true
  | .range _ => false

/-- Address-register present: the range seat is occupied. -/
def addressPresent : ReturnSeat → Bool
  | .scalar _ => false
  | .range _ => true

/-- Boundary length of the return seat. -/
def returnLength : ReturnSeat → Nat
  | .scalar _ => 1
  | .range chars => chars.length

/-- Result-register present for both return seats. -/
def returnPresent : ReturnSeat → Bool
  | .scalar _ => true
  | .range _ => true

/-- Boundary length and result present do not distinguish
    a scalar from a one-character string. The dispatch
    therefore cannot rest on length alone. -/
theorem boundary_length_one_ambiguous :
    returnLength (.scalar 42) = returnLength (.range [97])
      ∧ returnPresent (.scalar 42) = returnPresent (.range [97]) := by
  decide

/-- The scalar and address registers do distinguish them. -/
theorem scalar_address_registers_distinguish :
    scalarPresent (.scalar 42) ≠ scalarPresent (.range [97])
      ∧ addressPresent (.scalar 42) ≠ addressPresent (.range [97]) := by
  decide

/-- Exactly one of the two seat registers is present.
    The two continuations are exhaustive and disjoint,
    which is the seat form of the match the caller needs. -/
theorem return_seat_exhaustive_disjoint (r : ReturnSeat) :
    (scalarPresent r = true ∧ addressPresent r = false)
      ∨ (scalarPresent r = false ∧ addressPresent r = true) := by
  cases r <;> simp [scalarPresent, addressPresent]

/-- Dispatch by present registers, not by a type tag. -/
def dispatchReturn {α : Type} (r : ReturnSeat)
    (onScalar : Int → α) (onRange : List Nat → α) : α :=
  match r with
  | .scalar value => onScalar value
  | .range chars => onRange chars

/-- The scalar continuation is selected exactly on the
    scalar seat. -/
theorem dispatch_scalar {α : Type} (value : Int)
    (onScalar : Int → α) (onRange : List Nat → α) :
    dispatchReturn (.scalar value) onScalar onRange = onScalar value :=
  rfl

/-- The range continuation is selected exactly on the
    range seat. -/
theorem dispatch_range {α : Type} (chars : List Nat)
    (onScalar : Int → α) (onRange : List Nat → α) :
    dispatchReturn (.range chars) onScalar onRange = onRange chars :=
  rfl

/-- A scalar-seat projection of a range return is absent.
    In Sign surface form this is the arithmetic seat
    falling through as `!_`, not a reinterpretation of
    the string's address as an integer. -/
theorem scalar_projection_of_range_absent (chars : List Nat) :
    scalarPresent (.range chars) = false :=
  rfl

/-- A range-seat projection of a scalar return is absent.
    The integer is not read as an address range. -/
theorem address_projection_of_scalar_absent (value : Int) :
    addressPresent (.scalar value) = false :=
  rfl

/-- A general return seat. The caller may receive absence,
    a scalar, text, a vessel of seats, a product of factor
    seats, a struct of named field seats, an address, or
    a function seat. Vessels, products, and structs
    recurse, so nested polymorphic returns are the same
    dispatch at each seat. A struct's field names are
    identifier pairs carrying the field seats; the struct
    has no type name of its own. -/
inductive Seat where
  | void
  | scalar (value : Int)
  | text (chars : List Nat)
  | vessel (elements : List Seat)
  | product (factors : List Seat)
  | struct (fields : List (String × Seat))
  | address (place : Nat)
  | function (arity : Nat)

/-- The present pattern of a general seat, as the four
    registers value, address, length, and result. Length
    is carried as a number, the other three as presence. -/
structure SeatRegisters where
  valuePresent : Bool
  addressPresent : Bool
  length : Nat
  resultPresent : Bool
deriving DecidableEq

/-- Registers of a general seat. Absence has no result.
    A scalar has value without address. Text, vessels,
    products, and structs have address and length. An address or
    function seat has address without a vessel length. -/
def seatRegisters : Seat → SeatRegisters
  | .void => ⟨false, false, 0, false⟩
  | .scalar _ => ⟨true, false, 1, true⟩
  | .text chars => ⟨false, true, chars.length, true⟩
  | .vessel elements => ⟨false, true, elements.length, true⟩
  | .product factors => ⟨false, true, factors.length, true⟩
  | .struct fields => ⟨false, true, fields.length, true⟩
  | .address _ => ⟨false, true, 1, true⟩
  | .function _ => ⟨false, true, 1, true⟩

/-- Dispatch a general seat to one continuation per seat
    form. The result type is polymorphic: the same seat
    dispatch serves every caller continuation type. -/
def dispatchSeat {α : Type} (s : Seat)
    (onVoid : α)
    (onScalar : Int → α)
    (onText : List Nat → α)
    (onVessel : List Seat → α)
    (onProduct : List Seat → α)
    (onStruct : List (String × Seat) → α)
    (onAddress : Nat → α)
    (onFunction : Nat → α) : α :=
  match s with
  | .void => onVoid
  | .scalar value => onScalar value
  | .text chars => onText chars
  | .vessel elements => onVessel elements
  | .product factors => onProduct factors
  | .struct fields => onStruct fields
  | .address place => onAddress place
  | .function arity => onFunction arity

/-- Every general seat selects exactly its own
    continuation. This is exhaustiveness and disjointness
    for the finite seat forms, stated without inspecting
    the contents beyond the seat. -/
theorem dispatchSeat_cases {α : Type} (s : Seat)
    (onVoid : α)
    (onScalar : Int → α)
    (onText : List Nat → α)
    (onVessel : List Seat → α)
    (onProduct : List Seat → α)
    (onStruct : List (String × Seat) → α)
    (onAddress : Nat → α)
    (onFunction : Nat → α) :
    (∃ value, s = .scalar value
        ∧ dispatchSeat s onVoid onScalar onText onVessel
            onProduct onStruct onAddress onFunction = onScalar value)
      ∨ (∃ chars, s = .text chars
        ∧ dispatchSeat s onVoid onScalar onText onVessel
            onProduct onStruct onAddress onFunction = onText chars)
      ∨ (∃ elements, s = .vessel elements
        ∧ dispatchSeat s onVoid onScalar onText onVessel
            onProduct onStruct onAddress onFunction = onVessel elements)
      ∨ (∃ factors, s = .product factors
        ∧ dispatchSeat s onVoid onScalar onText onVessel
            onProduct onStruct onAddress onFunction = onProduct factors)
      ∨ (∃ fields, s = .struct fields
        ∧ dispatchSeat s onVoid onScalar onText onVessel
            onProduct onStruct onAddress onFunction = onStruct fields)
      ∨ (∃ place, s = .address place
        ∧ dispatchSeat s onVoid onScalar onText onVessel
            onProduct onStruct onAddress onFunction = onAddress place)
      ∨ (∃ arity, s = .function arity
        ∧ dispatchSeat s onVoid onScalar onText onVessel
            onProduct onStruct onAddress onFunction = onFunction arity)
      ∨ (s = .void
        ∧ dispatchSeat s onVoid onScalar onText onVessel
            onProduct onStruct onAddress onFunction = onVoid) := by
  cases s with
  | void =>
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))))
  | scalar value => exact Or.inl ⟨value, rfl, rfl⟩
  | text chars => exact Or.inr (Or.inl ⟨chars, rfl, rfl⟩)
  | vessel elements => exact Or.inr (Or.inr (Or.inl ⟨elements, rfl, rfl⟩))
  | product factors =>
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨factors, rfl, rfl⟩)))
  | struct fields =>
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨fields, rfl, rfl⟩))))
  | address place =>
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨place, rfl, rfl⟩)))))
  | function arity =>
      exact Or.inr
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨arity, rfl, rfl⟩))))))

/-- Dispatch is natural in the caller's result type.
    Post-composing every continuation with the same map
    is the same as mapping after dispatch. The seat
    choice does not depend on the result type, which is
    the polymorphic part of the proof. -/
theorem dispatchSeat_natural {α β : Type} (g : α → β) (s : Seat)
    (onVoid : α)
    (onScalar : Int → α)
    (onText : List Nat → α)
    (onVessel : List Seat → α)
    (onProduct : List Seat → α)
    (onStruct : List (String × Seat) → α)
    (onAddress : Nat → α)
    (onFunction : Nat → α) :
    g (dispatchSeat s onVoid onScalar onText onVessel
        onProduct onStruct onAddress onFunction)
      = dispatchSeat s (g onVoid) (g ∘ onScalar) (g ∘ onText)
          (g ∘ onVessel) (g ∘ onProduct) (g ∘ onStruct)
          (g ∘ onAddress) (g ∘ onFunction) := by
  cases s <;> rfl

/-- Absence is the only seat with no result register.
    Every present seat, whatever its form, has a result. -/
theorem result_absent_iff_void (s : Seat) :
    (seatRegisters s).resultPresent = false ↔ s = .void := by
  cases s <;> simp [seatRegisters]

/-- A scalar seat is the only seat with value present
    and address absent. Text and vessels do not enter
    the scalar continuation by length coincidence. -/
theorem scalar_registers_iff (s : Seat) :
    ((seatRegisters s).valuePresent = true
        ∧ (seatRegisters s).addressPresent = false)
      ↔ ∃ value, s = .scalar value := by
  cases s <;> simp [seatRegisters]

/-- Nested seats dispatch recursively: a vessel whose
    elements are themselves polymorphic seats is handled
    by mapping the same dispatch over the elements. The
    outer seat choice and each inner seat choice are
    independent present decisions. -/
def dispatchVessel {α : Type} (elements : List Seat)
    (onVoid : α)
    (onScalar : Int → α)
    (onText : List Nat → α)
    (onVessel : List Seat → α)
    (onProduct : List Seat → α)
    (onStruct : List (String × Seat) → α)
    (onAddress : Nat → α)
    (onFunction : Nat → α) : List α :=
  elements.map fun s =>
    dispatchSeat s onVoid onScalar onText onVessel
      onProduct onStruct onAddress onFunction

/-- The nested dispatch has one result per element seat,
    whatever forms the elements take. -/
theorem dispatchVessel_length {α : Type} (elements : List Seat)
    (onVoid : α)
    (onScalar : Int → α)
    (onText : List Nat → α)
    (onVessel : List Seat → α)
    (onProduct : List Seat → α)
    (onStruct : List (String × Seat) → α)
    (onAddress : Nat → α)
    (onFunction : Nat → α) :
    (dispatchVessel elements onVoid onScalar onText onVessel
      onProduct onStruct onAddress onFunction).length = elements.length := by
  simp [dispatchVessel]

/-- Field projection of a struct seat by key name. The
    first field with the key wins. A missing key is
    absent, which is the `!_` fallthrough of a name get,
    not a reinterpretation of another field. -/
def lookupField : List (String × Seat) → String → Option Seat
  | [], _ => none
  | (name, seat) :: rest, key =>
      if name = key then some seat else lookupField rest key

/-- A field present in the struct projects to its seat. -/
theorem lookupField_present (key : String) (seat : Seat)
    (rest : List (String × Seat)) :
    lookupField ((key, seat) :: rest) key = some seat := by
  simp [lookupField]

/-- A key absent from every field projects to absence.
    The caller falls through to the next continuation
    instead of reading a neighbouring field. -/
theorem lookupField_absent (fields : List (String × Seat))
    (key : String)
    (h : ∀ name seat, (name, seat) ∈ fields → name ≠ key) :
    lookupField fields key = none := by
  induction fields with
  | nil => rfl
  | cons head rest ih =>
      obtain ⟨name, seat⟩ := head
      simp only [lookupField]
      rw [if_neg (h name seat (by simp))]
      exact ih (fun n s hm => h n s (by simp [hm]))

/-- Struct dispatch selects the struct continuation, and
    field seats inside it dispatch by the same seat
    rules. The struct form is part of the polymorphic
    return, not a separate mechanism. -/
theorem dispatch_struct {α : Type}
    (fields : List (String × Seat))
    (onVoid : α)
    (onScalar : Int → α)
    (onText : List Nat → α)
    (onVessel : List Seat → α)
    (onProduct : List Seat → α)
    (onStruct : List (String × Seat) → α)
    (onAddress : Nat → α)
    (onFunction : Nat → α) :
    dispatchSeat (.struct fields) onVoid onScalar onText
        onVessel onProduct onStruct onAddress onFunction
      = onStruct fields :=
  rfl

/-- Adjacency of two address seats. An address is a
    single seat pointing at a range; it is not itself
    the range. Two adjacent addresses therefore form a
    vessel of two address elements. They do not melt
    into the concatenation of the ranges they point at. -/
def addressAdjacency (a b : Nat) : Seat :=
  .vessel [.address a, .address b]

/-- The address vessel has length two, whatever lengths
    the pointed-at ranges have. Adjacency concatenation
    applies to range seats, and an address seat becomes
    a range seat only by passing through the sequence
    seat, written `[~a]` in Sign surface form. -/
theorem addressAdjacency_length (a b : Nat) :
    (seatRegisters (addressAdjacency a b)).length = 2 :=
  rfl

/-- Passing an address through the sequence seat gives
    the range seat of its elements. Only then does
    adjacency concatenate elementwise. -/
def rangeSeatOf (elements : List Seat) : Seat :=
  .vessel elements

/-- Adjacency of two range seats concatenates their
    elements, and lengths add. This is the melting that
    address seats do not do on their own. -/
theorem rangeSeat_adjacency_length
    (xs ys : List Seat) :
    (seatRegisters (.vessel (xs ++ ys))).length
      = xs.length + ys.length := by
  simp [seatRegisters]

/-- The distinction in one statement: address adjacency
    keeps two address elements, while range adjacency
    adds element lengths. A get or address seat must
    pass through the sequence seat before it can take
    part in adjacency concatenation as a range. -/
theorem address_not_range_adjacency
    (a b : Nat) (xs ys : List Seat) :
    (seatRegisters (addressAdjacency a b)).length = 2
      ∧ (seatRegisters (.vessel (xs ++ ys))).length
          = xs.length + ys.length :=
  ⟨addressAdjacency_length a b, rangeSeat_adjacency_length xs ys⟩

/-- Get by index from a seat. Only a vessel or text seat
    has elements to get; every other seat shape projects
    absent, so the continuation falls through instead of
    reinterpreting the seat's bits as elements. -/
def getIndex : Seat → Nat → Option Seat
  | .vessel elements, i => elements[i]?
  | .text chars, i => chars[i]?.map (fun c => .scalar (Int.ofNat c))
  | _, _ => none

/-- Get from a scalar seat is absent: a scalar has no
    elements, and its value is not an element list. -/
theorem getIndex_scalar_absent (v : Int) (i : Nat) :
    getIndex (.scalar v) i = none :=
  rfl

/-- Get from an absent seat is absent. -/
theorem getIndex_void_absent (i : Nat) :
    getIndex .void i = none :=
  rfl

/-- Get from an address seat is absent until the address
    passes through the sequence seat: the address points
    at a range, it is not the range. -/
theorem getIndex_address_absent (a i : Nat) :
    getIndex (.address a) i = none :=
  rfl

/-- Get past the end of a vessel is absent, not a
    wrapped or clamped element. -/
theorem getIndex_vessel_past_end
    (elements : List Seat) (i : Nat)
    (h : elements.length ≤ i) :
    getIndex (.vessel elements) i = none := by
  simp [getIndex, List.getElem?_eq_none h]

end Lambek.Transpiler
