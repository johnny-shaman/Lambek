import Lambek.Transpiler.ReturnDispatch

-- SNIR is the postfix side: a word sequence whose seat
-- effect is execution. The tree is the prefix side: the
-- proposition and the folding boundary. This file puts
-- the two together. Each word carries its seat effect,
-- compiling a tree to words preserves the seat, and
-- executing the words agrees with evaluating the tree.
namespace Lambek.Transpiler

/-- Scalar arithmetic with survival: a present operand
    survives an absent one, and two absent operands stay
    absent. A non-scalar seat projects absent. -/
def seatAdd : Seat → Seat → Seat
  | .scalar a, .scalar b => .scalar (a + b)
  | .scalar a, .void => .scalar a
  | .void, .scalar b => .scalar b
  | _, _ => .void

/-- Adjacency concatenation of two seats as vessels.
    A scalar becomes a singleton vessel; absence drops. -/
def seatConcat : Seat → Seat → Seat
  | .vessel xs, .vessel ys => .vessel (xs ++ ys)
  | .vessel xs, .scalar b => .vessel (xs ++ [.scalar b])
  | .scalar a, .vessel ys => .vessel (.scalar a :: ys)
  | .scalar a, .scalar b => .vessel [.scalar a, .scalar b]
  | .void, y => y
  | x, .void => x
  | _, _ => .void

/-- Evaluate a tree to a seat. Names read the
    environment; an unknown name is absent. A guard
    selects its branch when the condition seat is
    present and falls through when it is absent. -/
def evalSeat (env : String → Seat) : STree → Seat
  | .num n => .scalar n
  | .name x => env x
  | .void => .void
  | .nil => .vessel []
  | .bin "+" a b => seatAdd (evalSeat env a) (evalSeat env b)
  | .bin _ _ _ => .void
  | .app f x =>
      match evalSeat env f, evalSeat env x with
      | .function _, arg => arg
      | _, _ => .void
  | .cons a b => seatConcat (evalSeat env a) (evalSeat env b)
  | .guard c a b =>
      match evalSeat env c with
      | .void => evalSeat env b
      | _ => evalSeat env a

/-- A SNIR word. Each word's seat effect is its stack
    discipline: how many seats it takes and what seat
    it leaves. -/
inductive Word where
  | push (seat : Seat)
  | add
  | concat
  | select
  | apply
  | foldAdd

/-- The seat effect of a word, as seats taken and the
    seat left. This is the pin: an asserted word's
    effect is known before it runs. -/
def wordEffect : Word → Nat × Nat
  | .push _ => (0, 1)
  | .add => (2, 1)
  | .concat => (2, 1)
  | .select => (3, 1)
  | .apply => (2, 1)
  | .foldAdd => (1, 1)

/-- Execute one word on a seat stack. A word whose
    seats are not there leaves absence, never a
    reinterpreted seat. -/
def execWord : Word → List Seat → List Seat
  | .push seat, stack => seat :: stack
  | .add, b :: a :: stack => seatAdd a b :: stack
  | .concat, b :: a :: stack => seatConcat a b :: stack
  | .select, b :: a :: c :: stack =>
      (match c with
       | .void => b
       | _ => a) :: stack
  | .apply, x :: f :: stack =>
      (match f with
       | .function _ => x
       | _ => .void) :: stack
  | .foldAdd, .vessel elements :: stack =>
      elements.foldl seatAdd .void :: stack
  | _, stack => .void :: stack

/-- Execute a word sequence, left to right. -/
def execWords : List Word → List Seat → List Seat
  | [], stack => stack
  | w :: ws, stack => execWords ws (execWord w stack)

/-- Executing concatenated word sequences is executing
    them in order. This is the folding boundary: a
    compiled subtree is a word block whose effect
    composes. -/
theorem execWords_append (ws vs : List Word)
    (stack : List Seat) :
    execWords (ws ++ vs) stack
      = execWords vs (execWords ws stack) := by
  induction ws generalizing stack with
  | nil => rfl
  | cons w ws ih => exact ih (execWord w stack)

/-- Compile a tree to postfix words. The tree shape
    decides the word order; names compile to the seat
    the environment gives them, which is where an
    unasserted name stays open. -/
def compileWords (env : String → Seat) : STree → List Word
  | .num n => [.push (.scalar n)]
  | .name x => [.push (env x)]
  | .void => [.push .void]
  | .nil => [.push (.vessel [])]
  | .bin "+" a b =>
      compileWords env a ++ compileWords env b ++ [.add]
  | .bin _ _ _ => [.push .void]
  | .app f x =>
      compileWords env f ++ compileWords env x ++ [.apply]
  | .cons a b =>
      compileWords env a ++ compileWords env b ++ [.concat]
  | .guard c a b =>
      compileWords env c ++ compileWords env a
        ++ compileWords env b ++ [.select]

/-- The central proposition: executing the compiled
    words leaves exactly the seat the tree evaluates
    to, on top of the untouched stack. Prefix and
    postfix agree seat for seat. -/
theorem compile_exec (env : String → Seat) (t : STree)
    (stack : List Seat) :
    execWords (compileWords env t) stack
      = evalSeat env t :: stack := by
  induction t generalizing stack with
  | num n => rfl
  | name x => rfl
  | void => rfl
  | nil => rfl
  | bin op a b iha ihb =>
      by_cases h : op = "+"
      · subst h
        simp only [compileWords, evalSeat]
        rw [execWords_append, execWords_append, iha, ihb]
        rfl
      · simp only [compileWords, evalSeat, h, ↓reduceDIte]
        rfl
  | app f x ihf ihx =>
      simp only [compileWords, evalSeat]
      rw [execWords_append, execWords_append, ihf, ihx]
      cases evalSeat env f <;> cases evalSeat env x <;> rfl
  | cons a b iha ihb =>
      simp only [compileWords, evalSeat]
      rw [execWords_append, execWords_append, iha, ihb]
      rfl
  | guard c a b ihc iha ihb =>
      simp only [compileWords, evalSeat]
      rw [execWords_append, execWords_append,
        execWords_append, ihc, iha, ihb]
      cases evalSeat env c <;> rfl

/-- Seat preservation stated at the registers: the
    compiled words leave a seat whose value, address,
    length, and result registers are the tree's. -/
theorem compile_preserves_registers
    (env : String → Seat) (t : STree) :
    (execWords (compileWords env t) []).map seatRegisters
      = [seatRegisters (evalSeat env t)] := by
  rw [compile_exec]
  rfl

/-- A certified SNIR block: the tree, its words, and
    the proof that executing the words agrees with the
    tree. This is the postfix companion of the
    Certified gate on the prefix side. -/
structure CertifiedSnir (env : String → Seat) where
  tree : STree
  words : List Word
  words_eq : words = compileWords env tree
  agrees : ∀ stack,
    execWords words stack = evalSeat env tree :: stack

/-- Every tree certifies its compiled words. What does
    not certify is not the compilation but the seats
    the environment supplies for names: an unasserted
    name's seat is the open part, named in the ledger
    as return-shape-open and struct-key-dynamic. -/
def certifySnir (env : String → Seat) (t : STree) :
    CertifiedSnir env where
  tree := t
  words := compileWords env t
  words_eq := rfl
  agrees := fun stack => compile_exec env t stack

/-- The operator and the fold are different words with
    different seats. `+` takes two scalar seats and
    leaves one; `[+]` takes one vessel seat, however
    long, and leaves one scalar seat. Ordinary Forth
    cannot write the second, because its stack has no
    vessel seat to fold over. -/
theorem add_foldAdd_seats_differ :
    wordEffect .add ≠ wordEffect .foldAdd := by
  decide

/-- The distinction in execution: five pushed scalars
    and `+` leave the first three untouched, while the
    same five as one vessel and `[+]` fold to the sum. -/
theorem operator_vs_fold :
    execWords [.push (.scalar 1), .push (.scalar 2),
        .push (.scalar 3), .push (.scalar 4),
        .push (.scalar 5), .add] []
      = [.scalar 9, .scalar 3, .scalar 2, .scalar 1]
    ∧ execWords [.push (.vessel [.scalar 1, .scalar 2,
        .scalar 3, .scalar 4, .scalar 5]), .foldAdd] []
      = [.scalar 15] := by
  constructor <;> rfl

/-- Folding an empty vessel is absence, and absent
    elements drop out of the fold: survival inside the
    fold is the same law as survival at the operator. -/
theorem foldAdd_empty_absent :
    execWords [.push (.vessel []), .foldAdd] []
      = [.void] :=
  rfl

/-- Evasion tests, after the Systrum procedure: freeze
    the proposition, then try to slip a wrong word
    sequence past it. A sequence that satisfies the
    proposition's conclusion for a tree it does not
    compile is a flaw in the proposition, not in the
    implementation. Each evasion below must fail: the
    shifted-seat sequence, the present-dropped
    sequence, the swapped-branch sequence, and the
    fold-for-operator sequence do not leave the seat
    the tree evaluates to. -/
theorem evasion_shifted_seat_fails :
    execWords [.push (.scalar 2), .push (.scalar 1),
        .concat] []
      ≠ [evalSeat (fun _ => .void)
          (.cons (.num 1) (.num 2))] := by
  intro h; cases h

theorem evasion_present_dropped_fails :
    execWords [.push .void, .push (.scalar 2), .add] []
      ≠ [evalSeat (fun _ => .void)
          (.bin "+" (.num 1) (.num 2))] := by
  intro h; cases h

theorem evasion_swapped_branch_fails :
    execWords [.push (.scalar 1), .push (.scalar 20),
        .push (.scalar 10), .select] []
      ≠ [evalSeat (fun _ => .void)
          (.guard (.num 1) (.num 10) (.num 20))] := by
  intro h; cases h

theorem evasion_fold_for_operator_fails :
    execWords [.push (.vessel [.scalar 1, .scalar 2]),
        .foldAdd] []
      ≠ [evalSeat (fun _ => .void)
          (.cons (.num 1) (.num 2))] := by
  intro h; cases h

/-- Branch void does not fall through. When the
    condition seat is present, the selected branch is
    the result even when its value is absent: a
    selected branch answering `!_` is a settled
    result, not an unselected branch. Falling through
    belongs to the condition being absent, and the
    two must not be merged, or an error such as a
    division by zero silently becomes the next
    branch's value. The witness of selection and the
    present of the result are separate seat effects. -/
theorem branch_void_no_fallthrough
    (env : String → Seat) (c a b : STree)
    (hc : evalSeat env c ≠ .void)
    (ha : evalSeat env a = .void) :
    evalSeat env (.guard c a b) = .void := by
  simp only [evalSeat]
  cases h : evalSeat env c <;> simp_all

/-- The concrete pin: a present condition selecting
    an absent branch answers absence, never the
    fallthrough value. -/
theorem branch_void_pin :
    evalSeat (fun _ => .void)
        (.guard (.num 1) .void (.num 7))
      = .void :=
  rfl

/-- Evasion: a word sequence that falls through from
    a selected absent branch to the next value does
    not satisfy the proposition for the guard tree. -/
theorem evasion_branch_void_fallthrough_fails :
    execWords [.push (.scalar 7)] []
      ≠ [evalSeat (fun _ => .void)
          (.guard (.num 1) .void (.num 7))] := by
  intro h; cases h

/-- Comparison in variable terms: for every pair, a
    holding comparison answers the right operand and
    a failing one answers absence. Concrete pins by
    `rfl` do not state this; the variable form is the
    proposition. -/
theorem ltSign_variable (a b : Int) :
    (a < b → ltSign a b = Value.val b)
      ∧ (¬ a < b → ltSign a b = Value.void) := by
  constructor
  · intro h; simp [ltSign, h]
  · intro h; simp [ltSign, h]

/-- The open remainder, named, after evasion testing.
    Compilation and execution agree for every tree,
    and the evasion sequences above do not slip past
    the proposition; what remains open is which seat
    an unasserted name or a dynamic key supplies at
    run time, and whether the word set covers the
    real SNIR vocabulary. -/
def snirOpenLedger : List String :=
  ["return-shape-open", "struct-key-dynamic",
   "snir-word-set-complete"]

end Lambek.Transpiler
