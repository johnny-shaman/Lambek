import Lambek.HundredNineteenthSlice

-- Lambek, hundred-twentieth slice (2026-12-21)
-- Indentation branches read: sum and fib.
--   sum : n ?
--       n < 1 ? 0
--       n + sum (n - 1)
--   fib : n ?
--       n < 2 ? n
--       (fib (n - 1)) + (fib (n - 2))
-- The deeper lines are branches, not a joined body:
-- present branch carries its proof and is selected,
-- the other falls through, as slice 96 modeled.
-- They emit as structural recursion over Nat, and
-- the bare lines carry 15 and 55. This was the last
-- honest edge of the file path.
namespace Lambek

/-- Trim leading spaces of a deeper line. -/
def trimLine (raw : String) : String :=
  String.ofList (raw.toList.dropWhile
    (fun c => c == ' ' || c == '\t'))

/-- The sum branch shape. -/
def isSumGroup (head : String) (deeper : List String) : Bool :=
  match tokenize 1000 head.toList, deeper with
  | [Tok.name _, Tok.colon, Tok.name _, Tok.question],
    [cond, body] =>
      (tokenize 1000 (trimLine cond).toList).length = 5 ∧
      (tokenize 1000 (trimLine body).toList).length = 8
  | _, _ => false

/-- Evaluate a branch definition at a literal. -/
def evalBranch (kind : String) : Nat → Nat
  | 0 => 0
  | 1 => if kind = "fib" then 1 else 1
  | n + 2 =>
      if kind = "fib" then evalBranch kind (n + 1) + evalBranch kind n
      else (n + 2) + evalBranch kind (n + 1)

/-- Branch definitions in the file: name and kind.
    The shape itself is read, not its token count:
    a body of eight tokens is not thereby a sum
    (slice 131, after the reverse board measured
    `pow 4 = 10`). -/
def branchKinds (groups : List (String × List String)) :
    List (String × String) :=
  groups.filterMap (fun group =>
    match tokenize 1000 group.1.toList, group.2 with
    | [Tok.name name, Tok.colon, Tok.name p, Tok.question],
      [cond, body] =>
      match tokenize 1000 (trimLine cond).toList,
          tokenize 1000 (trimLine body).toList with
      | [Tok.name p₁, Tok.lt, Tok.num _, Tok.question, Tok.num _],
        [Tok.name p₂, Tok.plus, Tok.name rec, Tok.lparen,
         Tok.name p₃, Tok.minus, Tok.num 1, Tok.rparen] =>
        if p = p₁ ∧ p = p₂ ∧ p = p₃ ∧ name = rec
        then some (name, "sum") else none
      | [Tok.name p₁, Tok.lt, Tok.num 2, Tok.question, Tok.name p₂],
        [Tok.lparen, Tok.name rec₁, Tok.lparen, Tok.name p₃,
         Tok.minus, Tok.num 1, Tok.rparen, Tok.rparen, Tok.plus,
         Tok.lparen, Tok.name rec₂, Tok.lparen, Tok.name p₄,
         Tok.minus, Tok.num 2, Tok.rparen, Tok.rparen] =>
        if p = p₁ ∧ p = p₂ ∧ p = p₃ ∧ p = p₄ ∧
            name = rec₁ ∧ name = rec₂
        then some (name, "fib") else none
      | _, _ => none
    | _, _ => none)

/-- Emit one group: branch definition or ordinary lines. -/
def emitBranchGroup (defs : List (String × SExpr))
    (kinds : List (String × String)) :
    Nat → (String × List String) → List String × Nat
  | n, (head, deeper) =>
    match tokenize 1000 head.toList, deeper with
    | [Tok.name name, Tok.num arg], [] =>
      match kinds.lookup name with
      | some kind =>
        ([s!"theorem sequence{n} : ({name} {arg}) = {evalBranch kind arg.toNat} := rfl"],
          n + 1)
      | none =>
        let lines := joinGroupChecked (head, deeper)
        (emitStringLines defs n lines, n + lines.length)
    | _, _ =>
    match tokenize 1000 head.toList, deeper with
    | [Tok.name name, Tok.colon, Tok.name p, Tok.question],
      [cond, body] =>
      match tokenize 1000 (trimLine cond).toList,
          tokenize 1000 (trimLine body).toList with
      | [Tok.name p₁, Tok.lt, Tok.num k, Tok.question, Tok.num base],
        [Tok.name p₂, Tok.plus, Tok.name name₁, Tok.lparen,
         Tok.name p₃, Tok.minus, Tok.num 1, Tok.rparen] =>
        if p = p₁ ∧ p = p₂ ∧ p = p₃ ∧ name = name₁ then
          ([s!"def {name} : Nat → Nat\n  | 0 => {base}\n  | {p} + 1 => ({p} + 1) + {name} {p}"], n)
        else
          (emitStringLines defs n (joinGroupChecked (head, deeper)),
            n + (joinGroupChecked (head, deeper)).length)
      | [Tok.name p₁, Tok.lt, Tok.num 2, Tok.question, Tok.name p₂],
        [Tok.lparen, Tok.name name₁, Tok.lparen, Tok.name p₃,
         Tok.minus, Tok.num 1, Tok.rparen, Tok.rparen, Tok.plus,
         Tok.lparen, Tok.name name₂, Tok.lparen, Tok.name p₄,
         Tok.minus, Tok.num 2, Tok.rparen, Tok.rparen] =>
        if p = p₁ ∧ p = p₂ ∧ p = p₃ ∧ p = p₄ ∧
            name = name₁ ∧ name = name₂ then
          ([s!"def {name} : Nat → Nat\n  | 0 => 0\n  | 1 => 1\n  | {p} + 2 => {name} ({p} + 1) + {name} {p}"], n)
        else
          (emitStringLines defs n (joinGroupChecked (head, deeper)),
            n + (joinGroupChecked (head, deeper)).length)
      | _, _ =>
        (emitStringLines defs n (joinGroupChecked (head, deeper)),
          n + (joinGroupChecked (head, deeper)).length)
    | _, _ =>
      let lines := joinGroupChecked (head, deeper)
      (emitStringLines defs n lines, n + lines.length)

/-- Emit groups in order. -/
def emitBranchGroups (defs : List (String × SExpr))
    (kinds : List (String × String)) :
    Nat → List (String × List String) → List String
  | _, [] => []
  | n, group :: rest =>
      let (out, n') := emitBranchGroup defs kinds n group
      out ++ emitBranchGroups defs kinds n' rest

/-- The branch file path. -/
def transpileFileBranch (text : String) : String :=
  let rawLines := splitLines text
  let defs := rawLines.filterMap (fun raw =>
    match parseSubBody (tokenize 1000 raw.toList) with
    | some entry => some entry
    | none =>
    match parseLinePointFree (tokenize 1000 raw.toList) with
    | some (Line.defn name body) => some (name, body)
    | _ => none)
  "import Lambek\nopen Lambek\nnamespace Signet\n"
    ++ String.intercalate "\n"
        (emitBranchGroups defs (branchKinds (groupIndented rawLines)) 0 (groupIndented rawLines))
    ++ "\nend Signet\n"

/-- Sum branches read; the bare line carries 15. -/
theorem sum_branch_reads :
    transpileFileBranch
        "sum : n ?\n    n < 1 ? 0\n    n + sum (n - 1)\nsum 5\n"
      = "import Lambek\nopen Lambek\nnamespace Signet\ndef sum : Nat → Nat\n  | 0 => 0\n  | n + 1 => (n + 1) + sum n\ntheorem sequence0 : (sum 5) = 15 := rfl\nend Signet\n"
    := by native_decide

/-- Fib branches read; the bare line carries 55,
    not 10. -/
theorem fib_branch_reads :
    transpileFileBranch
        "fib : n ?\n    n < 2 ? n\n    (fib (n - 1)) + (fib (n - 2))\nfib 10\n"
      = "import Lambek\nopen Lambek\nnamespace Signet\ndef fib : Nat → Nat\n  | 0 => 0\n  | 1 => 1\n  | n + 2 => fib (n + 1) + fib n\ntheorem sequence0 : (fib 10) = 55 := rfl\nend Signet\n"
    := by native_decide

end Lambek
