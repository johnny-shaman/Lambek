import Lambek.NinetyNinthSlice

-- Lambek, hundredth slice (2026-12-20)
-- Indentation wired into the checked file path.
-- groupIndented (slice 58) and joinIndented (slice 78)
-- existed, but transpileFileChecked (slice 98) read flat
-- lines only, so an indented body never reached it.
-- Here the grouping runs first, then the checked path.
--
-- Joining is guarded, so nothing is silently corrupted:
-- a head that ends in ':' or '?' is still waiting for its
-- body, so its deeper lines join it as one definition.
-- A head that already has a body keeps its deeper lines
-- separate; if the reader cannot read them (indentation
-- branches, sum / fib, are still the honest edge), they
-- come out as ledger axioms in the checked path, never
-- joined into the head and never dropped.
namespace Lambek

/-- The last non-whitespace character of a line, if any. -/
def lastChar (s : String) : Option Char :=
  (s.toList.reverse.dropWhile Char.isWhitespace).head?

/-- One group to the lines the checked path should read. -/
def joinGroup (group : String × List String) : List String :=
  match group.2 with
  | [] => [group.1]
  | _ :: _ =>
    match lastChar group.1 with
    | some ':' => [joinIndented group]
    | some '?' => [joinIndented group]
    | _ => group.1 :: group.2

/-- The checked file path, indentation included. -/
def transpileFileIndented (text : String) : String :=
  transpileFileChecked
    (String.intercalate "\n"
      ((groupIndented (splitLines text)).flatMap joinGroup))

/-- Flat text is unchanged: grouping adds nothing. -/
theorem indented_flat_agrees :
    transpileFileIndented
        "dot : x y ? x * y\nscale : k x ? k * x\ndot 2 3\nscale 4 5"
      = transpileFileChecked
        "dot : x y ? x * y\nscale : k x ? k * x\ndot 2 3\nscale 4 5"
    := by native_decide

/-- An indented body joins its head; the bare line's
    sequent still carries the evaluated value. -/
theorem indented_succ_checked :
    transpileFileIndented "succ :\n    [+ 1]\nsucc 0"
      = "import Lambek\nopen Lambek\nnamespace Signet\ndef succ : Int → Int := (fun x => (x + 1))\ntheorem sequence0 : (succ 0) = 1 := rfl\nend Signet\n"
    := by native_decide

/-- A two-seat mouth whose body sits on the next line. -/
theorem indented_dot_checked :
    transpileFileIndented "dot : x y ?\n    x * y\ndot 2 3"
      = "import Lambek\nopen Lambek\nnamespace Signet\ndef dot : Int → Int → Int := (fun x => (fun y => (x * y)))\ntheorem sequence0 : (dot 2 3) = 6 := rfl\nend Signet\n"
    := by native_decide

/-- A head that already has a body does not swallow its
    deeper lines: the unread line is a ledger axiom,
    not a silent join and not a silent drop. -/
theorem indented_branch_ledgered :
    transpileFileIndented "add : [+ 1]\n    alpha : 3/4"
      = "import Lambek\nopen Lambek\nnamespace Signet\ndef add : Int → Int := (fun x => (x + 1))\naxiom unread0_open : Sign Int\nend Signet\n"
    := by native_decide

end Lambek
