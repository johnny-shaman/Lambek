import Lambek.HundredthSlice

-- Lambek, hundred-first slice (2026-12-21)
-- The fib silent wrong answer, named and stopped.
-- transpileFileIndented joined every deeper line into
-- the head, so a branch body
--   fib : n ?
--       n < 2 ? n
--       (fib (n - 1)) + (fib (n - 2))
-- became one line whose reader kept only the first
-- body fragment, emitting def fib := (fun n => n)
-- and theorem (fib 10) = 10. A silent wrong answer:
-- the sequent carried the evaluated value of the
-- wrong definition, so Lean passed it.
--
-- Joining is now for a single deeper line only.
-- Several deeper lines are branches, still the honest
-- edge: they stay separate, the head alone is unread,
-- and the checked path ledgers what it cannot read.
-- Nothing is joined into a definition the reader
-- only partly reads.
namespace Lambek

/-- One group to the lines the checked path should read,
    joining only a single deeper line. -/
def joinGroupChecked (group : String × List String) : List String :=
  match group.2 with
  | [] => [group.1]
  | [_] =>
    match lastChar group.1 with
    | some ':' => [joinIndented group]
    | some '?' => [joinIndented group]
    | _ => group.1 :: group.2
  | _ :: _ :: _ => group.1 :: group.2

/-- The checked file path, indentation included,
    branches ledgered rather than silently joined. -/
def transpileFileIndentedChecked (text : String) : String :=
  transpileFileChecked
    (String.intercalate "\n"
      ((groupIndented (splitLines text)).flatMap joinGroupChecked))

/-- A single indented body still joins its head. -/
theorem indented_checked_succ :
    transpileFileIndentedChecked "succ :\n    [+ 1]\nsucc 0"
      = "import Lambek\nopen Lambek\nnamespace Signet\ndef succ : Int → Int := (fun x => (x + 1))\ntheorem sequence0 : (succ 0) = 1 := rfl\nend Signet\n"
    := by native_decide

/-- A two-seat mouth whose body sits on the next line
    still joins. -/
theorem indented_checked_dot :
    transpileFileIndentedChecked "dot : x y ?\n    x * y\ndot 2 3"
      = "import Lambek\nopen Lambek\nnamespace Signet\ndef dot : Int → Int → Int := (fun x => (fun y => (x * y)))\ntheorem sequence0 : (dot 2 3) = 6 := rfl\nend Signet\n"
    := by native_decide

/-- The fib branch body is not silently joined into
    the identity: the head is ledgered as unread and
    no definition of fib is emitted. -/
theorem indented_checked_fib_ledgered :
    transpileFileIndentedChecked
        "fib : n ?\n    n < 2 ? n\n    (fib (n - 1)) + (fib (n - 2))\nfib 10"
      = "import Lambek\nopen Lambek\nnamespace Signet\naxiom unread0_open : Sign Int\ntheorem sequence1 : (n voidSign) = (n voidSign) := rfl\naxiom unread2_open : Sign Int\n-- warning: undefined name, absence\ntheorem sequence3 : (voidSign : Sign Int) = (voidSign : Sign Int) := rfl\nend Signet\n"
    := by native_decide

end Lambek
