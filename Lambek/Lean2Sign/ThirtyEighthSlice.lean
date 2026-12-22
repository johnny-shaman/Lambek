import Lambek.Lean2Sign.ThirtySeventhSlice
import Lambek.HundredFiftiethSlice

-- Lean2Sign, thirty-eighth slice (2026-12-22)
-- The default seat returns. Lambek's
-- hundred-and-fiftieth slice reads
-- `f : (x : 3) ? x + 1` with `f !_ = 4`.
-- Measured emit:
--   `def f : Option Int → Int := fun o => (o.getD 3) + 1`
--   `theorem sequence0 : (f none) = 4 := rfl`
-- Absence at the seat takes the default, so
-- `none` writes back as `!_`.
namespace Lambek
namespace Lean2Sign

/-- Read a default-seat definition or call. -/
def readDefaultLine (line : String) :
    Except String (Option String) :=
  let toks := collapseTypedVoid (tokenize 10000 line.toList)
  match toks with
  | "def" :: name :: ":" :: "Option" :: "Int" :: "→" :: "Int" ::
      ":=" :: "fun" :: o :: "=>" :: "(" :: o2 :: "." :: "getD" ::
      d :: ")" :: op :: b :: [] =>
      if isVarTok name && isVarTok o && o2 == o && isNumTok d &&
          (op == "+" || op == "-" || op == "*") && isNumTok b then
        .ok (some s!"{name} : (x : {d}) ? x {op} {b}")
      else .ok none
  | "theorem" :: _name :: ":" :: "(" :: name :: "none" :: ")" ::
      "=" :: rhs =>
      if isVarTok name && rhs.head?.isSome then
        .ok (some s!"{name} !_")
      else .ok none
  | _ => .ok none

/-- The reader with the default seat. -/
def lean2signDefaultFull (text : String) :
    Except String String :=
  let lines := text.splitOn "\n"
  if lines.all (fun l =>
      (readDefaultLine l).toOption.join.isNone) then
    lean2signReferenceFull text
  else
    lines.foldlM
      (fun acc line =>
        match readDefaultLine line with
        | .ok (some s) => .ok (acc ++ s ++ "\n")
        | .ok none =>
            if line == "import Lambek" || line == "open Lambek" ||
                line == "namespace Signet" || line == "end Signet" ||
                line == "" then
              .ok acc
            else
              (lean2signReferenceFull
                ("import Lambek\nopen Lambek\nnamespace Signet\n" ++
                  line ++ "\nend Signet\n")).map (acc ++ ·)
        | .error e => .error e)
      ""

theorem default_seat_returns :
    lean2signDefaultFull (transpileFileEntrance
        "f : (x : 3) ? x + 1\nf !_\n")
      = .ok "f : (x : 3) ? x + 1\nf !_\n"
    := by native_decide

theorem default_entrance_keeps_earlier :
    lean2signDefaultFull (transpileFileEntrance
        "f : (x) ? x + 1\nf 3\n")
      = .ok "f : (x) ? x + 1\nf 3\n"
    := by native_decide

end Lean2Sign
end Lambek
