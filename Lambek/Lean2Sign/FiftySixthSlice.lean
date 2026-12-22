import Lambek.Lean2Sign.FiftyFifthSlice
import Lambek.HundredSixtyEighthSlice

-- Lean2Sign, fifty-sixth slice (2026-12-22)
-- The slice-argument guard branch returns.
-- Lambek's hundred-and-sixty-eighth slice
-- reads the `cbFwd` shape; the recursive
-- call opens by name, `b.drop 8` writes
-- back `b ' 8~`. On `lexer.sn` unread
-- stayed 76.
namespace Lambek
namespace Lean2Sign

/-- Read a slice-argument guard branch. -/
def readSliceGuard (lines : List String) : Option String :=
  match lines with
  | ax :: defn :: _ =>
      let atoks := tokenize 10000 ax.toList
      let dt := tokenize 10000 defn.toList
      match atoks, dt with
      | "axiom" :: openName :: _,
        "def" :: name :: ":" :: "List" :: "Int" :: "→" :: "List" ::
          "Int" :: "→" :: "List" :: "Int" :: ":=" :: "fun" :: b ::
          tl :: "=>" :: "if" :: idx :: "<" :: b2 :: "." ::
          "length" :: "then" :: o :: "(" :: b3 :: "." :: "drop" ::
          idx2 :: ")" :: tl2 :: "else" :: tl3 :: [] =>
          if openName == o && b == b2 && b == b3 && tl == tl2 &&
              tl == tl3 && idx == idx2 && isVarTok name &&
              isNumTok idx && openName.endsWith "_open" then
            some s!"{name} : [~{b}] [~{tl}] ?\n\t{b} ' {idx} : {(openName.take (openName.length - 5)).toString} {b} ' {idx}~ {tl}\n\t{tl}"
          else none
      | _, _ => none
  | _ => none

/-- The reader with slice guard branches. -/
def lean2signSliceGuardFull (text : String) :
    Except String String :=
  let lines := text.splitOn "\n"
  match lines with
  | _ :: _ :: _ :: rest =>
      match readSliceGuard rest with
      | some s => .ok (s ++ "\n")
      | none => lean2signGuardCallFull text
  | _ => lean2signGuardCallFull text

theorem slice_guard_branch_returns :
    lean2signSliceGuardFull (transpileFileEntrance
        "cbFwd : [~b] [~tl] ?\n\tb ' 8 : cbFwd b ' 8~ tl\n\ttl\n")
      = .ok "cbFwd : [~b] [~tl] ?\n\tb ' 8 : cbFwd b ' 8~ tl\n\ttl\n"
    := by native_decide

end Lean2Sign
end Lambek
