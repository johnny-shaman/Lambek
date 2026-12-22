import Lambek.Lean2Sign.SixtyFourthSlice
import Lambek.HundredSeventyEighthSlice

-- Lean2Sign, sixty-fifth slice (2026-12-22)
-- The slice-argument call returns.
-- Lambek's hundred-and-seventy-eighth
-- slice reads the `convLast` shape;
-- drop/take writes back `s ' [i ~ j]`.
-- On `lexer.sn` unread stayed 76.
namespace Lambek
namespace Lean2Sign

/-- Read a slice-argument call definition. -/
def readSliceArgCall (lines : List String) : Option String :=
  match lines with
  | ax :: defn :: _ =>
      let atoks := tokenize 10000 ax.toList
      let dt := tokenize 10000 defn.toList
      match atoks, dt with
      | "axiom" :: openName :: _,
        "def" :: name :: ":" :: "List" :: "Int" :: "→" :: "Nat" ::
          "→" :: "Nat" :: "→" :: "List" :: "Int" :: ":=" ::
          "fun" :: s :: i :: j :: "=>" :: o :: "(" :: "(" :: s2 ::
          "." :: "drop" :: i2 :: ")" :: "." :: "take" :: "(" ::
          j2 :: "+" :: "1" :: "-" :: i3 :: ")" :: ")" :: n :: [] =>
          if openName == o && s == s2 && i == i2 && i == i3 &&
              j == j2 && isVarTok name && isNumTok n &&
              openName.endsWith "_open" then
            some s!"{name} : [~{s}] {i} {j} ?\n\t{(openName.take (openName.length - 5)).toString} ({s} ' [{i} ~ {j}]) {n}"
          else none
      | _, _ => none
  | _ => none

/-- The reader with slice-argument calls. -/
def lean2signSliceArgFull (text : String) :
    Except String String :=
  if text.contains "unread" && text.contains "_open" then
    .error "lean2sign: unread axiom present"
  else
    let lines := text.splitOn "\n"
    match lines with
    | _ :: _ :: _ :: rest =>
        match readSliceArgCall rest with
        | some s => .ok (s ++ "\n")
        | none => lean2signConsBodyFull text
    | _ => lean2signConsBodyFull text

theorem slice_arg_call_returns :
    lean2signSliceArgFull (transpileFileEntrance
        "convLast : [~s] i j ?\n\tconvBlock (s ' [i ~ j]) 0\n")
      = .ok "convLast : [~s] i j ?\n\tconvBlock (s ' [i ~ j]) 0\n"
    := by native_decide

end Lean2Sign
end Lambek
