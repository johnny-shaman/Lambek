import Lambek.Lean2Sign.SeventyFourthSlice
import Lambek.HundredEightyEighthSlice

-- Lean2Sign, seventy-fifth slice (2026-12-22)
-- Slice-get body returns. Selfhost
-- unread 114 to 112.
namespace Lambek
namespace Lean2Sign

/-- Read the slice-get body definition. -/
def readSliceGetBody (lines : List String) : Option String :=
  match lines with
  | ax :: defn :: _ =>
      let atoks := tokenize 10000 ax.toList
      let dt := tokenize 10000 defn.toList
      match atoks, dt with
      | "axiom" :: openName :: _,
        "def" :: name :: ":" :: "List" :: "Int" :: ":=" :: "(" ::
          o :: "[" :: a :: "]" :: b :: ")" :: "." :: "drop" ::
          idx :: [] =>
          if openName == o && isVarTok name &&
              [a, b, idx].all isNumTok &&
              openName.endsWith "_open" then
            some s!"{name} : ({(openName.take (openName.length - 5)).toString} [{a}] {b}) ' {idx}~"
          else none
      | _, _ => none
  | _ => none

/-- The reader with slice-get bodies. -/
def lean2signSliceGetFull (text : String) :
    Except String String :=
  if text.contains "unread" && text.contains "_open" then
    .error "lean2sign: unread axiom present"
  else
    let lines := text.splitOn "\n"
    match lines with
    | _ :: _ :: _ :: rest =>
        match readSliceGetBody rest with
        | some s => .ok (s ++ "\n")
        | none => lean2signRecursiveGuardFull text
    | _ => lean2signRecursiveGuardFull text

theorem slice_get_body_returns :
    lean2signSliceGetFull (transpileFileEntrance
        "bkNil : (push [0] 0) ' 1~\n")
      = .ok "bkNil : (push [0] 0) ' 1~\n"
    := by native_decide

end Lean2Sign
end Lambek
