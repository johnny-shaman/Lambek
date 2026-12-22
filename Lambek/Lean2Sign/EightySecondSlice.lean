import Lambek.Lean2Sign.EightyFirstSlice
import Lambek.HundredNinetyFifthSlice

-- Lean2Sign, eighty-second slice (2026-12-23)
-- Find-in skeleton returns. Denominator
-- is the new 326-line lexer.sn; unread
-- 112 to 108.
namespace Lambek
namespace Lean2Sign

/-- Read the find-in definition. -/
def readFindIn (lines : List String) : Option String :=
  match lines with
  | ax :: defn :: _ =>
      let atoks := tokenize 10000 ax.toList
      let dt := tokenize 10000 defn.toList
      match atoks, dt with
      | "axiom" :: openName :: _,
        "def" :: name :: ":" :: "List" :: "Int" :: "→" :: "List" ::
          "Int" :: "→" :: "Int" :: ":=" :: "fun" :: cell :: acc ::
          "=>" :: "if" :: idx :: "<" :: cell2 :: "." ::
          "length" :: "then" :: o :: cell3 :: acc2 :: "else" ::
          "-" :: n :: [] =>
          if openName == o && cell == cell2 && cell == cell3 &&
              acc == acc2 && isVarTok name && isNumTok idx &&
              isNumTok n && openName.endsWith "_open" then
            some s!"{name} : {cell} {acc} ?\n\t{cell} ' {idx} : {(openName.take (openName.length - 5)).toString} {cell} {acc}\n\t-{n}"
          else none
      | _, _ => none
  | _ => none

/-- The reader with find-in guards. -/
def lean2signFindInFull (text : String) :
    Except String String :=
  if text.contains "unread" && text.contains "_open" then
    .error "lean2sign: unread axiom present"
  else
    let lines := text.splitOn "\n"
    match lines with
    | _ :: _ :: _ :: rest =>
        match readFindIn rest with
        | some s => .ok (s ++ "\n")
        | none => lean2signFindGoFull text
    | _ => lean2signFindGoFull text

theorem find_in_skeleton_returns :
    lean2signFindInFull (transpileFileEntrance
        "findBkIn : cell acc ?\n\tcell ' 1 : findBkInGo (bkEq (cell ' 0) acc) cell acc\n\t-1\n")
      = .ok "findBkIn : cell acc ?\n\tcell ' 1 : findBkIn_branch cell acc\n\t-1\n"
    := by native_decide

end Lean2Sign
end Lambek
