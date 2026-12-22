import Lambek.Lean2Sign.EightySecondSlice
import Lambek.HundredNinetySixthSlice

-- Lean2Sign, eighty-third slice (2026-12-23)
-- Find-in-go skeleton returns. 326-line
-- lexer.sn unread 108 to 106.
namespace Lambek
namespace Lean2Sign

/-- Read the find-in-go definition. -/
def readFindInGo (lines : List String) : Option String :=
  match lines with
  | ax :: defn :: _ =>
      let atoks := tokenize 10000 ax.toList
      let dt := tokenize 10000 defn.toList
      match atoks, dt with
      | "axiom" :: openName :: _,
        "def" :: name :: ":" :: "Int" :: "→" :: "List" :: "Int" ::
          "→" :: "List" :: "Int" :: "→" :: "Int" :: ":=" ::
          "fun" :: r :: cell :: acc :: "=>" :: "if" :: r2 :: "=" ::
          n :: "then" :: o :: r3 :: cell2 :: acc2 :: "else" ::
          r4 :: [] =>
          if openName == o && r == r2 && r == r3 && r == r4 &&
              cell == cell2 && acc == acc2 && isVarTok name &&
              isNumTok n && openName.endsWith "_open" then
            some s!"{name} : {r} {cell} {acc} ?\n\t{r} = {n} : {(openName.take (openName.length - 5)).toString} {r} {cell} {acc}\n\t{r}"
          else none
      | _, _ => none
  | _ => none

/-- The reader with find-in-go guards. -/
def lean2signFindInGoFull (text : String) :
    Except String String :=
  if text.contains "unread" && text.contains "_open" then
    .error "lean2sign: unread axiom present"
  else
    let lines := text.splitOn "\n"
    match lines with
    | _ :: _ :: _ :: rest =>
        match readFindInGo rest with
        | some s => .ok (s ++ "\n")
        | none => lean2signFindInFull text
    | _ => lean2signFindInFull text

theorem find_in_go_skeleton_returns :
    lean2signFindInGoFull (transpileFileEntrance
        "findBkInGo : r cell acc ?\n\tr = 0 : findBkIn (cell ' 1) acc\n\tr\n")
      = .ok "findBkInGo : r cell acc ?\n\tr = 0 : findBkInGo_branch r cell acc\n\tr\n"
    := by native_decide

end Lean2Sign
end Lambek
