import Lambek.Lean2Sign.SeventyNinthSlice
import Lambek.HundredNinetyThirdSlice

-- Lean2Sign, eightieth slice (2026-12-23)
-- Find-guard skeleton returns; branch
-- body open by name. Selfhost unread
-- 104 to 102.
namespace Lambek
namespace Lean2Sign

/-- Read the find-guard definition. -/
def readFindGuard (lines : List String) : Option String :=
  match lines with
  | ax :: defn :: _ =>
      let atoks := tokenize 10000 ax.toList
      let dt := tokenize 10000 defn.toList
      match atoks, dt with
      | "axiom" :: openName :: _,
        "def" :: name :: ":" :: "List" :: "Int" :: "→" :: "List" ::
          "Int" :: "→" :: "Int" :: ":=" :: "fun" :: bk :: acc ::
          "=>" :: "if" :: idx :: "<" :: acc2 :: "." :: "length" ::
          "then" :: o :: bk2 :: acc3 :: "else" :: "-" :: n ::
          [] =>
          if openName == o && bk == bk2 && acc == acc2 &&
              acc == acc3 && isVarTok name && isNumTok idx &&
              isNumTok n && openName.endsWith "_open" then
            some s!"#{name} : [~{bk}] [~{acc}] ?\n\t{acc} ' {idx} : {(openName.take (openName.length - 5)).toString} {bk} {acc}\n\t-{n}"
          else none
      | _, _ => none
  | _ => none

/-- The reader with find guards. -/
def lean2signFindGuardFull (text : String) :
    Except String String :=
  if text.contains "unread" && text.contains "_open" then
    .error "lean2sign: unread axiom present"
  else
    let lines := text.splitOn "\n"
    match lines with
    | _ :: _ :: _ :: rest =>
        match readFindGuard rest with
        | some s => .ok (s ++ "\n")
        | none => lean2signPresentGuardFull text
    | _ => lean2signPresentGuardFull text

theorem find_guard_skeleton_returns :
    lean2signFindGuardFull (transpileFileEntrance
        "#findBk : [~bk] [~acc] ?\n\tacc ' 1 : findBkGo bk ((acc ' 0) % 64) acc\n\t-1\n")
      = .ok "#findBk : [~bk] [~acc] ?\n\tacc ' 1 : findBk_branch bk acc\n\t-1\n"
    := by native_decide

end Lean2Sign
end Lambek
