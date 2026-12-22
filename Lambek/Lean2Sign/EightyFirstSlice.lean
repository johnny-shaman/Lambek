import Lambek.Lean2Sign.EightiethSlice
import Lambek.HundredNinetyFourthSlice

-- Lean2Sign, eighty-first slice (2026-12-23)
-- Find-go skeleton returns; bodies open
-- by name. Measured regression: selfhost
-- unread 102 to 112 after this slice.
namespace Lambek
namespace Lean2Sign

/-- Read the find-go definition. -/
def readFindGo (lines : List String) : Option String :=
  match lines with
  | ax1 :: ax2 :: defn :: _ =>
      let a1 := tokenize 10000 ax1.toList
      let a2 := tokenize 10000 ax2.toList
      let dt := tokenize 10000 defn.toList
      match a1, a2, dt with
      | "axiom" :: open1 :: _,
        "axiom" :: open2 :: _,
        "def" :: name :: ":" :: "List" :: "Int" :: "→" :: "Int" ::
          "→" :: "List" :: "Int" :: "→" :: "Int" :: ":=" ::
          "fun" :: bk :: k :: acc :: "=>" :: "if" :: k2 :: "=" ::
          n :: "then" :: o1 :: bk2 :: k3 :: acc2 :: "else" ::
          o2 :: bk3 :: k4 :: acc3 :: [] =>
          if open1 == o1 && open2 == o2 && bk == bk2 &&
              bk == bk3 && k == k2 && k == k3 && k == k4 &&
              acc == acc2 && acc == acc3 && isVarTok name &&
              isNumTok n &&
              [open1, open2].all (·.endsWith "_open") then
            some s!"{name} : {bk} {k} {acc} ?\n\t{k} = {n} : {(open1.take (open1.length - 5)).toString} {bk} {k} {acc}\n\t{(open2.take (open2.length - 5)).toString} {bk} {k} {acc}"
          else none
      | _, _, _ => none
  | _ => none

/-- The reader with find-go guards. -/
def lean2signFindGoFull (text : String) :
    Except String String :=
  if text.contains "unread" && text.contains "_open" then
    .error "lean2sign: unread axiom present"
  else
    let lines := text.splitOn "\n"
    match lines with
    | _ :: _ :: _ :: rest =>
        match readFindGo rest with
        | some s => .ok (s ++ "\n")
        | none => lean2signFindGuardFull text
    | _ => lean2signFindGuardFull text

theorem find_go_skeleton_returns :
    lean2signFindGoFull (transpileFileEntrance
        "findBkGo : bk k acc ?\n\tk = 0 : findBkIn (bk ' 0) acc\n\tfindBkGo (bk ' 1) (k - 1) acc\n")
      = .ok "findBkGo : bk k acc ?\n\tk = 0 : findBkGo_branch bk k acc\n\tfindBkGo_fallback bk k acc\n"
    := by native_decide

end Lean2Sign
end Lambek
