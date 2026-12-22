import Lambek.Lean2Sign.SeventyEighthSlice
import Lambek.HundredNinetySecondSlice

-- Lean2Sign, seventy-ninth slice (2026-12-22)
-- Present guard returns. Selfhost unread
-- 106 to 104.
namespace Lambek
namespace Lean2Sign

/-- Read the present-guard definition. -/
def readPresentGuard (lines : List String) : Option String :=
  match lines with
  | ax :: defn :: _ =>
      let atoks := tokenize 10000 ax.toList
      let dt := tokenize 10000 defn.toList
      match atoks, dt with
      | "axiom" :: openName :: _,
        "def" :: name :: ":" :: "List" :: "Int" :: "→" :: "List" ::
          "Int" :: ":=" :: "fun" :: bk :: "=>" :: "if" :: idx ::
          "<" :: bk2 :: "." :: "length" :: "then" :: bk3 :: "." ::
          "drop" :: idx2 :: "else" :: o :: [] =>
          if openName == o && bk == bk2 && bk == bk3 &&
              idx == idx2 && isVarTok name && isNumTok idx &&
              openName.endsWith "_open" then
            some s!"{name} : {bk} ?\n\t({bk} ' {idx}) ' 0 : {bk} ' {idx}\n\t{(openName.take (openName.length - 5)).toString}"
          else none
      | _, _ => none
  | _ => none

/-- The reader with present guards. -/
def lean2signPresentGuardFull (text : String) :
    Except String String :=
  if text.contains "unread" && text.contains "_open" then
    .error "lean2sign: unread axiom present"
  else
    let lines := text.splitOn "\n"
    match lines with
    | _ :: _ :: _ :: rest =>
        match readPresentGuard rest with
        | some s => .ok (s ++ "\n")
        | none => lean2signEqGuardDefFull text
    | _ => lean2signEqGuardDefFull text

theorem present_guard_returns :
    lean2signPresentGuardFull (transpileFileEntrance
        "bkTailL : bk ?\n\t(bk ' 1) ' 0 : bk ' 1\n\tbkNil\n")
      = .ok "bkTailL : bk ?\n\t(bk ' 1) ' 0 : bk ' 1\n\tbkNil\n"
    := by native_decide

end Lean2Sign
end Lambek
