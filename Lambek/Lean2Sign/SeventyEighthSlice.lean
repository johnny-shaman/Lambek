import Lambek.Lean2Sign.SeventySeventhSlice
import Lambek.HundredNinetyFirstSlice

-- Lean2Sign, seventy-eighth slice (2026-12-22)
-- Equality-guard skeleton returns;
-- bodies open by name. Selfhost unread
-- 109 to 106.
namespace Lambek
namespace Lean2Sign

/-- Read the equality-guard definition. -/
def readEqGuardDef (lines : List String) : Option String :=
  match lines with
  | ax1 :: ax2 :: defn :: _ =>
      let a1 := tokenize 10000 ax1.toList
      let a2 := tokenize 10000 ax2.toList
      let dt := tokenize 10000 defn.toList
      match a1, a2, dt with
      | "axiom" :: open1 :: _,
        "axiom" :: open2 :: _,
        "def" :: name :: ":" :: "List" :: "Int" :: "→" :: "Int" ::
          "→" :: "List" :: "Int" :: "→" :: "List" :: "Int" ::
          ":=" :: "fun" :: bk :: k :: entry :: "=>" :: "if" ::
          k2 :: "=" :: n :: "then" :: o1 :: bk2 :: k3 ::
          entry2 :: "else" :: o2 :: bk3 :: k4 :: entry3 :: [] =>
          if open1 == o1 && open2 == o2 && k == k2 && k == k3 &&
              k == k4 && bk == bk2 && bk == bk3 &&
              entry == entry2 && entry == entry3 &&
              isVarTok name && isNumTok n &&
              [open1, open2].all (·.endsWith "_open") then
            some s!"#{name} : {bk} {k} {entry} ?\n\t{k} = {n} : {(open1.take (open1.length - 5)).toString} {bk} {k} {entry}\n\t{(open2.take (open2.length - 5)).toString} {bk} {k} {entry}"
          else none
      | _, _, _ => none
  | _ => none

/-- The reader with equality guards. -/
def lean2signEqGuardDefFull (text : String) :
    Except String String :=
  if text.contains "unread" && text.contains "_open" then
    .error "lean2sign: unread axiom present"
  else
    let lines := text.splitOn "\n"
    match lines with
    | _ :: _ :: _ :: rest =>
        match readEqGuardDef rest with
        | some s => .ok (s ++ "\n")
        | none => lean2signLengthGuardFull text
    | _ => lean2signLengthGuardFull text

theorem eq_guard_skeleton_returns :
    lean2signEqGuardDefFull (transpileFileEntrance
        "#bkPut : bk k entry ?\n\tk = 0 : [[entry, bk ' 0], bkTailL bk]\n\t[bk ' 0, bkPut (bk ' 1) (k - 1) entry]\n")
      = .ok "#bkPut : bk k entry ?\n\tk = 0 : bkPut_branch bk k entry\n\tbkPut_fallback bk k entry\n"
    := by native_decide

end Lean2Sign
end Lambek
