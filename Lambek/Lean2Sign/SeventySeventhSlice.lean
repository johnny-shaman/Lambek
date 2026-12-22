import Lambek.Lean2Sign.SeventySixthSlice
import Lambek.HundredNinetiethSlice

-- Lean2Sign, seventy-seventh slice (2026-12-22)
-- Length-guard skeleton returns; branch
-- body open by name. Selfhost unread
-- 111 to 109.
namespace Lambek
namespace Lean2Sign

/-- Read the length-guard definition. -/
def readLengthGuard (lines : List String) : Option String :=
  match lines with
  | ax :: defn :: _ =>
      let atoks := tokenize 10000 ax.toList
      let dt := tokenize 10000 defn.toList
      match atoks, dt with
      | "axiom" :: openName :: _,
        "def" :: name :: ":" :: "List" :: "Int" :: "→" :: "Int" ::
          "→" :: "List" :: "Int" :: "→" :: "List" :: "Int" ::
          ":=" :: "fun" :: cell :: i :: bk :: "=>" :: "if" ::
          cell2 :: "." :: "length" :: "=" :: n :: "then" :: o ::
          cell3 :: i2 :: bk2 :: "else" :: bk3 :: [] =>
          if openName == o && cell == cell2 && cell == cell3 &&
              i == i2 && bk == bk2 && bk == bk3 &&
              isVarTok name && isNumTok n &&
              openName.endsWith "_open" then
            some s!"{name} : [~{cell}] {i} [~{bk}] ?\n\t(len {cell}) = {n} : {(openName.take (openName.length - 5)).toString} {cell} {i} {bk}\n\t{bk}"
          else none
      | _, _ => none
  | _ => none

/-- The reader with length guards. -/
def lean2signLengthGuardFull (text : String) :
    Except String String :=
  if text.contains "unread" && text.contains "_open" then
    .error "lean2sign: unread axiom present"
  else
    let lines := text.splitOn "\n"
    match lines with
    | _ :: _ :: _ :: rest =>
        match readLengthGuard rest with
        | some s => .ok (s ++ "\n")
        | none => lean2signCallBodyFull text
    | _ => lean2signCallBodyFull text

theorem length_guard_skeleton_returns :
    lean2signLengthGuardFull (transpileFileEntrance
        "bkOfGo : [~cell] i [~bk] ?\n\t(len cell) = 2 : bkOfGo (tailC cell) (i + 1) bk\n\tbk\n")
      = .ok "bkOfGo : [~cell] i [~bk] ?\n\t(len cell) = 2 : bkOfGo_branch cell i bk\n\tbk\n"
    := by native_decide

end Lean2Sign
end Lambek
