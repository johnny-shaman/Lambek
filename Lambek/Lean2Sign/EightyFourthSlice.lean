import Lambek.Lean2Sign.EightyThirdSlice
import Lambek.HundredNinetySeventhSlice

-- Lean2Sign, eighty-fourth slice (2026-12-23)
-- Bk-eq skeleton returns; guard and
-- bodies open by name. 326-line lexer.sn
-- unread stays 106.
namespace Lambek
namespace Lean2Sign

/-- Read the bk-eq definition. -/
def readBkEq (lines : List String) : Option String :=
  match lines with
  | ax :: defn :: _ =>
      let atoks := tokenize 10000 ax.toList
      let dt := tokenize 10000 defn.toList
      match atoks, dt with
      | "axiom" :: openName :: _,
        "def" :: name :: ":" :: "List" :: "Int" :: "→" :: "List" ::
          "Int" :: "→" :: "Int" :: ":=" :: "fun" :: entry ::
          acc :: "=>" :: o :: entry2 :: acc2 :: [] =>
          if openName == o && entry == entry2 && acc == acc2 &&
              isVarTok name && openName.endsWith "_open" then
            some s!"{name} : {entry} {acc} ?\n\t{(openName.take (openName.length - 5)).toString} {entry} {acc}"
          else none
      | _, _ => none
  | _ => none

/-- The reader with bk-eq guards. -/
def lean2signBkEqFull (text : String) :
    Except String String :=
  if text.contains "unread" && text.contains "_open" then
    .error "lean2sign: unread axiom present"
  else
    let lines := text.splitOn "\n"
    match lines with
    | _ :: _ :: _ :: rest =>
        match readBkEq rest with
        | some s => .ok (s ++ "\n")
        | none => lean2signFindInGoFull text
    | _ => lean2signFindInGoFull text

theorem bk_eq_skeleton_returns :
    lean2signBkEqFull (transpileFileEntrance
        "bkEq : entry acc ?\n\t(eqConsP (entry ' 1) acc) = 1 : entry ' 0\n\t0\n")
      = .ok "bkEq : entry acc ?\n\tbkEq_branch entry acc\n"
    := by native_decide

end Lean2Sign
end Lambek
