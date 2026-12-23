import Lambek.Lean2Sign.HundredFifthSlice
import Lambek.TwoHundredNineteenthSlice

-- Lean2Sign, hundred-sixth slice (2026-12-23)
-- Bucket-outer-go skeleton returns.
-- 332-line lexer.sn unread 11 to 1.
namespace Lambek
namespace Lean2Sign

/-- Read the bucket-outer-go definition. -/
def readBkOuterGo (lines : List String) :
    Option String :=
  match lines with
  | ax :: defn :: _ =>
      let atoks := tokenize 10000 ax.toList
      let dt := tokenize 10000 defn.toList
      match atoks, dt with
      | "axiom" :: openName :: _,
        "def" :: name :: ":" :: "Int" :: "→" :: "List" :: "Int" ::
          "→" :: "List" :: "Int" :: ":=" :: "fun" :: n :: acc ::
          "=>" :: o :: n2 :: acc2 :: [] =>
          if openName == o && n == n2 && acc == acc2 &&
              isVarTok name && openName.endsWith "_open" then
            some s!"{name} : {n} [~{acc}] ?\n\t{(openName.take (openName.length - 5)).toString} {n} {acc}"
          else none
      | _, _ => none
  | _ => none

/-- The reader with bucket-outer-go. -/
def lean2signBkOuterGoFull (text : String) :
    Except String String :=
  if text.contains "unread" && text.contains "_open" then
    .error "lean2sign: unread axiom present"
  else
    let lines := text.splitOn "\n"
    match lines with
    | _ :: _ :: _ :: rest =>
        match readBkOuterGo rest with
        | some s => .ok (s ++ "\n")
        | none => lean2signLexFromGoFull text
    | _ => lean2signLexFromGoFull text

theorem bk_outer_go_skeleton_returns :
    lean2signBkOuterGoFull (transpileFileEntrance
        "bkOuterGo : n [~acc] ?\n\tn > 0 : bkOuterGo (n - 1) [bkEmptyGo 8 0, acc]\n\tacc\n")
      = .ok "bkOuterGo : n [~acc] ?\n\tbkOuterGo_branch n acc\n"
    := by native_decide

end Lean2Sign
end Lambek
