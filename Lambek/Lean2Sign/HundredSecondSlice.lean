import Lambek.Lean2Sign.HundredFirstSlice
import Lambek.TwoHundredFifteenthSlice

-- Lean2Sign, hundred-second slice (2026-12-23)
-- Bucket-put-outer skeleton returns.
-- 332-line lexer.sn unread 21 to 18.
namespace Lambek
namespace Lean2Sign

/-- Read the bucket-put-outer definition. -/
def readBkPutOuter (lines : List String) :
    Option String :=
  match lines with
  | ax :: defn :: _ =>
      let atoks := tokenize 10000 ax.toList
      let dt := tokenize 10000 defn.toList
      match atoks, dt with
      | "axiom" :: openName :: _,
        "def" :: name :: ":" :: "List" :: "Int" :: "→" :: "Int" ::
          "→" :: "Int" :: "→" :: "List" :: "Int" :: "→" ::
          "List" :: "Int" :: ":=" :: "fun" :: cell :: c :: i ::
          entry :: "=>" :: o :: cell2 :: c2 :: i2 :: entry2 ::
          [] =>
          if openName == o && cell == cell2 && c == c2 &&
              i == i2 && entry == entry2 && isVarTok name &&
              openName.endsWith "_open" then
            some s!"{name} : {cell} {c} {i} {entry} ?\n\t{(openName.take (openName.length - 5)).toString} {cell} {c} {i} {entry}"
          else none
      | _, _ => none
  | _ => none

/-- The reader with bucket-put-outer. -/
def lean2signBkPutOuterFull (text : String) :
    Except String String :=
  if text.contains "unread" && text.contains "_open" then
    .error "lean2sign: unread axiom present"
  else
    let lines := text.splitOn "\n"
    match lines with
    | _ :: _ :: _ :: rest =>
        match readBkPutOuter rest with
        | some s => .ok (s ++ "\n")
        | none => lean2signLexFinishFull text
    | _ => lean2signLexFinishFull text

theorem bk_put_outer_skeleton_returns :
    lean2signBkPutOuterFull (transpileFileEntrance
        "bkPutOuter : cell c i entry ?\n\tc = 0 : [[bkPutInner (cell ' 0) i entry], bkTailL cell]\n\t[cell ' 0, bkPutOuter (cell ' 1) (c - 1) i entry]\n")
      = .ok "bkPutOuter : cell c i entry ?\n\tbkPutOuter_branch cell c i entry\n"
    := by native_decide

end Lean2Sign
end Lambek
