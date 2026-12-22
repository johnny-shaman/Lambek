import Lambek.Lean2Sign.NinetyNinthSlice
import Lambek.TwoHundredThirteenthSlice

-- Lean2Sign, hundredth slice (2026-12-23)
-- Wide-seat skeleton returns.
-- 332-line lexer.sn unread 25 to 24.
namespace Lambek
namespace Lean2Sign

/-- Read the wide-seat definition. -/
def readWideSeat (lines : List String) :
    Option String :=
  match lines with
  | ax :: defn :: _ =>
      let atoks := tokenize 10000 ax.toList
      let dt := tokenize 10000 defn.toList
      match atoks, dt with
      | "axiom" :: openName :: _,
        "def" :: name :: ":" :: "List" :: "Int" :: "→" ::
          "List" :: "Int" :: ":=" :: "fun" :: xs :: "=>" ::
          o :: xs2 :: [] =>
          if openName == o && xs == xs2 && isVarTok name &&
              openName.endsWith "_open" then
            some s!"{name} : [~{xs}] ?\n\t{(openName.take (openName.length - 5)).toString} {xs}"
          else none
      | _, _ => none
  | _ => none

/-- The reader with wide seats. -/
def lean2signWideSeatFull (text : String) :
    Except String String :=
  if text.contains "unread" && text.contains "_open" then
    .error "lean2sign: unread axiom present"
  else
    let lines := text.splitOn "\n"
    match lines with
    | _ :: _ :: _ :: rest =>
        match readWideSeat rest with
        | some s => .ok (s ++ "\n")
        | none => lean2signLexEmitGoFull text
    | _ => lean2signLexEmitGoFull text

theorem wide_seat_skeleton_returns :
    lean2signWideSeatFull (transpileFileEntrance
        "take32 : [a b c d e f g h i j k l m n o p q r s t u v w x y z a1 b1 c1 d1 e1 f1 ~rest] ?\n\t[[a, [b, 0]], rest, 0]\n")
      = .ok "take32 : [~xs] ?\n\ttake32_branch xs\n"
    := by native_decide

end Lean2Sign
end Lambek
