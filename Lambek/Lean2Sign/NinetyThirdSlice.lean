import Lambek.Lean2Sign.NinetySecondSlice
import Lambek.TwoHundredSixthSlice

-- Lean2Sign, ninety-third slice (2026-12-23)
-- Dig-val skeleton returns.
-- 326-line lexer.sn unread stays 50.
namespace Lambek
namespace Lean2Sign

/-- Read the dig-val definition. -/
def readDigVal (lines : List String) : Option String :=
  match lines with
  | ax :: defn :: _ =>
      let atoks := tokenize 10000 ax.toList
      let dt := tokenize 10000 defn.toList
      match atoks, dt with
      | "axiom" :: openName :: _,
        "def" :: name :: ":" :: "Int" :: "→" :: "Int" :: "→" ::
          "Int" :: ":=" :: "fun" :: base :: n :: "=>" :: o ::
          base2 :: n2 :: [] =>
          if openName == o && base == base2 && n == n2 &&
              isVarTok name && openName.endsWith "_open" then
            some s!"{name} : {base} {n} ?\n\t{(openName.take (openName.length - 5)).toString} {base} {n}"
          else none
      | _, _ => none
  | _ => none

/-- The reader with dig-val chains. -/
def lean2signDigValFull (text : String) :
    Except String String :=
  if text.contains "unread" && text.contains "_open" then
    .error "lean2sign: unread axiom present"
  else
    let lines := text.splitOn "\n"
    match lines with
    | _ :: _ :: _ :: rest =>
        match readDigVal rest with
        | some s => .ok (s ++ "\n")
        | none => lean2signHexValFull text
    | _ => lean2signHexValFull text

theorem dig_val_skeleton_returns :
    lean2signDigValFull (transpileFileEntrance
        "digVal : base n ?\n\tbase = 16 : hexVal n\n\tn = 0u30 | n = 0u31 : n - 48\n\t-1\n")
      = .ok "digVal : base n ?\n\tdigVal_branch base n\n"
    := by native_decide

end Lean2Sign
end Lambek
