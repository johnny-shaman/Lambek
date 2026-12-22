import Lambek.Lean2Sign.NinetyFirstSlice
import Lambek.TwoHundredFifthSlice

-- Lean2Sign, ninety-second slice (2026-12-23)
-- Hex-val skeleton returns.
-- 326-line lexer.sn unread 54 to 50.
namespace Lambek
namespace Lean2Sign

/-- Read the hex-val definition. -/
def readHexVal (lines : List String) : Option String :=
  match lines with
  | ax :: defn :: _ =>
      let atoks := tokenize 10000 ax.toList
      let dt := tokenize 10000 defn.toList
      match atoks, dt with
      | "axiom" :: openName :: _,
        "def" :: name :: ":" :: "Int" :: "→" :: "Int" :: ":=" ::
          "fun" :: n :: "=>" :: o :: n2 :: [] =>
          if openName == o && n == n2 && isVarTok name &&
              openName.endsWith "_open" then
            some s!"{name} : {n} ?\n\t{(openName.take (openName.length - 5)).toString} {n}"
          else none
      | _, _ => none
  | _ => none

/-- The reader with hex-val chains. -/
def lean2signHexValFull (text : String) :
    Except String String :=
  if text.contains "unread" && text.contains "_open" then
    .error "lean2sign: unread axiom present"
  else
    let lines := text.splitOn "\n"
    match lines with
    | _ :: _ :: _ :: rest =>
        match readHexVal rest with
        | some s => .ok (s ++ "\n")
        | none => lean2signLexZeroFull text
    | _ => lean2signLexZeroFull text

theorem hex_val_skeleton_returns :
    lean2signHexValFull (transpileFileEntrance
        "hexVal : n ?\n\t0u30 <= n <= 0u39 : n - 48\n\t0u41 <= n <= 0u46 : n - 55\n\t0u61 <= n <= 0u66 : n - 87\n\t-1\n")
      = .ok "hexVal : n ?\n\thexVal_branch n\n"
    := by native_decide

end Lean2Sign
end Lambek
