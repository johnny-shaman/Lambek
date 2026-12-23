import Lambek.Lean2Sign.HundredEighthSlice
import Lambek.TwoHundredTwentySecondSlice

-- Lean2Sign, hundred-ninth slice (2026-12-23)
-- Hash-push skeleton returns.
-- tools.sn 238 lines unread 76 to 71.
namespace Lambek
namespace Lean2Sign

/-- Read the hash-push definition. -/
def readHashPush (lines : List String) :
    Option String :=
  match lines with
  | ax :: defn :: _ =>
      let atoks := tokenize 10000 ax.toList
      let dt := tokenize 10000 defn.toList
      match atoks, dt with
      | "axiom" :: openName :: _,
        "def" :: name :: ":" :: "List" :: "Int" :: "→" :: "Int" ::
          "→" :: "List" :: "Int" :: ":=" :: "fun" :: acc :: x ::
          "=>" :: o :: acc2 :: x2 :: [] =>
          if openName == o && acc == acc2 && x == x2 &&
              isVarTok name && openName.endsWith "_open" then
            some s!"#{name} : [~{acc}] {x} ?\n\t{(openName.take (openName.length - 5)).toString} {acc} {x}"
          else none
      | _, _ => none
  | _ => none

/-- The reader with hash packs. -/
def lean2signHashPackFull (text : String) :
    Except String String :=
  if text.contains "unread" && text.contains "_open" then
    .error "lean2sign: unread axiom present"
  else
    let lines := text.splitOn "\n"
    match lines with
    | _ :: _ :: _ :: rest =>
        match readHashPush rest with
        | some s => .ok (s ++ "\n")
        | none => lean2signLenGuardFull text
    | _ => lean2signLenGuardFull text

theorem hash_push_skeleton_returns :
    lean2signHashPackFull (transpileFileEntrance
        "#push : [~acc] x ?\n\tacc [x]\n")
      = .ok "#push : [~acc] x ?\n\tpush_branch acc x\n"
    := by native_decide

end Lean2Sign
end Lambek
