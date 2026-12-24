import Lambek.Lean2Sign.HundredNinthSlice
import Lambek.TwoHundredTwentyThirdSlice

-- Lean2Sign, hundred-tenth slice (2026-12-23)
-- Join-c skeleton returns.
-- tools.sn 238 lines unread 71 to 60.
namespace Lambek
namespace Lean2Sign

/-- Read the join-c definition. -/
def readJoinC (lines : List String) :
    Option String :=
  match lines with
  | ax :: defn :: _ =>
      let atoks := tokenize 10000 ax.toList
      let dt := tokenize 10000 defn.toList
      match atoks, dt with
      | "axiom" :: openName :: _,
        "def" :: name :: ":" :: "List" :: "Int" :: "→" :: "List" ::
          "Int" :: "→" :: "List" :: "Int" :: ":=" :: "fun" ::
          a :: b :: "=>" :: o :: a2 :: b2 :: [] =>
          if openName == o && a == a2 && b == b2 &&
              isVarTok name && openName.endsWith "_open" then
            some s!"#{name} : {a} {b} ?\n\t{(openName.take (openName.length - 5)).toString} {a} {b}"
          else none
      | _, _ => none
  | _ => none

/-- The reader with plain-seat guards. -/
def lean2signPlainGuardFull (text : String) :
    Except String String :=
  if text.contains "unread" && text.contains "_open" then
    .error "lean2sign: unread axiom present"
  else
    let lines := text.splitOn "\n"
    match lines with
    | _ :: _ :: _ :: rest =>
        match readJoinC rest with
        | some s => .ok (s ++ "\n")
        | none => lean2signHashPackFull text
    | _ => lean2signHashPackFull text

theorem join_c_skeleton_returns :
    lean2signPlainGuardFull (transpileFileEntrance
        "#joinC : a b ?\n\ta ' 1 : [a ' 0, joinC (a ' 1) b]\n\tb\n")
      = .ok "#joinC : a b ?\n\tjoinC_branch a b\n"
    := by native_decide

end Lean2Sign
end Lambek
