import Lambek.Lean2Sign.SeventyThirdSlice
import Lambek.HundredEightySeventhSlice

-- Lean2Sign, seventy-fourth slice (2026-12-22)
-- Recursive guard returns. Selfhost
-- unread 116 to 114.
namespace Lambek
namespace Lean2Sign

/-- Read the recursive guard definition. -/
def readRecursiveGuard (lines : List String) : Option String :=
  match lines with
  | ax :: defn :: _ =>
      let atoks := tokenize 10000 ax.toList
      let dt := tokenize 10000 defn.toList
      match atoks, dt with
      | "axiom" :: openName :: _,
        "def" :: name :: ":" :: "Nat" :: "→" :: "List" :: "Int" ::
          "→" :: "List" :: "Int" :: "|" :: "0" :: "," :: acc ::
          "=>" :: acc2 :: "|" :: n :: "+" :: "1" :: "," :: acc3 ::
          "=>" :: name2 :: n2 :: "(" :: o :: "+" :: "+" :: acc4 ::
          ")" :: [] =>
          if name == name2 && acc == acc2 && acc == acc3 &&
              acc == acc4 && n == n2 && openName == o &&
              isVarTok name && openName.endsWith "_open" then
            some s!"{name} : {n} [~{acc}] ?\n\t{n} > 0 : {name} ({n} - 1) [{(openName.take (openName.length - 5)).toString}, {acc}]\n\t{acc}"
          else none
      | _, _ => none
  | _ => none

/-- The reader with recursive guards. -/
def lean2signRecursiveGuardFull (text : String) :
    Except String String :=
  if text.contains "unread" && text.contains "_open" then
    .error "lean2sign: unread axiom present"
  else
    let lines := text.splitOn "\n"
    match lines with
    | _ :: _ :: _ :: rest =>
        match readRecursiveGuard rest with
        | some s => .ok (s ++ "\n")
        | none => lean2signCat8Full text
    | _ => lean2signCat8Full text

theorem recursive_guard_returns :
    lean2signRecursiveGuardFull (transpileFileEntrance
        "bkEmptyGo : n [~acc] ?\n\tn > 0 : bkEmptyGo (n - 1) [bkNil, acc]\n\tacc\n")
      = .ok "bkEmptyGo : n [~acc] ?\n\tn > 0 : bkEmptyGo (n - 1) [bkNil, acc]\n\tacc\n"
    := by native_decide

end Lean2Sign
end Lambek
