import Lambek.Lean2Sign.SixtyNinthSlice
import Lambek.HundredEightyThirdSlice

-- Lean2Sign, seventieth slice (2026-12-22)
-- The guard chain contour. Lambek's
-- hundred-and-eighty-third slice reads
-- guard chains; branch bodies open by
-- name, thresholds kept. The reader
-- writes the skeleton back with branch
-- names, not inventing bodies. Selfhost
-- unread 136 to 121.
namespace Lambek
namespace Lean2Sign

/-- Read a two-guard chain skeleton. -/
def readGuardChain (lines : List String) : Option String :=
  match lines with
  | ax1 :: ax2 :: ax3 :: defn :: _ =>
      let a1 := tokenize 10000 ax1.toList
      let a2 := tokenize 10000 ax2.toList
      let a3 := tokenize 10000 ax3.toList
      let dt := tokenize 10000 defn.toList
      match a1, a2, a3, dt with
      | "axiom" :: open1 :: _,
        "axiom" :: open2 :: _,
        "axiom" :: open3 :: _,
        "def" :: name :: ":" :: "List" :: "Int" :: "→" :: "List" ::
          "Int" :: "→" :: "List" :: "Int" :: ":=" :: "fun" :: b ::
          tl :: "=>" :: "if" :: i1 :: "<" :: b2 :: "." ::
          "length" :: "then" :: o1 :: b3 :: tl2 :: "else" ::
          "if" :: i2 :: "<" :: b4 :: "." :: "length" :: "then" ::
          o2 :: b5 :: tl3 :: "else" :: o3 :: b6 :: tl4 :: [] =>
          if open1 == o1 && open2 == o2 && open3 == o3 &&
              [b2, b3, b4, b5, b6].all (· == b) &&
              [tl2, tl3, tl4].all (· == tl) &&
              isVarTok name && isNumTok i1 && isNumTok i2 &&
              [open1, open2, open3].all (·.endsWith "_open") then
            some s!"{name} : [~{b}] [~{tl}] ?\n\t{b} ' {i1} : {(open1.take (open1.length - 5)).toString} {b} {tl}\n\t{b} ' {i2} : {(open2.take (open2.length - 5)).toString} {b} {tl}\n\t{(open3.take (open3.length - 5)).toString} {b} {tl}"
          else none
      | _, _, _, _ => none
  | _ => none

/-- The reader with guard chains. -/
def lean2signGuardChainFull (text : String) :
    Except String String :=
  if text.contains "unread" && text.contains "_open" then
    .error "lean2sign: unread axiom present"
  else
    let lines := text.splitOn "\n"
    match lines with
    | _ :: _ :: _ :: rest =>
        match readGuardChain rest with
        | some s => .ok (s ++ "\n")
        | none => lean2signJoinFull text
    | _ => lean2signJoinFull text

theorem guard_chain_skeleton_returns :
    lean2signGuardChainFull (transpileFileEntrance
        "cbFwd : [~b] [~tl] ?\n\tb ' 8 : [b ' 0, tl]\n\tb ' 7 : [b ' 0, tl]\n\t[b ' 0, tl]\n")
      = .ok "cbFwd : [~b] [~tl] ?\n\tb ' 8 : cbFwd_branch8 b tl\n\tb ' 7 : cbFwd_branch7 b tl\n\tcbFwd_fallback b tl\n"
    := by native_decide

end Lean2Sign
end Lambek
