import Lambek.Lean2Sign.FiftyThirdSlice
import Lambek.HundredSixtySixthSlice

-- Lean2Sign, fifty-fourth slice (2026-12-22)
-- The guarded call branch returns. Lambek's
-- hundred-and-sixty-sixth slice reads the
-- `convGo` shape; branch calls open by name.
-- On `lexer.sn` unread stayed 76: the real
-- branch bodies carry get/slice arguments,
-- not plain seats and numerals yet.
namespace Lambek
namespace Lean2Sign

/-- Read a guarded call branch from its lines. -/
def readGuardCall (lines : List String) : Option String :=
  match lines with
  | ax1 :: ax2 :: defn :: _ =>
      let a1 := tokenize 10000 ax1.toList
      let a2 := tokenize 10000 ax2.toList
      let dt := tokenize 10000 defn.toList
      match a1, a2, dt with
      | "axiom" :: open1 :: _,
        "axiom" :: open2 :: _,
        "def" :: name :: ":" :: "List" :: "Int" :: "→" :: "List" ::
          "Int" :: ":=" :: "fun" :: s :: "=>" :: "if" :: idx ::
          "<" :: s2 :: "." :: "length" :: "then" :: o1 :: s3 ::
          n1 :: s4 :: "." :: "length" :: "else" :: o2 :: s5 ::
          n2 :: [] =>
          if open1 == o1 && open2 == o2 && s == s2 && s == s3 &&
              s == s4 && s == s5 && isVarTok name &&
              isNumTok idx && isNumTok n1 && isNumTok n2 &&
              open1.endsWith "_open" && open2.endsWith "_open" then
            some s!"{name} : [~{s}] ?\n\t{s} ' {idx} : {(open1.take (open1.length - 5)).toString} {s} {n1} (len {s})\n\t{(open2.take (open2.length - 5)).toString} {s} {n2}"
          else none
      | _, _, _ => none
  | _ => none

/-- The reader with guarded call branches. -/
def lean2signGuardCallFull (text : String) :
    Except String String :=
  let lines := text.splitOn "\n"
  match lines with
  | _ :: _ :: _ :: rest =>
      match readGuardCall rest with
      | some s => .ok (s ++ "\n")
      | none => lean2signHashFull text
  | _ => lean2signHashFull text

theorem guard_call_branch_returns :
    lean2signGuardCallFull (transpileFileEntrance
        "convGo : [~s] ?\n\ts ' 512 : convSpan s 0 (len s)\n\tconvBlock s 0\n")
      = .ok "convGo : [~s] ?\n\ts ' 512 : convSpan s 0 (len s)\n\tconvBlock s 0\n"
    := by native_decide

end Lean2Sign
end Lambek
