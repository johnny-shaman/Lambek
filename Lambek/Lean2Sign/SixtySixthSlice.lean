import Lambek.Lean2Sign.SixtyFifthSlice
import Lambek.HundredSeventyNinthSlice

-- Lean2Sign, sixty-sixth slice (2026-12-22)
-- The span guard returns. Lambek's
-- hundred-and-seventy-ninth slice reads
-- the `convSpan` shape. On
-- `probes/modular/lexer.sn` unread is 76
-- by direct count of `unread` in emit.
namespace Lambek
namespace Lean2Sign

/-- Read the span guard definition. -/
def readSpanGuard (lines : List String) : Option String :=
  match lines with
  | ax1 :: ax2 :: defn :: _ =>
      let a1 := tokenize 10000 ax1.toList
      let a2 := tokenize 10000 ax2.toList
      let dt := tokenize 10000 defn.toList
      match a1, a2, dt with
      | "axiom" :: open1 :: _,
        "axiom" :: open2 :: _,
        "def" :: name :: ":" :: "List" :: "Int" :: "→" :: "Int" ::
          "→" :: "Int" :: "→" :: "List" :: "Int" :: ":=" ::
          "fun" :: s :: i :: n :: "=>" :: "if" :: n2 :: ">" ::
          k :: "then" :: o1 :: s2 :: i2 :: "(" :: i3 :: "+" ::
          a :: ")" :: "(" :: i4 :: "+" :: b :: ")" :: "(" ::
          n3 :: "-" :: c :: ")" :: "else" :: o2 :: s3 :: i5 ::
          "(" :: i6 :: "+" :: n4 :: "-" :: "1" :: ")" :: [] =>
          if open1 == o1 && open2 == o2 && s == s2 && s == s3 &&
              i == i2 && i == i3 && i == i4 && i == i5 &&
              i == i6 && n == n2 && n == n3 && n == n4 &&
              isVarTok name && [k, a, b, c].all isNumTok &&
              open1.endsWith "_open" && open2.endsWith "_open" then
            some s!"{name} : [~{s}] {i} {n} ?\n\t{n} > {k} : {(open1.take (open1.length - 5)).toString} {s} {i} ({i} + {a}) ({i} + {b}) ({n} - {c})\n\t{(open2.take (open2.length - 5)).toString} {s} {i} ({i} + {n} - 1)"
          else none
      | _, _, _ => none
  | _ => none

/-- The reader with span guards. -/
def lean2signSpanGuardFull (text : String) :
    Except String String :=
  if text.contains "unread" && text.contains "_open" then
    .error "lean2sign: unread axiom present"
  else
    let lines := text.splitOn "\n"
    match lines with
    | _ :: _ :: _ :: rest =>
        match readSpanGuard rest with
        | some s => .ok (s ++ "\n")
        | none => lean2signSliceArgFull text
    | _ => lean2signSliceArgFull text

theorem span_guard_returns :
    lean2signSpanGuardFull (transpileFileEntrance
        "convSpan : [~s] i n ?\n\tn > 512 : convChunk s i (i + 511) (i + 512) (n - 512)\n\tconvLast s i (i + n - 1)\n")
      = .ok "convSpan : [~s] i n ?\n\tn > 512 : convChunk s i (i + 511) (i + 512) (n - 512)\n\tconvLast s i (i + n - 1)\n"
    := by native_decide

end Lean2Sign
end Lambek
