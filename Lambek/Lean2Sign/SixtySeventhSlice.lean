import Lambek.Lean2Sign.SixtySixthSlice
import Lambek.HundredEightiethSlice

-- Lean2Sign, sixty-seventh slice (2026-12-22)
-- The chunk shape returns. Lambek's
-- hundred-and-eightieth slice reads
-- `convChunk`. Denominator agreed:
-- selfhost `lexer.sn`, 307 lines, unread
-- 143 to 141.
namespace Lambek
namespace Lean2Sign

/-- Read the chunk definition. -/
def readChunk (lines : List String) : Option String :=
  match lines with
  | ax1 :: ax2 :: defn :: _ =>
      let a1 := tokenize 10000 ax1.toList
      let a2 := tokenize 10000 ax2.toList
      let dt := tokenize 10000 defn.toList
      match a1, a2, dt with
      | "axiom" :: open1 :: _,
        "axiom" :: open2 :: _,
        "def" :: name :: ":" :: "List" :: "Int" :: "→" :: "Nat" ::
          "→" :: "Nat" :: "→" :: "Int" :: "→" :: "Int" :: "→" ::
          "List" :: "Int" :: ":=" :: "fun" :: s :: i :: j :: k ::
          m :: "=>" :: o1 :: "(" :: "(" :: s2 :: "." :: "drop" ::
          i2 :: ")" :: "." :: "take" :: "(" :: j2 :: "+" :: "1" ::
          "-" :: i3 :: ")" :: ")" :: "(" :: o2 :: s3 :: k2 ::
          m2 :: ")" :: [] =>
          if open1 == o1 && open2 == o2 && s == s2 && s == s3 &&
              i == i2 && i == i3 && j == j2 && k == k2 &&
              m == m2 && isVarTok name &&
              open1.endsWith "_open" && open2.endsWith "_open" then
            some s!"{name} : [~{s}] {i} {j} {k} {m} ?\n\t{(open1.take (open1.length - 5)).toString} ({s} ' [{i} ~ {j}]) {(open2.take (open2.length - 5)).toString} {s} {k} {m}"
          else none
      | _, _, _ => none
  | _ => none

/-- The reader with chunk shapes. -/
def lean2signChunkFull (text : String) :
    Except String String :=
  if text.contains "unread" && text.contains "_open" then
    .error "lean2sign: unread axiom present"
  else
    let lines := text.splitOn "\n"
    match lines with
    | _ :: _ :: _ :: rest =>
        match readChunk rest with
        | some s => .ok (s ++ "\n")
        | none => lean2signSpanGuardFull text
    | _ => lean2signSpanGuardFull text

theorem chunk_shape_returns :
    lean2signChunkFull (transpileFileEntrance
        "convChunk : [~s] i j k m ?\n\tconvBlock (s ' [i ~ j]) convSpan s k m\n")
      = .ok "convChunk : [~s] i j k m ?\n\tconvBlock (s ' [i ~ j]) convSpan s k m\n"
    := by native_decide

end Lean2Sign
end Lambek
