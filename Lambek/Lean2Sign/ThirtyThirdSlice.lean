import Lambek.Lean2Sign.ThirtySecondSlice
import Lambek.HundredThirtySixthSlice

-- Lean2Sign, thirty-third slice (2026-12-22)
-- Literal birth returns. Lambek's hundred-
-- and-thirty-sixth slice reads the prefix
-- family: `0x` Address, `0u` Char, `0r`/`0b`
-- UInt64. Measured emit:
--   `a : 0x1000` -> `def a : Address := ⟨4096⟩`
--   `c : 0u61`   -> `def c : Char := Char.ofNat 97`
--   `n : 0rFF`   -> `def n : UInt64 := 255`
--   `b : 0b101`  -> `def b : UInt64 := 5`
-- The value crosses in decimal, so the
-- reader writes the birth back in hex.
-- `0r` and `0b` share one emitted shape, so
-- the canonical writing is `0r`; which of
-- the two was written is lost on the emit
-- side and not invented back.
namespace Lambek
namespace Lean2Sign

/-- Decimal token to uppercase hex. -/
def toHex (n : Nat) : String :=
  if n == 0 then "0"
  else
    let digits := "0123456789ABCDEF".toList
    let rec go : Nat → Nat → String
      | 0, _ => ""
      | fuel + 1, m =>
          if m == 0 then ""
          else go fuel (m / 16) ++
            String.singleton (digits.getD (m % 16) '0')
    go 64 n

/-- Read a literal-birth definition line. -/
def readBirthLine (line : String) :
    Except String (Option String) :=
  let toks := collapseTypedVoid (tokenize 10000 line.toList)
  match toks with
  | "def" :: name :: ":" :: "Address" :: ":=" ::
      "⟨" :: v :: "⟩" :: [] =>
      if isVarTok name && isNumTok v then
        .ok (some s!"{name} : 0x{toHex v.toNat!}")
      else .error s!"lean2sign: unreadable birth: {line}"
  | "def" :: name :: ":" :: "Char" :: ":=" ::
      "Char" :: "." :: "ofNat" :: v :: [] =>
      if isVarTok name && isNumTok v then
        .ok (some s!"{name} : 0u{toHex v.toNat!}")
      else .error s!"lean2sign: unreadable birth: {line}"
  | "def" :: name :: ":" :: "UInt64" :: ":=" :: v :: [] =>
      if isVarTok name && isNumTok v then
        .ok (some s!"{name} : 0r{toHex v.toNat!}")
      else .error s!"lean2sign: unreadable birth: {line}"
  | _ => .ok none

/-- The reader with literal birth: birth
    lines first, the rest through the
    earlier entrance line by line is not
    possible (pending state), so whole-text
    fallback when no birth line is present,
    and per-line joining otherwise. -/
def lean2signBirthFull (text : String) :
    Except String String :=
  let lines := text.splitOn "\n"
  if lines.all (fun l =>
      (readBirthLine l).toOption.join.isNone) then
    lean2signPowFix text
  else
    lines.foldlM
      (fun acc line =>
        match readBirthLine line with
        | .ok (some s) => .ok (acc ++ s ++ "\n")
        | .ok none =>
            if line == "import Lambek" || line == "open Lambek" ||
                line == "namespace Signet" || line == "end Signet" ||
                line == "" then
              .ok acc
            else
              (lean2signPowFix
                ("import Lambek\nopen Lambek\nnamespace Signet\n" ++
                  line ++ "\nend Signet\n")).map (acc ++ ·)
        | .error e => .error e)
      ""

theorem address_birth_returns :
    lean2signBirthFull (transpileFileEntrance "a : 0x1000\n")
      = .ok "a : 0x1000\n"
    := by native_decide

theorem char_birth_returns :
    lean2signBirthFull (transpileFileEntrance "c : 0u61\n")
      = .ok "c : 0u61\n"
    := by native_decide

theorem uint_birth_returns :
    lean2signBirthFull (transpileFileEntrance "n : 0rFF\n")
      = .ok "n : 0rFF\n"
    := by native_decide

/-- Binary birth canonicalises to hex birth:
    the distinction is lost emit-side. -/
theorem binary_birth_canonical :
    lean2signBirthFull (transpileFileEntrance "b : 0b101\n")
      = .ok "b : 0r5\n"
    := by native_decide

theorem birth_entrance_keeps_earlier :
    lean2signBirthFull (transpileFileEntrance "half : 3/4\n")
      = .ok "half : 3/4\n"
    := by native_decide

end Lean2Sign
end Lambek
