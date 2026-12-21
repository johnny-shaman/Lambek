import Lambek.Lean2Sign.FirstSlice

-- Lean2Sign, second slice (2026-12-21)
-- Fractions: the birth comes back. An attached
-- `3/4` is born a fraction and emits as
-- `def half : Fraction := ⟨3, 4⟩`; reading that
-- back must restore the attached spelling, not a
-- division. Measured on the way in:
--   * `6/8` emits as `⟨6, 8⟩`, unreduced, so the
--     pair is the literal itself, not its value.
--   * `3/0` emits as `⟨3, 0⟩`: the trace stays,
--     common-meadow style, and comes back as
--     `3/0`.
--   * Division is not on the emit path at all:
--     `x / 2` and a bare `3 / 4` ledger as unread
--     on the Sign side, so there is no emitted
--     division for this reader to confuse with a
--     fraction. The attached/spaced distinction
--     is safe in this direction.
--   * A negative fraction does not read on the
--     Sign side (`-3/4` ledgers), so a negative
--     numerator here is refused by name rather
--     than inventing a spelling.
--   * A bare fraction name emits applied to
--     voidSign (`(half voidSign) = (half
--     voidSign)`), which belongs to the voidSign
--     slice next; this slice pins definitions.
namespace Lambek
namespace Lean2Sign

/-- Read one line, with fraction definitions.
    Everything else delegates to the first
    slice's reader. -/
def readLineFrac (line : String) :
    Except String (Option String) :=
  match tokenize 10000 line.toList with
  | ["def", name, ":", "Fraction", ":=", "⟨", a, ",", b, "⟩"] =>
      if isNumTok a && isNumTok b then
        .ok (some s!"{name} : {a}/{b}")
      else
        .error s!"lean2sign: unreadable fraction: {line}"
  | "def" :: _ :: ":" :: "Fraction" :: _ =>
      .error s!"lean2sign: fraction outside the dialect: {line}"
  | _ => readLine line

/-- The reader with fractions. -/
def lean2signFrac (text : String) : Except String String :=
  (text.splitOn "\n").foldlM
    (fun acc line =>
      (readLineFrac line).map (fun
        | some s => acc ++ s ++ "\n"
        | none => acc))
    ""

/-- The attached spelling comes back. -/
theorem fraction_birth_returns :
    lean2signFrac (transpileFileEntrance "half : 3/4\n")
      = .ok "half : 3/4\n"
    := by native_decide

/-- The triangle on a fraction definition. -/
theorem roundtrip_fraction :
    (lean2signFrac (transpileFileEntrance "half : 3/4\n")).map
        transpileFileEntrance
      = .ok (transpileFileEntrance "half : 3/4\n")
    := by native_decide

/-- The trace stays: `3/0` is not an error to
    absorb, it is a literal to carry. -/
theorem fraction_trace_stays :
    lean2signFrac (transpileFileEntrance "bad : 3/0\n")
      = .ok "bad : 3/0\n"
    := by native_decide

/-- Unreduced in, unreduced back: the pair is the
    literal, not its value. -/
theorem fraction_unreduced :
    lean2signFrac (transpileFileEntrance "six : 6/8\n")
      = .ok "six : 6/8\n"
    := by native_decide

/-- A negative numerator is refused by name: the
    Sign side does not read that spelling yet, so
    this reader does not invent one. -/
theorem fraction_negative_refused :
    lean2signFrac
        "import Lambek\nopen Lambek\nnamespace Signet\ndef neg : Fraction := ⟨-3, 4⟩\nend Signet\n"
      = .error "lean2sign: fraction outside the dialect: def neg : Fraction := ⟨-3, 4⟩"
    := by native_decide

/-- The first slice still reads through the new
    entrance. -/
theorem frac_entrance_keeps_first_slice :
    lean2signFrac (transpileFileEntrance
        "dot : x y ? x * y\nscale : k x ? k * x\ndot 2 3\nscale 4 5\n")
      = .ok "dot : x y ? x * y\nscale : k x ? k * x\ndot 2 3\nscale 4 5\n"
    := by native_decide

end Lean2Sign
end Lambek
