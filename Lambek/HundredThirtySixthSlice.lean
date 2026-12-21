import Lambek.HundredThirtyFifthSlice

-- Lambek, hundred-thirty-sixth slice (2026-12-22)
-- Literal births read in definitions: `0x` is an
-- address, `0u` a character, `0r`/`0b` a machine
-- word. The tokenizer already discriminated the
-- birth during parsing (slice 43); the file path
-- now carries it into the Lean type, so an
-- address is not a plain number and a character
-- is not an integer. Control births stay on the
-- algebra side, as slice 123 modeled.
namespace Lambek

/-- An address birth, distinct from a number. -/
structure Address where
  val : Nat
deriving DecidableEq

/-- Address, character, and word births read. -/
theorem literal_births_read :
    transpileFileEntrance "a : 0x1000\nc : 0u61\nn : 0rFF\n"
      = "import Lambek\nopen Lambek\nnamespace Signet\ndef a : Address := ⟨4096⟩\ndef c : Char := Char.ofNat 97\ndef n : UInt64 := 255\nend Signet\n"
    := by native_decide

end Lambek
