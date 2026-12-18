import Lambek.NineteenthSlice

-- Lambek, twentieth slice (2026-12-18)
-- Characters and strings. A character is written `0u` followed by
-- its code point in hex (`0u3042` is あ): character and integer are
-- different births, told apart by the literal. A string is a
-- sequence of characters; gathering strings is concat, same layer
-- as every other sequence.
namespace Lambek

/-- A character value: a code point, born as a character. -/
structure CharVal where
  code : Nat

/-- `0u3042` is あ. -/
def aChar : CharVal := ⟨0x3042⟩

theorem aChar_code : aChar.code = 0x3042 := rfl

/-- A string: a sequence of characters. -/
abbrev StrVal : Type := List CharVal

/-- String gathering is concat — the coproduct layer again. -/
def concatStr (a b : StrVal) : StrVal := a ++ b

theorem concat_str_length (a b : StrVal) :
    (concatStr a b).length = a.length + b.length :=
  List.length_append

/-- Character get by position; outside is `!_` as a value. -/
def getChar : StrVal → Nat → Value Nat
  | [], _ => Value.void
  | c :: _, 0 => Value.val c.code
  | _ :: rest, i + 1 => getChar rest i

theorem get_char_first :
    getChar [aChar, ⟨0x3044⟩] 0 = Value.val 0x3042 := rfl

theorem get_char_outside :
    getChar [aChar] 5 = Value.void := rfl

/-- A character range gathers by code: あ ~ え walks the codes. -/
def charRange (a b : Nat) : StrVal :=
  (List.range' a (b - a)).map CharVal.mk

theorem char_range_length :
    (charRange 0x3042 0x3048).length = 6 := rfl

/-- Direction 1: a character as Lean text, code kept. -/
def emitChar (c : CharVal) : String :=
  s!"(CharVal.mk {c.code})"

set_option maxRecDepth 8192 in
theorem emitChar_example :
    emitChar aChar = "(CharVal.mk 12354)" := rfl

#print axioms aChar_code
#print axioms get_char_first
#print axioms char_range_length

end Lambek
