import Lambek.FortySecondSlice

-- Lambek, forty-third slice (2026-12-18)
-- Literals. A bare decimal is a pure number (FPU side).
-- `0u3042` is the character あ — char and integer are different
-- births. `0x…` is an address, `0r…` a hex word, `0b…` a binary
-- word: control side. A string is a sequence of characters.
namespace Lambek

/-- Literal births, as data. -/
inductive LitKind where
  | number : LitKind
  | char : LitKind
  | address : LitKind
  | word : LitKind
  | string : LitKind
deriving DecidableEq

theorem tokenize_char :
    tokenize 100 "0u3042".toList = [Tok.charLit 0x3042]
    := by native_decide

theorem tokenize_addr :
    tokenize 100 "0x1000".toList = [Tok.addrLit 0x1000]
    := by native_decide

theorem tokenize_word :
    tokenize 100 "0b1010".toList = [Tok.wordLit 10]
    := by native_decide

/-- The character あ by code point. -/
theorem char_a :
    Char.ofNat 0x3042 = 'あ' := rfl

/-- A string is a list of characters; concat is the same layer. -/
theorem string_concat :
    "ab".toList ++ "cd".toList = "abcd".toList := rfl

#print axioms char_a
#print axioms string_concat

end Lambek
