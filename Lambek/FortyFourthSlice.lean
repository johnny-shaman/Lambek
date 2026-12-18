import Lambek.FortyThirdSlice

-- Lambek, forty-fourth slice (2026-12-18)
-- String literals: `"abc"` is a sequence of characters, one
-- seat per character, resolving like any sequence. Concatenation
-- is adjacency at the same layer.
namespace Lambek

theorem tokenize_string :
    tokenize 100 "\"abc\"".toList = [Tok.stringLit "abc"]
    := by native_decide

/-- A string as seats: characters in order. -/
theorem string_seats :
    "abc".toList = ['a', 'b', 'c'] := rfl

#print axioms string_seats

end Lambek
