import Lambek.FiftiethSlice

-- Lambek, fifty-first slice (2026-12-18)
-- Grammar coverage: spread seats and the range family in text.
-- `~xs` spreads a sequence into seats; the range family
-- `~+ ~- ~* ~/ ~^` reads by its operator. Semantics were pinned
-- in earlier slices; this is the reading catching up.
namespace Lambek

/-- Parse a spread seat `~xs` from tokens. -/
def parseSpread : List Tok → Option String
  | [Tok.tilde, Tok.name name] => some name
  | _ => none

theorem parse_spread_text :
    parseSpread (tokenize 100 "~xs".toList) = some "xs"
    := by native_decide

/-- Parse a range-family form `1 ~+ 2` from tokens. -/
def parseRangeForm : List Tok → Option (Int × String × Int)
  | [Tok.num a, Tok.tilde, Tok.plus, Tok.num d] => some (a, "~+", d)
  | [Tok.num a, Tok.tilde, Tok.star, Tok.num d] => some (a, "~*", d)
  | [Tok.num a, Tok.tilde, Tok.caret, Tok.num d] => some (a, "~^", d)
  | _ => none

theorem parse_range_form_text :
    parseRangeForm (tokenize 100 "1 ~+ 2".toList) = some (1, "~+", 2)
    := by native_decide

/-- Spread: a sequence becomes its seats, absence dropping. -/
theorem spread_seats :
    resolveSeats [Value.val (1 : Int), Value.void, Value.val 3]
      = [1, 3] := rfl

/-- The range family, read as gathered sequences. -/
theorem range_family_arith :
    resolveSeats (arithSeats 1 2 3) = [1, 3, 5] := rfl

theorem range_family_geom :
    resolveSeats (geomSeats 1 2 4) = [1, 2, 4, 8] := rfl

#print axioms spread_seats
#print axioms range_family_arith
#print axioms range_family_geom

end Lambek
