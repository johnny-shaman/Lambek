import Lambek.Lean2Sign.FiftyFourthSlice
import Lambek.HundredSixtySeventhSlice

-- Lean2Sign, fifty-fifth slice (2026-12-22)
-- The nested seat's contour. Lambek's
-- hundred-and-sixty-seventh slice reads
-- `convJoin : [[~cells] [~rest] ~x] [~tl] ?`;
-- emit is the same two-List-seat def as a
-- plain multi-seat, so the inner
-- destructuring is lost and the reader
-- returns the plain multi-seat writing.
-- That loss is pinned, not hidden. On
-- `lexer.sn` unread stayed 76.
namespace Lambek
namespace Lean2Sign

theorem nested_seat_canonicalises :
    lean2signMultiSeatFull (transpileFileEntrance
        "convJoin : [[~cells] [~rest] ~x] [~tl] ?\n\tcells\n")
      = .ok "convJoin : [~cells] [~tl] ?\n\tcells\n"
    := by native_decide

end Lean2Sign
end Lambek
