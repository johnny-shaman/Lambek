import Lambek.ThirteenthSlice

-- Lambek, fourteenth slice (2026-12-18)
-- Ranges: `[a ~ b]` and friends. A range is a descriptor — start,
-- step, end — not a materialized list; the infinite side is never
-- built. A finite range can be read as the sequence it gathers, and
-- a map over a range fires per element, weakest context last.
namespace Lambek

/-- A range descriptor: start, step, and an end if there is one.
    `[0 ~]` has no end; nothing infinite is materialized. -/
structure RangeDesc where
  start : Int
  step : Int
  stop : Option Int

/-- Reading a finite range with step 1 as its gathered sequence.
    `[1 ~ 4]` gathers `1 2 3` (the end is the mouth it stops at). -/
def rangeSeats (a b : Nat) : Seats :=
  (List.range' a (b - a)).map (fun n => Value.val (Int.ofNat n))

theorem range_one_four :
    resolveSeats (rangeSeats 1 4) = [1, 2, 3] := rfl

/-- An empty range gathers nothing: read as a value, it is `!_`. -/
theorem range_empty :
    resolveSeats (rangeSeats 3 3) = [] := rfl

/-- A map over a range: `[+ 1,] [1 ~ 4]` is `2 3 4`. The range
    gathers first, the map — application, weakest — fires after. -/
theorem map_range :
    (resolveSeats (rangeSeats 1 4)).map (· + 1) = [2, 3, 4] := rfl

/-- Direction 1: a range descriptor as Lean text. The descriptor is
    what crosses; the sequence is rebuilt on the other side. -/
def emitRange (r : RangeDesc) : String :=
  match r.stop with
  | some b => s!"(RangeDesc.mk {r.start} {r.step} (some {b}))"
  | none => s!"(RangeDesc.mk {r.start} {r.step} none)"

set_option maxRecDepth 8192 in
theorem emitRange_example :
    emitRange ⟨1, 1, some 4⟩ = "(RangeDesc.mk 1 1 (some 4))" := rfl

set_option maxRecDepth 8192 in
theorem emitRange_open :
    emitRange ⟨0, 1, none⟩ = "(RangeDesc.mk 0 1 none)" := rfl

#print axioms range_one_four
#print axioms map_range

end Lambek
