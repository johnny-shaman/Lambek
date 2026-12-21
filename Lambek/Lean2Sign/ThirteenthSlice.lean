import Lambek.Lean2Sign.TwelfthSlice

-- Lean2Sign, thirteenth slice (2026-12-22)
-- Get: the apostrophe comes back, for lists.
-- Measured:
--   * After `xs : [1 2 3]`, `xs ' 0` emits
--     `(xs[0]?) = some 1`: Lean's optional index
--     carries the seat and the value.
--   * Out of range, `xs ' 5` collapses to the
--     typed void sequent. The get itself is lost
--     on the emit side, as with applying a
--     void-bodied function; the reader restores
--     only `!_` there and does not invent the
--     index back.
--   * Struct get does not read on this path:
--     `point ' x` after the struct definition,
--     and `p ' x` in a seat, are both unread.
--     The projection exists in the semantics;
--     its emitted shape is not here yet.
namespace Lambek
namespace Lean2Sign

/-- Read a list-get theorem line back to the
    apostrophe. -/
def readGetLine (pending : Option (String × List String))
    (line : String) (toks : List String) :
    Except String (Option String × Option (String × List String)) :=
  match pending, toks with
  | none, "theorem" :: _name :: ":" :: "(" :: xs :: "[" :: idx ::
      "]" :: "?" :: ")" :: "=" :: rhs =>
      let lhs := "(" :: xs :: "[" :: idx :: "]" :: "?" :: ")" :: []
      let rhsOk := match rhs with
        | ["some", n, ":=", "rfl"] => isNumTok n
        | ["none", ":=", "rfl"] => true
        | _ => rhs == lhs ++ [":=", "rfl"]
      if isVarTok xs && isNumTok idx && rhsOk then
        .ok (some s!"{xs} ' {idx}", none)
      else
        .error s!"lean2sign: unreadable get: {line}"
  | none, "theorem" :: _name :: ":" :: "(" :: name :: "." :: field ::
      ")" :: "=" :: rhs =>
      -- Structure projection (Lambek's
      -- hundred-and-thirty-fourth slice):
      -- `(point.x) = 3` is `point ' x`.
      let rhsOk := match rhs with
        | [n, ":=", "rfl"] => isNumTok n
        | _ => false
      if isVarTok name && isVarTok field && rhsOk then
        .ok (some s!"{name} ' {field}", none)
      else
        .error s!"lean2sign: unreadable projection: {line}"
  | none, "theorem" :: _name :: ":" :: "(" :: "(" :: name :: "." ::
      "drop" :: start :: ")" :: "." :: "take" :: count :: ")" ::
      "=" :: rhs =>
      -- Slice get (Lambek's hundred-and-
      -- thirty-seventh slice): drop/take is
      -- `g ' [start ~ end]`, end = start+count-1.
      if isVarTok name && isNumTok start && isNumTok count &&
          rhs.head? == some "[" then
        .ok (some s!"{name} ' [{start} ~ {start.toNat! + count.toNat! - 1}]",
          none)
      else
        .error s!"lean2sign: unreadable slice: {line}"
  | none, "theorem" :: _name :: ":" :: "(" :: name :: "." ::
      "drop" :: start :: ")" :: "=" :: rhs =>
      if isVarTok name && isNumTok start &&
          rhs.head? == some "[" then
        .ok (some s!"{name} ' {start}~", none)
      else
        .error s!"lean2sign: unreadable slice: {line}"
  | _, _ => readBranchLine pending line toks

/-- The reader with get. -/
def lean2signGet (text : String) : Except String String :=
  ((text.splitOn "\n").foldlM
    (fun (st : String × Option (String × List String)) line =>
      (readGetLine st.2 line
        (collapseTypedVoid (tokenize 10000 line.toList))).map
        (fun (s, pending) =>
          (match s with
           | some s => st.1 ++ s ++ "\n"
           | none => st.1, pending)))
    ("", none)).bind
    (fun st => match st.2 with
      | none => .ok st.1
      | some (sname, _) =>
          .error s!"lean2sign: definition left open: {sname}")

/-- The apostrophe comes back. -/
theorem get_returns :
    lean2signGet (transpileFileEntrance "xs : [1 2 3]\nxs ' 0\n")
      = .ok "xs : [1 2 3]\nxs ' 0\n"
    := by native_decide

theorem roundtrip_get :
    (lean2signGet
        (transpileFileEntrance "xs : [1 2 3]\nxs ' 0\n")).map
        transpileFileEntrance
      = .ok (transpileFileEntrance "xs : [1 2 3]\nxs ' 0\n")
    := by native_decide

/-- Out of range, only void comes back; the
    lost index is not invented. -/
theorem get_out_of_range_void :
    lean2signGet (transpileFileEntrance "xs : [1 2 3]\nxs ' 5\n")
      = .ok "xs : [1 2 3]\n!_\n"
    := by native_decide

/-- The projection comes back. -/
theorem projection_returns :
    lean2signGet (transpileFileEntrance
        "point : [x : 3 y : 4]\npoint ' x\n")
      = .ok "point : [x: 3 y: 4]\npoint ' x\n"
    := by native_decide

/-- The slice comes back. -/
theorem slice_returns :
    lean2signGet (transpileFileEntrance
        "g : [10 20 30]\ng ' [0 ~ 1]\n")
      = .ok "g : [10 20 30]\ng ' [0 ~ 1]\n"
    := by native_decide

theorem drop_slice_returns :
    lean2signGet (transpileFileEntrance
        "g : [10 20 30]\ng ' 1~\n")
      = .ok "g : [10 20 30]\ng ' 1~\n"
    := by native_decide

/-- Earlier slices still read through. -/
theorem get_entrance_keeps_earlier :
    lean2signGet (transpileFileEntrance
        "sum : n ?\n    n < 1 ? 0\n    n + sum (n - 1)\nsum 5\nhalf : 3/4\n")
      = .ok "sum : n ?\n    n < 1 ? 0\n    n + sum (n - 1)\nsum 5\nhalf : 3/4\n"
    := by native_decide

end Lean2Sign
end Lambek
