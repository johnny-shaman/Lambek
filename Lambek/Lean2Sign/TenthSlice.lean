import Lambek.Lean2Sign.NinthSlice

-- Lean2Sign, tenth slice (2026-12-21)
-- Comparison chains: the middle comes back.
-- Measured:
--   * `1 < 2 < 3` emits `(chainMid 1 2 3) =
--     some 2`: the chain takes the middle when
--     it holds, in the Sign reading.
--   * A broken chain `1 < 3 < 2` emits
--     `(chainMid 1 3 2) = none`, and `0 < 0 < 5`
--     likewise: absence, the false face of
--     void, without the void spelling.
--   * Only the strict three-term chain reads
--     on this emit path. A single `1 < 2`,
--     `1 <= 2 <= 3`, `3 > 2 > 1`, `0 <= 0 < 5`
--     and `3 == 3` are all unread here, though
--     the semantics has both domains. The
--     contour is the finding; the reader does
--     not invent the missing spellings.
--   * The `some` value must be the middle term:
--     anything else is refused by name.
namespace Lambek
namespace Lean2Sign

/-- Read a `chainMid` theorem line back to the
    chain. -/
def readChainLine (pending : Option (String × List String))
    (line : String) (toks : List String) :
    Except String (Option String × Option (String × List String)) :=
  match pending, toks with
  | none, "theorem" :: _name :: ":" :: "(" :: "chainMid" ::
      a :: b :: c :: ")" :: "=" :: rhs =>
      let lhs := "(" :: "chainMid" :: a :: b :: c :: ")" :: []
      let rhsOk := match rhs with
        | ["some", n, ":=", "rfl"] => n == b
        | ["none", ":=", "rfl"] => true
        | _ => rhs == lhs ++ [":=", "rfl"]
      if isNumTok a && isNumTok b && isNumTok c && rhsOk then
        .ok (some s!"{a} < {b} < {c}", none)
      else
        .error s!"lean2sign: unreadable chain: {line}"
  | none, "theorem" :: _name :: ":" :: "(" :: fn :: a :: b :: ")" ::
      "=" :: rhs =>
      -- Single comparisons and `&` (Lambek's
      -- hundred-and-thirty-ninth slice).
      let op := match fn with
        | "leSign" => some "<="
        | "eqSign" => some "=="
        | "gtSign" => some ">"
        | "ltSign" => some "<"
        | "geSign" => some ">="
        | _ => none
      match op with
      | some o =>
          if isNumTok a && isNumTok b && rhs.head? == some "Value" then
            .ok (some s!"{a} {o} {b}", none)
          else
            .error s!"lean2sign: unreadable comparison: {line}"
      | none => readRangeLine pending line toks
  | none, "theorem" :: _name :: ":" :: "(" :: "andSign" :: "(" ::
      "Value" :: "." :: "val" :: a :: ")" :: "(" :: "Value" :: "." ::
      "val" :: b :: ")" :: ")" :: "=" :: rhs =>
      if isNumTok a && isNumTok b && rhs.head? == some "Value" then
        .ok (some s!"{a} & {b}", none)
      else
        .error s!"lean2sign: unreadable and: {line}"
  | _, _ => readRangeLine pending line toks

/-- The reader with comparison chains. -/
def lean2signChain (text : String) : Except String String :=
  ((text.splitOn "\n").foldlM
    (fun (st : String × Option (String × List String)) line =>
      (readChainLine st.2 line
        (collapseTypedVoid (tokenize 10000 line.toList))).map
        (fun (s, pending) =>
          (match s with
           | some s => st.1 ++ s ++ "\n"
           | none => st.1, pending)))
    ("", none)).bind
    (fun st => match st.2 with
      | none => .ok st.1
      | some (sname, _) =>
          .error s!"lean2sign: structure left open: {sname}")

/-- The chain comes back. -/
theorem chain_returns :
    lean2signChain (transpileFileEntrance "1 < 2 < 3\n")
      = .ok "1 < 2 < 3\n"
    := by native_decide

theorem roundtrip_chain :
    (lean2signChain (transpileFileEntrance "1 < 2 < 3\n")).map
        transpileFileEntrance
      = .ok (transpileFileEntrance "1 < 2 < 3\n")
    := by native_decide

theorem le_returns :
    lean2signChain (transpileFileEntrance "1 <= 2\n")
      = .ok "1 <= 2\n"
    := by native_decide

theorem eq_returns :
    lean2signChain (transpileFileEntrance "3 == 3\n")
      = .ok "3 == 3\n"
    := by native_decide

theorem and_returns :
    lean2signChain (transpileFileEntrance "3 & 4\n")
      = .ok "3 & 4\n"
    := by native_decide

theorem lt_returns :
    lean2signChain (transpileFileEntrance "1 < 2\n")
      = .ok "1 < 2\n"
    := by native_decide

/-- A broken chain comes back as written; its
    absence is on the value side. -/
theorem chain_broken_returns :
    lean2signChain (transpileFileEntrance "1 < 3 < 2\n")
      = .ok "1 < 3 < 2\n"
    := by native_decide

/-- A `some` that is not the middle is refused
    by name. -/
theorem chain_wrong_middle_refused :
    lean2signChain
        "theorem sequence0 : (chainMid 1 2 3) = some 9 := rfl\n"
      = .error "lean2sign: unreadable chain: theorem sequence0 : (chainMid 1 2 3) = some 9 := rfl"
    := by native_decide

/-- Earlier slices still read through. -/
theorem chain_entrance_keeps_earlier :
    lean2signChain (transpileFileEntrance
        "[1 ~ 4]\npoint : [x: 3 y: 4]\nhalf : 3/4\n")
      = .ok "[1 ~ 4]\npoint : [x: 3 y: 4]\nhalf : 3/4\n"
    := by native_decide

end Lean2Sign
end Lambek
