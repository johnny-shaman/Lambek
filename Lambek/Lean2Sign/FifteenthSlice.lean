import Lambek.Lean2Sign.FourteenthSlice

-- Lean2Sign, fifteenth slice (2026-12-22)
-- Nested calls and composition.
-- Measured:
--   * `h : x ? f (g x)` emits
--     `def h : Int → Int := (fun x => (f (g x)))`.
--   * `h : x ? f g x` and the point-free
--     `h : f g` both emit
--     `(fun x => (g (f x)))`: application reads
--     left to right, so f then g is g after f.
--   * The canonical writing is the left-to-right
--     composition with its seat: `(g (f x))`
--     comes back as `h : x ? f g x`, and
--     `(f (g x))` as `h : x ? g f x`. The
--     parenthesisation is Lean's; the order of
--     the arrows is Sign's.
namespace Lambek
namespace Lean2Sign

/-- Read a composition definition back to the
    left-to-right writing. -/
def readComposeLine (pending : Option (String × List String))
    (line : String) (toks : List String) :
    Except String (Option String × Option (String × List String)) :=
  match pending, toks with
  | none, "def" :: name :: ":" :: "Int" :: "→" :: "Int" :: ":=" ::
      "(" :: "fun" :: seat :: "=>" :: "(" :: outer :: "(" :: inner ::
      seat' :: ")" :: ")" :: ")" :: [] =>
      if isVarTok name && isVarTok outer && isVarTok inner &&
          isVarTok seat && seat == seat' then
        .ok (some s!"{name} : {seat} ? {inner} {outer} {seat}", none)
      else
        .error s!"lean2sign: unreadable composition: {line}"
  | _, _ => readFGLine pending line toks

/-- The reader with composition. -/
def lean2signCompose (text : String) : Except String String :=
  ((text.splitOn "\n").foldlM
    (fun (st : String × Option (String × List String)) line =>
      (readComposeLine st.2 line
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

/-- Composition comes back left to right. -/
theorem composition_returns :
    lean2signCompose (transpileFileEntrance
        "f : x ? x + 1\ng : x ? x * 2\nh : x ? f g x\nh 3\n")
      = .ok "f : x ? x + 1\ng : x ? x * 2\nh : x ? f g x\nh 3\n"
    := by native_decide

theorem roundtrip_composition :
    (lean2signCompose (transpileFileEntrance
        "f : x ? x + 1\ng : x ? x * 2\nh : x ? f g x\nh 3\n")).map
        transpileFileEntrance
      = .ok (transpileFileEntrance
        "f : x ? x + 1\ng : x ? x * 2\nh : x ? f g x\nh 3\n")
    := by native_decide

/-- The nested writing canonicalises to the
    same left-to-right form. -/
theorem nested_call_canonical :
    lean2signCompose (transpileFileEntrance
        "f : x ? x + 1\ng : x ? x * 2\nh : x ? f (g x)\nh 3\n")
      = .ok "f : x ? x + 1\ng : x ? x * 2\nh : x ? g f x\nh 3\n"
    := by native_decide

theorem roundtrip_nested_call :
    (lean2signCompose (transpileFileEntrance
        "f : x ? x + 1\ng : x ? x * 2\nh : x ? f (g x)\nh 3\n")).map
        transpileFileEntrance
      = .ok (transpileFileEntrance
        "f : x ? x + 1\ng : x ? x * 2\nh : x ? f (g x)\nh 3\n")
    := by native_decide

/-- Earlier slices still read through. -/
theorem compose_entrance_keeps_earlier :
    lean2signCompose (transpileFileEntrance
        "F : f [x ~xs] ? @f x F f xs\nF $[+ 1] 1 2 3\nhalf : 3/4\n")
      = .ok "F : f [x ~xs] ? @f x F f xs\nF $[+ 1] 1 2 3\nhalf : 3/4\n"
    := by native_decide

end Lean2Sign
end Lambek
