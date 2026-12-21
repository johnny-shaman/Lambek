import Lambek.Lean2Sign.TenthSlice

-- Lean2Sign, eleventh slice (2026-12-21)
-- String definitions: the quotes come back.
-- Measured:
--   * `s : "abc"` emits `def s : String :=
--     "abc"`, empty and spaced and non-ASCII
--     contents likewise.
--   * This reader works on the raw line here,
--     not tokens: tokenising would lose the
--     space inside `"a b"`, and the contents
--     are the literal's birth, not to be
--     rebuilt from pieces.
--   * A bare `"abc"`, a character `c : /a` and
--     `c : 0u61` do not read on this emit path.
--     The character's birth is recorded in the
--     semantics but has no emitted shape here
--     yet; that contour is the finding.
namespace Lambek
namespace Lean2Sign

/-- Read a string definition from the raw line:
    `def s : String := "a b"`. -/
def readStringLine (pending : Option (String × List String))
    (line : String) (toks : List String) :
    Except String (Option String × Option (String × List String)) :=
  match pending with
  | none =>
      match line.splitOn " : String := \"" with
      | [pre, rest] =>
          match pre.splitOn "def ", rest.toList.reverse with
          | ["", name], '"' :: contentRev =>
              if isVarTok name then
                .ok (some s!"{name} : \"{String.ofList
                  contentRev.reverse}\"", none)
              else
                .error s!"lean2sign: unreadable string definition: {line}"
          | _, _ =>
              .error s!"lean2sign: unreadable string definition: {line}"
      | _ => readChainLine pending line toks
  | some _ => readChainLine pending line toks

/-- The reader with string definitions. -/
def lean2signString (text : String) : Except String String :=
  ((text.splitOn "\n").foldlM
    (fun (st : String × Option (String × List String)) line =>
      (readStringLine st.2 line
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

/-- The quotes come back. -/
theorem string_returns :
    lean2signString (transpileFileEntrance "s : \"abc\"\n")
      = .ok "s : \"abc\"\n"
    := by native_decide

theorem roundtrip_string :
    (lean2signString (transpileFileEntrance "s : \"abc\"\n")).map
        transpileFileEntrance
      = .ok (transpileFileEntrance "s : \"abc\"\n")
    := by native_decide

/-- The space inside the literal survives. -/
theorem string_space_kept :
    lean2signString (transpileFileEntrance "s : \"a b\"\n")
      = .ok "s : \"a b\"\n"
    := by native_decide

/-- Empty and non-ASCII contents read the same
    way. -/
theorem string_empty_and_unicode :
    lean2signString (transpileFileEntrance "s : \"\"\nt : \"あ\"\n")
      = .ok "s : \"\"\nt : \"あ\"\n"
    := by native_decide

/-- Earlier slices still read through. -/
theorem string_entrance_keeps_earlier :
    lean2signString (transpileFileEntrance
        "1 < 2 < 3\n[1 ~ 4]\nhalf : 3/4\n")
      = .ok "1 < 2 < 3\n[1 ~ 4]\nhalf : 3/4\n"
    := by native_decide

end Lean2Sign
end Lambek
