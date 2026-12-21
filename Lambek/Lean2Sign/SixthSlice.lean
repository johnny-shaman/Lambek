import Lambek.Lean2Sign.FifthSlice

-- Lean2Sign, sixth slice (2026-12-21)
-- List definitions: the cons form comes back
-- to the container. Measured:
--   * `g : [1 2 3]` emits `def g : List Int :=
--     (1 :: (2 :: (3 :: [])))`, and `g : []`
--     emits `def g : List Int := []`.
--   * `g : 1,2,3` is a different thing: a
--     product, `def g : Int × Int := (1, (2,
--     3))`. The comma writing is the product,
--     the container is the list; cons itself is
--     not written either way.
--   * `g : [1 !_ 3]` keeps the void element:
--     `(1 :: (voidSign :: (3 :: [])))`. Unlike
--     map and fold seats, a void inside the
--     container does not drop before emit, so
--     it comes back as written.
--   * Mapping over a named list, `[+ 2,] g`,
--     does not read on the Sign side yet.
namespace Lambek
namespace Lean2Sign

/-- Parse a cons chain of numerals and void:
    `(1 :: (voidSign :: []))` or `[]`. -/
def parseCons : Nat → List String →
    Option (List String × List String)
  | 0, _ => none
  | _ + 1, "[" :: "]" :: rest => some ([], rest)
  | fuel + 1, "(" :: elem :: ":" :: ":" :: rest =>
      if isNumTok elem || elem == "voidSign" then
        match parseCons fuel rest with
        | some (elems, ")" :: rest') =>
            some ((if elem == "voidSign" then "!_" else elem)
              :: elems, rest')
        | _ => none
      else none
  | _ + 1, _ => none

/-- Read a list definition back to the
    container. -/
def readListLine (line : String) (toks : List String) :
    Except String (Option String) :=
  match toks with
  | "def" :: name :: ":" :: "List" :: "Int" :: ":=" :: rest =>
      match parseCons 10000 rest with
      | some (elems, []) =>
          .ok (some s!"{name} : [{String.intercalate " " elems}]")
      | _ => .error s!"lean2sign: unreadable list definition: {line}"
  | _ => readFoldLine line toks

/-- The reader with list definitions. -/
def lean2signList (text : String) : Except String String :=
  (text.splitOn "\n").foldlM
    (fun acc line =>
      (readListLine line
        (collapseTypedVoid (tokenize 10000 line.toList))).map
        (fun
          | some s => acc ++ s ++ "\n"
          | none => acc))
    ""

/-- The container comes back. -/
theorem container_returns :
    lean2signList (transpileFileEntrance "g : [1 2 3]\n")
      = .ok "g : [1 2 3]\n"
    := by native_decide

theorem roundtrip_list :
    (lean2signList (transpileFileEntrance "g : [1 2 3]\n")).map
        transpileFileEntrance
      = .ok (transpileFileEntrance "g : [1 2 3]\n")
    := by native_decide

/-- The empty container comes back. -/
theorem empty_container_returns :
    lean2signList (transpileFileEntrance "g : []\n")
      = .ok "g : []\n"
    := by native_decide

/-- A void element inside the container is kept,
    unlike a void seat. -/
theorem container_void_kept :
    lean2signList (transpileFileEntrance "g : [1 !_ 3]\n")
      = .ok "g : [1 !_ 3]\n"
    := by native_decide

/-- Earlier slices still read through. -/
theorem list_entrance_keeps_earlier :
    lean2signList (transpileFileEntrance
        "dot : x y ? x * y\n[+] 1 2 3\nhalf : 3/4\n")
      = .ok "dot : x y ? x * y\n[+] 1 2 3\nhalf : 3/4\n"
    := by native_decide

end Lean2Sign
end Lambek
