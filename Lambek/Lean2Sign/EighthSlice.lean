import Lambek.Lean2Sign.SeventhSlice

-- Lean2Sign, eighth slice (2026-12-21)
-- Struct definitions: the keys come back.
-- Measured:
--   * `point : [x: 3 y: 4]` emits two things:
--     a Lean `structure pointStruct where` with
--     a field line per key, then `def point :
--     pointStruct := { x := 3, y := 4 }`. The
--     definition name grows a `Struct` suffix
--     on the Lean side; in Sign the name is not
--     a type name, the key pairs carry the type.
--   * This is the first emitted shape that
--     spans lines, so this reader carries a
--     pending structure across lines and checks
--     the definition's keys against the fields
--     before writing anything back. A mismatch
--     is refused by name.
--   * `point ' x` after the definition does
--     not read on the Sign side yet, a void
--     field value does not read, and a bare
--     `[x: 3 y: 4]` does not read.
namespace Lambek
namespace Lean2Sign

/-- Parse `{ x := 3, y := 4 }` into key/value
    pairs. -/
def parseFields : List String →
    Option (List (String × String))
  | "{" :: rest => go rest
  | _ => none
where
  go : List String → Option (List (String × String))
    | k :: ":=" :: v :: "," :: rest =>
        if isVarTok k && isNumTok v then
          (go rest).map (fun ps => (k, v) :: ps)
        else none
    | k :: ":=" :: v :: "}" :: [] =>
        if isVarTok k && isNumTok v then some [(k, v)] else none
    | _ => none

/-- One line with a pending structure: the
    structure name and its fields so far. -/
def readStructLine (pending : Option (String × List String))
    (line : String) (toks : List String) :
    Except String (Option String × Option (String × List String)) :=
  match pending, toks with
  | none, "structure" :: sname :: "where" :: [] =>
      .ok (none, some (sname, []))
  | some (sname, fields), key :: ":" :: "Int" :: [] =>
      if isVarTok key then
        .ok (none, some (sname, fields ++ [key]))
      else
        .error s!"lean2sign: unreadable structure field: {line}"
  | some (sname, fields),
      "def" :: name :: ":" :: tname :: ":=" :: rest =>
      match parseFields rest with
      | some pairs =>
          if tname == sname && sname == name ++ "Struct" &&
              pairs.map Prod.fst == fields then
            .ok (some s!"{name} : [{String.intercalate " "
              (pairs.map (fun (k, v) => s!"{k}: {v}"))}]", none)
          else
            .error s!"lean2sign: structure fields do not match: {line}"
      | none =>
          .error s!"lean2sign: unreadable structure definition: {line}"
  | some _, _ =>
      .error s!"lean2sign: structure left open: {line}"
  | none, _ =>
      (readPairLine line toks).map (fun s => (s, none))

/-- The reader with struct definitions. -/
def lean2signStruct (text : String) : Except String String :=
  ((text.splitOn "\n").foldlM
    (fun (st : String × Option (String × List String)) line =>
      (readStructLine st.2 line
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

/-- The keys come back. -/
theorem struct_keys_return :
    lean2signStruct (transpileFileEntrance "point : [x: 3 y: 4]\n")
      = .ok "point : [x: 3 y: 4]\n"
    := by native_decide

theorem roundtrip_struct :
    (lean2signStruct
        (transpileFileEntrance "point : [x: 3 y: 4]\n")).map
        transpileFileEntrance
      = .ok (transpileFileEntrance "point : [x: 3 y: 4]\n")
    := by native_decide

/-- One field reads the same way. -/
theorem struct_one_field :
    lean2signStruct (transpileFileEntrance "point : [x: 3]\n")
      = .ok "point : [x: 3]\n"
    := by native_decide

/-- Fields that do not match the definition are
    refused by name. -/
theorem struct_mismatch_refused :
    lean2signStruct
        "structure pointStruct where\n  x : Int\n  y : Int\ndef point : pointStruct := { x := 3 }\n"
      = .error "lean2sign: structure fields do not match: def point : pointStruct := { x := 3 }"
    := by native_decide

/-- Earlier slices still read through. -/
theorem struct_entrance_keeps_earlier :
    lean2signStruct (transpileFileEntrance
        "p : 3, 4\ng : [1 2 3]\nhalf : 3/4\n")
      = .ok "p : 3, 4\ng : [1 2 3]\nhalf : 3/4\n"
    := by native_decide

end Lean2Sign
end Lambek
