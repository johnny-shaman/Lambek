import Lambek.EightyEighthSlice

-- Lambek, eighty-ninth slice (2026-12-20)
-- Wiring the corrections into the file path itself:
-- header `import Lambek`, namespace, typed definitions,
-- undefined names as typed absence, and a line that does
-- not read becomes a ledger axiom, never silently dropped
-- (the fraction literal included).
namespace Lambek

def emitTypedLine (defined : List String) : Line → String
  | Line.defn name body => emitTypedDef name body
  | Line.bare (SExpr.call name arg) =>
      if defined.contains name then
        s!"theorem sequence0 : ({name} {emitPlain arg}) = ({name} {emitPlain arg}) := rfl"
      else
        "-- warning: undefined name, absence\ntheorem sequence0 : (voidSign : Sign Int) = (voidSign : Sign Int) := rfl"
  | Line.bare expr =>
      s!"theorem sequence0 : {emitPlain expr} = {emitPlain expr} := rfl"

def transpileFileTyped (text : String) : String :=
  let rawLines := splitLines text
  let lines := rawLines.filterMap
    (fun line => parseDefVessel (tokenize 1000 line.toList))
  let unread := rawLines.filter
    (fun line => (parseDefVessel (tokenize 1000 line.toList)).isNone)
  let defined := lines.filterMap
    (fun line => match line with
                 | Line.defn name _ => some name
                 | _ => none)
  "import Lambek\nnamespace Signet\n"
    ++ String.intercalate "\n" (lines.map (emitTypedLine defined))
    ++ (if unread.isEmpty then "" else
          "\n-- unread lines, ledger axioms:\n"
            ++ String.intercalate "\n"
                 (unread.mapIdx (fun i _ =>
                    s!"axiom unread{i}_open : Sign Int")))
    ++ "\nend Signet\n"

theorem file_typed_ket :
    transpileFileTyped "ketZero : 1, 0"
      = "import Lambek\nnamespace Signet\ndef ketZero : Int × Int := (1, 0)\nend Signet\n"
    := by native_decide

theorem file_undefined_typed_void :
    transpileFileTyped "succ 0"
      = "import Lambek\nnamespace Signet\n-- warning: undefined name, absence\ntheorem sequence0 : (voidSign : Sign Int) = (voidSign : Sign Int) := rfl\nend Signet\n"
    := by native_decide

theorem fraction_not_dropped :
    transpileFileTyped "alpha : 3/4"
      = "import Lambek\nnamespace Signet\n\n-- unread lines, ledger axioms:\naxiom unread0_open : Sign Int\nend Signet\n"
    := by native_decide

end Lambek
