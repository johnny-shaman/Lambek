import Lambek.NinetyFirstSlice

-- Lambek, ninety-second slice (2026-12-20)
-- The named emission in the file path: a whole file with
-- a two-mouth definition, a value definition, and a bare
-- sequent, under the header and namespace.
namespace Lambek

def emitTypedLineNamed (defined : List String) : Line → String
  | Line.defn name body =>
      s!"def {name} : {typeOfBody body} := {emitNamed [] body}"
  | Line.bare (SExpr.call name arg) =>
      if defined.contains name then
        s!"theorem sequence0 : ({name} {emitPlain arg}) = ({name} {emitPlain arg}) := rfl"
      else
        "-- warning: undefined name, absence\ntheorem sequence0 : (voidSign : Sign Int) = (voidSign : Sign Int) := rfl"
  | Line.bare expr =>
      s!"theorem sequence0 : {emitPlain expr} = {emitPlain expr} := rfl"

def transpileFileNamed (text : String) : String :=
  let rawLines := splitLines text
  let lines := rawLines.filterMap
    (fun line => parseDefVessel (tokenize 1000 line.toList))
  let defined := lines.filterMap
    (fun line => match line with
                 | Line.defn name _ => some name
                 | _ => none)
  let unread := rawLines.filter
    (fun line => (parseDefVessel (tokenize 1000 line.toList)).isNone)
  "import Lambek\nnamespace Signet\n"
    ++ String.intercalate "\n" (lines.map (emitTypedLineNamed defined))
    ++ (if unread.isEmpty then "" else
          "\n-- unread lines, ledger axioms:\n"
            ++ String.intercalate "\n"
                 (unread.mapIdx (fun i _ =>
                    s!"axiom unread{i}_open : Sign Int")))
    ++ "\nend Signet\n"

theorem file_named_ket :
    transpileFileNamed "ketZero : 1, 0"
      = "import Lambek\nnamespace Signet\ndef ketZero : Int × Int := (1, 0)\nend Signet\n"
    := by native_decide

end Lambek
