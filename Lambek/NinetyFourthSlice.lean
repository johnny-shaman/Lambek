import Lambek.NinetyThirdSlice

-- Lambek, ninety-fourth slice (2026-12-20)
-- The two-seat mouth in the file path: `dot : x y ? x * y`
-- through a whole file, with header and namespace.
namespace Lambek

def parseLineNamed (toks : List Tok) : Option Line :=
  match parseTwoMouthDef toks with
  | some line => some line
  | none => parseDefVessel toks

def transpileFileFinal (text : String) : String :=
  let rawLines := splitLines text
  let lines := rawLines.filterMap
    (fun line => parseLineNamed (tokenize 1000 line.toList))
  let defined := lines.filterMap
    (fun line => match line with
                 | Line.defn name _ => some name
                 | _ => none)
  let unread := rawLines.filter
    (fun line => (parseLineNamed (tokenize 1000 line.toList)).isNone)
  "import Lambek\nnamespace Signet\n"
    ++ String.intercalate "\n" (lines.map (emitTypedLineNamed defined))
    ++ (if unread.isEmpty then "" else
          "\n-- unread lines, ledger axioms:\n"
            ++ String.intercalate "\n"
                 (unread.mapIdx (fun i _ =>
                    s!"axiom unread{i}_open : Sign Int")))
    ++ "\nend Signet\n"

theorem dot_file_final :
    transpileFileFinal "dot : x y ? x * y"
      = "import Lambek\nnamespace Signet\ndef dot : Int → Int → Int := (fun x => (fun y => (x * y)))\nend Signet\n"
    := by native_decide

end Lambek
