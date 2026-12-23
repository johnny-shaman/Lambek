import Lambek.TwoHundredThirtiethSlice

-- Lambek, two-hundred-thirty-first slice (2026-12-23)
-- Get in the tree parser.
namespace Lambek

/-- Get operator text. -/
theorem get_op_text :
    opText Tok.apos = none := rfl

/-- Parse get shape as application of get. -/
theorem parse_get_tree :
    parseToks [Tok.name "cell", Tok.name "headW"]
      = some (.app (.name "cell") (.name "headW")) := rfl

end Lambek
