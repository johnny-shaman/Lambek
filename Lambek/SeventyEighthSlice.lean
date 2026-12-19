import Lambek.SeventySeventhSlice

-- Lambek, seventy-eighth slice (2026-12-19)
-- Indentation block contents: deeper lines belong to the
-- head above, and the grouped body transpiles as one
-- definition. The block is a scope made by depth.
namespace Lambek

theorem indent_block_groups :
    groupIndented ["succ :", "    [+ 1]", "succ 0"]
      = [("succ :", ["    [+ 1]"]), ("succ 0", [])]
    := by native_decide

/-- A grouped head and body read as one definition line. -/
def joinIndented (group : String × List String) : String :=
  group.1 ++ String.intercalate " " group.2

theorem indent_block_joins :
    joinIndented ("succ :", ["    [+ 1]"]) = "succ :    [+ 1]"
    := rfl

theorem indent_block_transpiles :
    transpileFileVessel (joinIndented ("succ :", ["    [+ 1]"]))
      = "def succ : Int → Int := (fun x => (x + 1))\n"
    := by native_decide

end Lambek
