import Lambek.FiftySeventhSlice

-- Lambek, fifty-eighth slice (2026-12-18)
-- 1. One reader through a whole file, indentation included:
-- deeper lines belong to the line above, gathered by depth.
namespace Lambek

/-- Group lines by indentation: a line and its deeper followers. -/
def groupIndentedFuel : Nat → List String →
    List (String × List String)
  | 0, _ => []
  | _ + 1, [] => []
  | fuel + 1, line :: rest =>
      let (children, rest') :=
        rest.span (fun l => indentDepth l > indentDepth line)
      (line, children) :: groupIndentedFuel fuel rest'

def groupIndented (lines : List String) :
    List (String × List String) :=
  groupIndentedFuel (lines.length + 1) lines

theorem group_indented_example :
    groupIndented ["succ :", "    [+ 1]", "succ 0"]
      = [("succ :", ["    [+ 1]"]), ("succ 0", [])]
    := by native_decide

end Lambek
