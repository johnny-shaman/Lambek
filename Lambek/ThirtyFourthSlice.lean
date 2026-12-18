import Lambek.ThirtyThirdSlice

-- Lambek, thirty-fourth slice (2026-12-18)
-- The whole text: a Sign program as one string, line by line,
-- transpiled to one Lean text. Definitions become `def`s, bare
-- lines become numbered sequents `sequenceN`, plain Lean
-- throughout. This is the transpiler's front door.
namespace Lambek

/-- Split program text into lines. -/
def splitLines (text : String) : List String :=
  text.splitOn "\n"

/-- Read every line; lines that do not read are dropped here and
    would be ledger entries in the full system — openness is
    written down, never silent. -/
def readProgram (text : String) : List Line :=
  (splitLines text).filterMap fun line =>
    parseLine (tokenize 1000 line.toList)

/-- Transpile a whole Sign program text to Lean text. -/
def transpileProgram (text : String) : String :=
  emitProgramLines (readProgram text)

set_option maxRecDepth 65536 in
theorem transpile_whole :
    transpileProgram "succ : [+ 1]\nsucc 0"
      = "def succ : Int → Int := (fun x => (x + 1))\ntheorem sequence0 : (succ 0) = (succ 0) := rfl\n"
      := by native_decide

set_option maxRecDepth 65536 in
theorem transpile_whole_two_bare :
    transpileProgram "succ : [+ 1]\nsucc 0\nsucc 1"
      = "def succ : Int → Int := (fun x => (x + 1))\ntheorem sequence0 : (succ 0) = (succ 0) := rfl\ntheorem sequence1 : (succ 1) = (succ 1) := rfl\n"
      := by native_decide

#print axioms transpile_whole

end Lambek
