import Lambek.HundredTwentyEighthSlice

-- Lambek, hundred-twenty-ninth slice (2026-12-21)
-- The reverse-compiler board measured a numbering
-- split: the unified entrance counted definition
-- lines into sequent numbers. Sequents number
-- sequents only. The entrance renumbers its
-- theorems in order, whatever the inner path
-- counted.
namespace Lambek

/-- Renumber `theorem sequenceN` lines in order. -/
def renumberSequents : Nat → List String → List String
  | _, [] => []
  | n, line :: rest =>
      if line.startsWith "theorem sequence" then
        match line.splitOn " : " with
        | _ :: tail =>
          ("theorem sequence" ++ toString n ++ " : "
            ++ String.intercalate " : " tail)
            :: renumberSequents (n + 1) rest
        | [] => line :: renumberSequents n rest
      else line :: renumberSequents n rest

/-- The entrance, with sequents numbering sequents. -/
def transpileFileEntrance (text : String) : String :=
  String.intercalate "\n"
    (renumberSequents 0 (splitLines (transpileFileMain text)))

/-- Definitions do not consume sequent numbers. -/
theorem sequents_number_sequents :
    transpileFileEntrance
        "dot : x y ? x * y\nscale : k x ? k * x\ndot 2 3\nscale 4 5\n"
      = "import Lambek\nopen Lambek\nnamespace Signet\ndef dot : Int → Int → Int := (fun x => (fun y => (x * y)))\ndef scale : Int → Int → Int := (fun k => (fun x => (k * x)))\ntheorem sequence0 : (dot 2 3) = 6 := rfl\ntheorem sequence1 : (scale 4 5) = 20 := rfl\nend Signet\n"
    := by native_decide

end Lambek
