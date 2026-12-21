import Lambek.HundredFortySecondSlice

-- Lambek, hundred-forty-third slice (2026-12-22)
-- An indented body keeps its call: `f : x ?` with
-- `x + 1` deeper emitted the definition but the
-- later `f 3` fell to undefined absence, because
-- definitions were collected from raw lines only.
-- Joined single-deeper lines now enter the
-- definition table, so the call carries its value.
namespace Lambek

/-- Indented body, call carries the value. -/
theorem indented_body_call_reads :
    transpileFileEntrance "f : x ?\n    x + 1\nf 3\n"
      = "import Lambek\nopen Lambek\nnamespace Signet\ndef f : Int → Int := (fun x => (x + 1))\ntheorem sequence0 : (f 3) = 4 := rfl\nend Signet\n"
    := by native_decide

end Lambek
