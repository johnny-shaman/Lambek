import Lambek.HundredSeventySixthSlice

-- Lambek, hundred-seventy-seventh slice (2026-12-22)
-- A cons-container body reads:
-- `pairOf : a b ? [a, b]`.
namespace Lambek

/-- Cons container reads, both ways. -/
theorem cons_container_reads :
    transpileFileEntrance
        "pairOf : a b ?\n\t[a, b]\npairOf 1 2\n"
      = "import Lambek\nopen Lambek\nnamespace Signet\ndef pairOf : Int → Int → List Int := fun a b => [a, b]\ntheorem sequence0 : (pairOf 1 2) = [1, 2] := rfl\nend Signet\n"
    := by native_decide

end Lambek
