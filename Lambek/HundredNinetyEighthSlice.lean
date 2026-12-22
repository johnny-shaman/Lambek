import Lambek.HundredNinetySeventhSlice

-- Lambek, hundred-ninety-eighth slice (2026-12-23)
-- The `eqConsP` nested guard chain reads
-- as a named open branch.
namespace Lambek

/-- Nested guard chain reads. -/
theorem nested_guard_chain_reads :
    transpileFileEntrance
        "eqConsP : a b ?\n\ta ' 1 & b ' 1 :\n\t\t(a ' 0) = (b ' 0) : eqConsP (a ' 1) (b ' 1)\n\t\t0\n\ta ' 1 : 0\n\tb ' 1 : 0\n\t1\n"
      = "import Lambek\nopen Lambek\nnamespace Signet\naxiom eqConsP_branch_open : List Int → List Int → Int\ndef eqConsP : List Int → List Int → Int := fun a b => eqConsP_branch_open a b\nend Signet\n"
    := by native_decide

end Lambek
