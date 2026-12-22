import Lambek.HundredNinetyEighthSlice

-- Lambek, hundred-ninety-ninth slice (2026-12-23)
-- The `lexGo` pack-seat guard reads.
namespace Lambek

/-- Lex-go guard reads. -/
theorem lex_go_guard_reads :
    transpileFileEntrance
        "lexGo : [[~toks] [~tab] [~bk] ntab [~rest]] ?\n\trest ' 1 : lexDisp [toks, tab, bk, ntab, rest] (rest ' 0)\n\t[toks, tab, bk, ntab, 0]\n"
      = "import Lambek\nopen Lambek\nnamespace Signet\naxiom lexGo_branch_open : List Int → List Int → List Int → Int → List Int → List Int\naxiom lexGo_fallback_open : List Int → List Int → List Int → Int → List Int → List Int\ndef lexGo : List Int → List Int → List Int → Int → List Int → List Int := fun toks tab bk ntab rest => if 1 < rest.length then lexGo_branch_open toks tab bk ntab rest else lexGo_fallback_open toks tab bk ntab rest\nend Signet\n"
    := by native_decide

end Lambek
