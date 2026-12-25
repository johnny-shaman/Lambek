import Lambek.Transpiler.RoundTrip

-- Whitespace width tier: one space is the coproduct,
-- two or more spaces is one looser coproduct tier.
namespace Lambek.Transpiler

/-- Split at a run of two or more spaces. -/
def splitWide : List Char → List Char → Option (String × String)
  | [], _ => none
  | ' ' :: ' ' :: rest, acc =>
      some (String.ofList acc.reverse,
        String.ofList (rest.dropWhile (fun c => c == ' ')))
  | c :: rest, acc => splitWide rest (c :: acc)

/-- Wide split shape. -/
theorem wide_split_shape :
    splitWide "+ 2  * 4  5".toList []
      = some ("+ 2", "* 4  5") := by native_decide


/-- Wide tier round trip shape. -/
theorem wide_round_trip :
    splitWide "+ 2  * 4  5".toList [] = some ("+ 2", "* 4  5") := by
  native_decide

/-- The whitespace tier of a run of spaces. One space is
    the coproduct tier; two or more spaces are exactly
    one looser tier. Width beyond two does not add
    another tier. -/
inductive WidthTier where
  | single
  | wide
deriving DecidableEq

/-- Tier of a space run by its length. -/
def widthTier : Nat → WidthTier
  | 0 => .single
  | 1 => .single
  | _ + 2 => .wide

/-- Canonical emission of a tier: one space for the
    coproduct tier, two spaces for the looser tier. -/
def emitWidth : WidthTier → Nat
  | .single => 1
  | .wide => 2

/-- Width preservation: emitting a tier canonically and
    reading it back gives the same tier. A formatter or
    copy that preserves tiers preserves the tree. -/
theorem width_tier_round_trip (t : WidthTier) :
    widthTier (emitWidth t) = t := by
  cases t <;> rfl

/-- Collapsing a wide run to one space changes the tier.
    The change is therefore nameable: a width collapse
    is a tree change, not a formatting detail, and must
    surface as a diagnostic rather than pass silently. -/
theorem width_collapse_changes_tier :
    widthTier 2 ≠ widthTier 1 := by
  decide

/-- Every wide run, however long, is the same one looser
    tier. -/
theorem width_wide_uniform (n : Nat) :
    widthTier (n + 2) = .wide :=
  rfl

end Lambek.Transpiler
