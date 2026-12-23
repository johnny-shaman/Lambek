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

end Lambek.Transpiler
