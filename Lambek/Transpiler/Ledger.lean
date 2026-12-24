import Lambek.Transpiler.ResultAgreement

-- Ledger: open seats by name.
-- Input domain, dynamic key, IO, recursion depth.
namespace Lambek.Transpiler

/-- Open seat names. -/
def openSeats : List String :=
  ["input-domain", "dynamic-key", "io", "recursion-depth"]

/-- Four open seats. -/
theorem open_seats_count : openSeats.length = 4 := rfl

end Lambek.Transpiler
