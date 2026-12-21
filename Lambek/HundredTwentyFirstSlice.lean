import Lambek.HundredTwentiethSlice

-- Lambek, hundred-twenty-first slice (2026-12-21)
-- Bare lines carry their evaluated value, generally:
-- an arithmetic line like `3 + 4 * 2` reads by tier
-- (multiplication binds tighter than addition) and
-- the sequent puts 11 on the right. Parentheses
-- group. A line that does not read whole still
-- ledgers; the value is never guessed.
namespace Lambek

/-- Parse an arithmetic factor: literal or group. -/
def parseArithFactor : Nat → List Tok →
    Option (String × Int × List Tok)
  | 0, _ => none
  | _ + 1, Tok.num n :: rest => some (s!"{n}", n, rest)
  | fuel + 1, Tok.lparen :: rest =>
      match parseArithExpr fuel rest with
      | some (str, value, Tok.rparen :: rest') =>
          some (s!"({str})", value, rest')
      | _ => none
  | _ + 1, _ => none
where
  /-- Parse a power of factors (slice 135). -/
  parseArithPower : Nat → List Tok →
      Option (String × Int × List Tok)
    | 0, _ => none
    | fuel + 1, toks =>
        match parseArithFactor fuel toks with
        | some (str, value, Tok.caret :: rest) =>
            match parseArithPower fuel rest with
            | some (str', value', rest') =>
                if value' ≥ 0 then
                  some (s!"({str} ^ {str'})",
                    value ^ value'.toNat, rest')
                else none
            | none => none
        | other => other
  /-- Parse a product of factors. -/
  parseArithTerm : Nat → List Tok →
      Option (String × Int × List Tok)
    | 0, _ => none
    | fuel + 1, toks =>
        match parseArithPower fuel toks with
        | some (str, value, Tok.star :: rest) =>
            match parseArithTerm fuel rest with
            | some (str', value', rest') =>
                some (s!"({str} * {str'})", value * value', rest')
            | none => none
        | other => other
  /-- Parse a sum of terms. -/
  parseArithExpr : Nat → List Tok →
      Option (String × Int × List Tok)
    | 0, _ => none
    | fuel + 1, toks =>
        match parseArithTerm fuel toks with
        | some (str, value, Tok.plus :: rest) =>
            match parseArithExpr fuel rest with
            | some (str', value', rest') =>
                some (s!"({str} + {str'})", value + value', rest')
            | none => none
        | some (str, value, Tok.minus :: rest) =>
            match parseArithExpr fuel rest with
            | some (str', value', rest') =>
                some (s!"({str} - {str'})", value - value', rest')
            | none => none
        | other => other

/-- A whole arithmetic line, read whole. -/
def parseBareArith (toks : List Tok) : Option (String × Int) :=
  match parseArithFactor.parseArithExpr 100 toks with
  | some (str, value, []) =>
      if toks.length ≥ 3 then some (str, value) else none
  | _ => none

/-- Emit groups, arithmetic bare lines carrying values. -/
def emitArithGroups (defs : List (String × SExpr))
    (kinds : List (String × String)) :
    Nat → List (String × List String) → List String
  | _, [] => []
  | n, (head, []) :: rest =>
      match parseBareArith (tokenize 1000 head.toList) with
      | some (str, value) =>
        s!"theorem sequence{n} : {str} = {value} := rfl"
          :: emitArithGroups defs kinds (n + 1) rest
      | none =>
        let (out, n') := emitBranchGroup defs kinds n (head, [])
        out ++ emitArithGroups defs kinds n' rest
  | n, group :: rest =>
      let (out, n') := emitBranchGroup defs kinds n group
      out ++ emitArithGroups defs kinds n' rest

/-- The arithmetic bare-line file path. -/
def transpileFileArith (text : String) : String :=
  let rawLines := splitLines text
  let defs := rawLines.filterMap (fun raw =>
    match parseSubBody (tokenize 1000 raw.toList) with
    | some entry => some entry
    | none =>
    match parseLinePointFree (tokenize 1000 raw.toList) with
    | some (Line.defn name body) => some (name, body)
    | _ => none)
  "import Lambek\nopen Lambek\nnamespace Signet\n"
    ++ String.intercalate "\n"
        (emitArithGroups defs
          (branchKinds (groupIndented rawLines)) 0
          (groupIndented rawLines))
    ++ "\nend Signet\n"

/-- Tier reading, value on the right. -/
theorem arith_bare_reads :
    transpileFileArith "3 + 4 * 2\n"
      = "import Lambek\nopen Lambek\nnamespace Signet\ntheorem sequence0 : (3 + (4 * 2)) = 11 := rfl\nend Signet\n"
    := by native_decide

/-- Parentheses group before the tier. -/
theorem arith_paren_reads :
    transpileFileArith "(3 + 4) * 2\n"
      = "import Lambek\nopen Lambek\nnamespace Signet\ntheorem sequence0 : (((3 + 4)) * 2) = 14 := rfl\nend Signet\n"
    := by native_decide

end Lambek
