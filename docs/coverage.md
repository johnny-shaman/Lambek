# Coverage

Sign has no further extension coming; what remains is library
definitions. So covering ordinary Sign is covering the language.
The transpiler itself is mostly erasure: Sign types erase to Lean
types, closed parts emit as plain Lean, and the Sign layer shows
only where absence (`!_`) does.

## Covered

- Definitions: first wins, snapshot, name/content exchangeable
- Mouths `x? …`, parenthesized references `(x y)? …`, defaults
- Point-free arrows `[+ n]`, composition, application weakest
  (spec reading: `f 3 + 1` is `f (3 + 1)`)
- Coproduct sequences by adjacency, resolution, `!_` seats drop
- Products `a, b`, vessels `[1 2 3]`, map `[+ 2,]`
- Ranges `[a ~ b]` and the family `~+ ~- ~* ~/ ~^`
- Structs `[x: 1 y: 2]`, field get, missing field is `!_`
- Comparison's two domains, equality chains, get `'`
- Characters `0u…`, strings, addresses `0x…`, words `0r…`/`0b…`
- Branching as the void chain, recursion, delay `$` / force `@`
- IO `#` / `@`, modules `io@`, selective import `say : say @ io@`
- Operator overloading, operator tiers, attached negatives
- Numbers: maximum-precision FPU, double-double on the proof side
- Whole programs: definitions to `def`, bare lines to numbered
  sequents `sequenceN`
- Proof forms: direct, contradiction, induction, computation, diagram

## Remaining

The text inventory is read. What remains is depth, not breadth:
one reader that walks a whole file through every form above, and
correctness lemmas widened by induction over that reader. The
adjunction is the proof; Lawvere's fixed point is inside.
