/-!
# A compact source encoding of the fast repelling certificates

`fast_case% "…"` is a macro. It expands its string into the anonymous-constructor term that the
`GlobalRepellingData` files used to spell out in full,

  `⟨(nat_lit k), ⟨…⟩, [[[⟨⟨(nat_lit …), …⟩, ⟨…⟩, ⟨…⟩⟩, …], …], …], [⟨…⟩, …], [⟨…⟩, …]⟩`,

so every `caseNNNN : FastRepelling.FastCase` elaborates to the same term as before, and every
`decide +kernel` check on it is unchanged. The macro only rewrites syntax: it declares nothing,
reads nothing but its own string literal, and the kernel still checks every certificate.

Coordinates are handled as signed offsets from `FastRepelling.OFF = 2 ^ 80` (the certificate
stores the offset plus `2 ^ 80`); `S = 10 ^ 12` is the fixed-point scale, and the map of the
certificates is `z ↦ z̄² / S + P` for the parameter disk's centre `P`. The string holds integers
in decimal, separated by spaces or newlines, in this order:

* `k`; the parameter disk `x y r` (`x`, `y` as offsets); the number of steps;
* for each step, for each of its rows and each cell of the row: `bc ux uy cr bf vx vy fr`.
  A step has the shape of the previous one (the first step's previous rows are
  `FastRepelling.initRows k`: `k + 1` rows of ten cells). The cell's disk `c` has radius `cr`
  and the centre `(x + ux, y + uy)`, where `(x, y)` is branch `bc` (0 or 1) of the preimage of
  the centre of the previous step's matching disk (the checker's `rot`: cell `j + 1` of the same
  row, cyclically), in integers (`preimage`); likewise its endpoint disk `f` with
  `bf vx vy fr` from the previous endpoint disk. The five check bounds of the cell are not
  stored: they are recomputed as the tightest bounds `FastRepelling.cellB` accepts, which is
  what every certificate stores: the greatest `lower` and `sumLower` (`⌊√·⌋`) and the least
  `topDist`, `error` and `endError` (`⌈√·⌉`);
* the number of cycle disks, then each disk `x y r` (`x`, `y` as offsets);
* the number of sphere checks, then each check `lower error critical` (`critical` is 0 or 1).
-/

namespace Submission.Codec.FastCase

open Lean

/-- `FastRepelling.OFF = 2 ^ 80`, the offset of the stored coordinates. -/
def off : Int := 1208925819614629174706176

/-- `FastRepelling.S`, the fixed-point scale. -/
def scale : Int := 1000000000000

/-- `FastRepelling.S2 = S ^ 2`. -/
def scale2 : Nat := 1000000000000000000000000

/-- Newton's iteration for the integer square root, started at some `x ≥ √n`. -/
def sqrtIter : Nat → Nat → Nat → Nat
  | 0, _, x => x
  | fuel + 1, n, x =>
    let y := (x + n / x) / 2
    if y < x then sqrtIter fuel n y else x

/-- `⌊√n⌋`. -/
def isqrt (n : Nat) : Nat :=
  if n ≤ 1 then n else sqrtIter 256 n (2 ^ (n.log2 / 2 + 1))

/-- `⌈√n⌉`. -/
def ceilSqrt (n : Nat) : Nat :=
  let r := isqrt n
  if r * r == n then r else r + 1

/-- `⌈v / S2⌉`. -/
def ceilDivS2 (v : Nat) : Nat := (v + scale2 - 1) / scale2

/-- `x ^ 2`, as a natural number. -/
def sq (x : Int) : Nat := x.natAbs * x.natAbs

/-- The checker's `imgsq P D E` for the offsets `(x, y)` of `D` and `(ex, ey)` of `E`:
`|x² - y² + (P.x - E.x) S|² + |-2 x y + (P.y - E.y) S|²`. -/
def imgsq (px py x y ex ey : Int) : Nat :=
  sq (x * x - y * y + (px - ex) * scale) + sq (-2 * x * y + (py - ey) * scale)

/-- Branch `b` of the preimage of `(ex, ey)` under `z ↦ z̄² / S + P`, in integers: with
`w = (E - P) S = u + i v` and `m = ⌊|w|⌋`, the conjugate `a - i c` (when `v ≥ 0`) or `a + i c`
of a square root of `w`, or its negative (branch 1), where `a = ⌊√⌊(m + u) / 2⌋⌋` and
`c = ⌊√⌊(m - u) / 2⌋⌋`. -/
def preimage (px py ex ey : Int) (b : Nat) : Int × Int :=
  let u := (ex - px) * scale
  let v := (ey - py) * scale
  let m : Int := isqrt (sq u + sq v)
  let a : Int := isqrt ((m + u).toNat / 2)
  let c : Int := isqrt ((m - u).toNat / 2)
  if 0 ≤ v then (if b == 0 then (a, -c) else (-a, c))
  else (if b == 0 then (a, c) else (-a, -c))

/-- A cell's disk centre `(cx, cy)` and endpoint centre `(fx, fy)`, as offsets. -/
structure Pt where
  cx : Int
  cy : Int
  fx : Int
  fy : Int

/-- `FastRepelling.uxPos`, `uyPos`, `uxAbs`, `uyAbs`. -/
def uxPos : List Bool := [false, false, false, true, true, false, true, false, true, false]
def uyPos : List Bool := [true, true, true, true, false, true, true, false, false, true]
def uxAbs : List Nat :=
  [650207, 154463, 952283, 813684, 324164, 789835, 247678, 877311, 539348, 418206]
def uyAbs : List Nat :=
  [759757, 987999, 305218, 581307, 946001, 613319, 968842, 479923, 842083, 908352]

/-- `m` or `-m`. -/
def signed (pos : Bool) (m : Nat) : Int := if pos then (m : Int) else -(m : Int)

/-- The centres of `FastRepelling.initCell k i …`, as offsets. -/
def initPt (k i : Nat) (s : Bool × Bool) (a : Nat × Nat) : Pt :=
  let p := 2 ^ (k + i)
  let p1 := 2 ^ (k + 1 + i)
  ⟨signed s.1 (3 * p * (a.1 * 1000000)), signed s.2 (3 * p * (a.2 * 1000000)),
    signed s.1 (p1 * (a.1 * 1000000)), signed s.2 (p1 * (a.2 * 1000000))⟩

/-- The centres of `FastRepelling.initRows k`, as offsets. -/
def initRows (k : Nat) : Array (Array Pt) :=
  ((List.range (k + 1)).map fun i =>
    (List.zipWith (initPt k i) (List.zip uxPos uyPos) (List.zip uxAbs uyAbs)).toArray).toArray

/-- The state of the tokenizer: the integers read so far and the one being read. -/
structure Lexer where
  out : Array Int := #[]
  cur : Nat := 0
  neg : Bool := false
  inNum : Bool := false
  bad : Bool := false

/-- Ends the integer being read, if any. -/
def Lexer.flush (s : Lexer) : Lexer :=
  if s.inNum then
    { s with out := s.out.push (if s.neg then -(s.cur : Int) else (s.cur : Int)),
             cur := 0, neg := false, inNum := false }
  else if s.neg then { s with bad := true } else s

/-- Reads one character. -/
def Lexer.step (s : Lexer) (c : Char) : Lexer :=
  if c.isDigit then { s with cur := s.cur * 10 + (c.toNat - '0'.toNat), inNum := true }
  else if c == '-' then
    if s.inNum || s.neg then { s with bad := true } else { s with neg := true }
  else if c == ' ' || c == '\n' then s.flush
  else { s with bad := true }

/-- The integers of a data string, or `none` when it is malformed. -/
def lex (str : String) : Option (Array Int) :=
  let s := (str.foldl Lexer.step {}).flush
  if s.bad then none else some s.out

/-- Expansion runs over the integers of the string and the position of the next one. -/
abbrev M := StateT (Array Int × Nat) MacroM

/-- The next integer. -/
def int : M Int := do
  let (a, i) ← get
  if h : i < a.size then
    set (a, i + 1)
    return a[i]
  else
    Macro.throwError "fast_case%: the data ends early"

/-- The next integer, which must be a natural number. -/
def nat : M Nat := do
  let v ← int
  if v < 0 then Macro.throwError "fast_case%: a negative number where a natural number belongs"
  return v.toNat

/-- The next integer, which must be a branch: 0 or 1. -/
def bit : M Nat := do
  let b ← nat
  if b > 1 then Macro.throwError "fast_case%: a branch other than 0 or 1"
  return b

/-- Entry `i` of an array. -/
def elem {α : Type} (a : Array α) (i : Nat) : M α :=
  match a[i]? with
  | some x => pure x
  | none => Macro.throwError "fast_case%: a row or a cell is missing"

/-- `(nat_lit n)`. -/
def lit (n : Nat) : M Term :=
  `((nat_lit $(Syntax.mkNumLit (toString n))))

/-- The literal of a coordinate given by its offset from `off`. -/
def coord (v : Int) : M Term := do
  let w := v + off
  if w < 0 then Macro.throwError "fast_case%: a coordinate below -2 ^ 80"
  lit w.toNat

/-- The disk `⟨x, y, r⟩`, its coordinates given by their offsets. -/
def disk (x y : Int) (r : Nat) : M Term := do
  `(⟨$(← coord x), $(← coord y), $(← lit r)⟩)

/-- Reads a disk `x y r`. -/
def readDisk : M Term := do
  let x ← int
  let y ← int
  let r ← nat
  disk x y r

/-- Reads `b ux uy r`: the centre `(x + ux, y + uy)` for branch `(x, y)` number `b` of the
preimage of `(ex, ey)`, and the radius `r`. -/
def readNear (px py ex ey : Int) : M (Int × Int × Nat) := do
  let b ← bit
  let ux ← int
  let uy ← int
  let r ← nat
  let (x, y) := preimage px py ex ey b
  return (x + ux, y + uy, r)

/-- Reads the centres and radii of one step, which has the shape of the previous step `prev`. -/
def readStep (px py : Int) (prev : Array (Array Pt)) :
    M (Array (Array Pt) × Array (Array (Nat × Nat))) := do
  let mut cur : Array (Array Pt) := #[]
  let mut radii : Array (Array (Nat × Nat)) := #[]
  for pr in prev do
    let mut row : Array Pt := #[]
    let mut rrow : Array (Nat × Nat) := #[]
    for j in List.range pr.size do
      let e ← elem pr ((j + 1) % pr.size)
      let (cx, cy, cr) ← readNear px py e.cx e.cy
      let (fx, fy, fr) ← readNear px py e.fx e.fy
      row := row.push ⟨cx, cy, fx, fy⟩
      rrow := rrow.push (cr, fr)
    cur := cur.push row
    radii := radii.push rrow
  return (cur, radii)

/-- The cell with centres `c`, radii `cr`, `fr`, previous disks `e` and top `t`: its check
bounds are the tightest ones `FastRepelling.cellB` accepts (the greatest `lower` and `sumLower`,
the least `error`, `topDist` and `endError`). -/
def cellTerm (px py : Int) (c e t : Pt) (cr fr : Nat) : M Term := do
  let lower := isqrt (sq c.cx + sq c.cy)
  let error := ceilSqrt (ceilDivS2 (imgsq px py c.cx c.cy e.cx e.cy))
  let topDist := ceilSqrt (sq (t.fx - c.cx) + sq (t.fy - c.cy))
  let sumLower := isqrt (sq (c.cx + c.fx) + sq (c.cy + c.fy))
  let endError := ceilSqrt (ceilDivS2 (imgsq px py c.fx c.fy e.fx e.fy))
  let q ← `(⟨$(← lit lower), $(← lit error), $(← lit topDist), $(← lit sumLower),
    $(← lit endError)⟩)
  `(⟨$q, $(← disk c.cx c.cy cr), $(← disk c.fx c.fy fr)⟩)

/-- The rows of a step, as `FastRepelling.rowsB` reads them: cell `j` of row `i` has the
previous disks of cell `j + 1` (cyclically) of the previous step's row `i`, and its top is cell
`j` of row `i + 1`, or of the previous step's first row for the last row. -/
def stepTerm (px py : Int) (prev cur : Array (Array Pt)) (radii : Array (Array (Nat × Nat))) :
    M Term := do
  let mut rows : Array Term := #[]
  for i in List.range cur.size do
    let pr ← elem prev i
    let row ← elem cur i
    let rrow ← elem radii i
    let top ← if i + 1 < cur.size then elem cur (i + 1) else elem prev 0
    let mut cells : Array Term := #[]
    for j in List.range row.size do
      let e ← elem pr ((j + 1) % pr.size)
      let t ← elem top j
      let c ← elem row j
      let (cr, fr) ← elem rrow j
      cells := cells.push (← cellTerm px py c e t cr fr)
    rows := rows.push (← `([$cells,*]))
  `([$rows,*])

/-- Reads one sphere check `lower error critical`. -/
def sphere : M Term := do
  let lo ← nat
  let e ← nat
  let c ← nat
  let b := mkIdent (if c == 0 then `false else `true)
  `(⟨$(← lit lo), $(← lit e), $b⟩)

/-- Reads `n` items. -/
def items (item : M Term) : Nat → Array Term → M (Array Term)
  | 0, acc => pure acc
  | n + 1, acc => do
    let t ← item
    items item n (acc.push t)

/-- Reads a count, then that many items, as a list literal. -/
def list (item : M Term) : M Term := do
  let xs ← items item (← nat) #[]
  `([$xs,*])

/-- Reads a whole certificate. -/
def fastCase : M Term := do
  let k ← nat
  let px ← int
  let py ← int
  let pr ← nat
  let p ← disk px py pr
  let nsteps ← nat
  let mut prev := initRows k
  let mut steps : Array Term := #[]
  for _ in List.range nsteps do
    let (cur, radii) ← readStep px py prev
    steps := steps.push (← stepTerm px py prev cur radii)
    prev := cur
  let cyc ← list readDisk
  let sph ← list sphere
  `(⟨$(← lit k), $p, [$steps,*], $cyc, $sph⟩)

/-- `fast_case% "…"`: the certificate encoded by the string (see the module documentation). -/
syntax (name := fastCaseStx) "fast_case% " str : term

macro_rules
  | `(fast_case% $s:str) => do
    let some a := lex s.getString | Macro.throwError "fast_case%: malformed data"
    let (t, (_, i)) ← fastCase.run (a, 0)
    unless i == a.size do Macro.throwError "fast_case%: data left over"
    return t

end Submission.Codec.FastCase
