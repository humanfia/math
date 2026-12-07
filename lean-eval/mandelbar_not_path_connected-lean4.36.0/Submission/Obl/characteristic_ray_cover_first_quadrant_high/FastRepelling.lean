import Submission.Port.RealIrreducible
import Submission.Obl.characteristic_ray_cover_first_quadrant_high.IntegerCertificateData

-- v4.36 port: noncomputable section
noncomputable section


/-! A kernel-efficient checker for the repelling ray certificates.

`IntegerCertificateData.RepellingCertificate` is decided there through `Fin`-indexed vectors,
`Fintype` quantifiers and `ℤ` arithmetic, all of which the kernel unfolds step by step.  Here the
same certificate is stored as nested lists of natural numbers and checked by structural
recursion with `Nat` primitives only, which the kernel evaluates with GMP.

A signed coordinate `x` is stored as `x + OFF` (`OFF = 2 ^ 80`); radii and the check bounds are
nonnegative and stored as they are.  `repelling_of_caseB` turns a successful check into the
existing `RepellingCertificate`, so the analytic soundness wrappers are unchanged. -/

namespace Submission.Obl.characteristic_ray_cover_first_quadrant_high.FastRepelling

open IntegerCertificateData

/-- Offset of the encoding of signed coordinates: a stored `X` stands for `X - OFF`. -/
def OFF : ℕ := 1208925819614629174706176

/-- The fixed-point scale `integerRayScale`. -/
def S : ℕ := 1000000000000

/-- `S ^ 2`. -/
def S2 : ℕ := 1000000000000000000000000

structure NDisk where
  x : ℕ
  y : ℕ
  r : ℕ

structure NSum where
  lower : ℕ
  error : ℕ
  topDist : ℕ
  sumLower : ℕ
  endError : ℕ

/-- One cell `(i, j)` of a compact step: its check data, disk and endpoint disk. -/
structure RowCell where
  q : NSum
  c : NDisk
  f : NDisk

structure NSphere where
  lower : ℕ
  error : ℕ
  critical : Bool

/-- A whole repelling certificate: the band `k`, the parameter disk, the compact steps (each
`k + 1` rows of ten cells), the ten cycle disks and their sphere checks. -/
structure FastCase where
  k : ℕ
  param : NDisk
  steps : List (List (List RowCell))
  cyc : List NDisk
  sph : List NSphere

/-! ### Decoding into the integer certificate types -/

def NDisk.toInt (D : NDisk) : IntegerRayDisk := ⟨(D.x : ℤ) - OFF, (D.y : ℤ) - OFF, D.r⟩

def NSum.toInt (q : NSum) : IntegerSumCheck :=
  ⟨q.lower, q.error, q.topDist, q.sumLower, q.endError⟩

def NSphere.toInt (q : NSphere) : IntegerSphereCheck := ⟨q.lower, q.error, q.critical⟩

/-! ### Natural-number arithmetic -/

/-- `|a - b|`. -/
def ad (a b : ℕ) : ℕ := Nat.add (Nat.sub a b) (Nat.sub b a)

def sq (a : ℕ) : ℕ := Nat.mul a a

/-- `normSq` of the decoded disk. -/
def nsq (D : NDisk) : ℕ := Nat.add (sq (ad D.x OFF)) (sq (ad D.y OFF))

/-- `distSq` of the decoded disks. -/
def dsq (D E : NDisk) : ℕ := Nat.add (sq (ad D.x E.x)) (sq (ad D.y E.y))

/-- Whether the decoded coordinates of `D` have product `≥ 0`. -/
def sameSign (D : NDisk) : Bool := cond (Nat.ble OFF D.x) (Nat.ble OFF D.y) (Nat.ble D.y OFF)

/-- `|Re|` of the scaled image difference, from `ax = |x|`, `ay = |y|`. -/
def imgA (P E : NDisk) (ax ay : ℕ) : ℕ :=
  ad (Nat.add (sq ax) (Nat.mul P.x S)) (Nat.add (sq ay) (Nat.mul E.x S))

/-- `|Im|` of the scaled image difference, from `m = 2 |x| |y|`. -/
def imgB (P D E : NDisk) (m : ℕ) : ℕ :=
  cond (sameSign D) (ad (Nat.mul P.y S) (Nat.add (Nat.mul E.y S) m))
    (ad (Nat.add (Nat.mul P.y S) m) (Nat.mul E.y S))

def imgOf (P D E : NDisk) (ax ay : ℕ) : ℕ :=
  Nat.add (sq (imgA P E ax ay)) (sq (imgB P D E (Nat.mul 2 (Nat.mul ax ay))))

/-- `imageDistSq` of the decoded disks. -/
def imgsq (P D E : NDisk) : ℕ := imgOf P D E (ad D.x OFF) (ad D.y OFF)

/-- `IntegerSumCheck.Valid` of the decoded data. -/
def cellB (P : NDisk) (q : NSum) (prev prevEnd top cur curEnd : NDisk) : Bool :=
  Nat.ble (sq q.lower) (nsq cur) &&
  Nat.ble (imgsq P cur prev) (Nat.mul (sq q.error) S2) &&
  Nat.ble (dsq top cur) (sq q.topDist) &&
  Nat.blt (Nat.add top.r q.topDist) cur.r &&
  Nat.ble cur.r (Nat.mul 2 q.lower) &&
  Nat.blt (Nat.mul (Nat.add (Nat.add prev.r q.error) P.r) S)
    (Nat.mul cur.r (Nat.sub (Nat.mul 2 q.lower) cur.r)) &&
  Nat.ble (sq q.sumLower) (Nat.add (sq (ad (Nat.add cur.x curEnd.x) (Nat.mul 2 OFF)))
    (sq (ad (Nat.add cur.y curEnd.y) (Nat.mul 2 OFF)))) &&
  Nat.ble (imgsq P curEnd prevEnd) (Nat.mul (sq q.endError) S2) &&
  Nat.blt cur.r q.sumLower &&
  Nat.ble (Nat.mul (Nat.add (Nat.add prevEnd.r q.endError) P.r) S)
    (Nat.mul curEnd.r (Nat.sub q.sumLower cur.r))

/-! ### Rows and steps -/

/-- Rotation by one: entry `j` of `rot l` is entry `j + 1` of `l`, cyclically. -/
def rot {α : Type} : List α → List α
  | [] => []
  | a :: l => l ++ [a]

/-- One row: `b` runs over the previous step's row (rotated), `a` over the current row, `t` over
the row whose endpoints are the tops. -/
def rowB (P : NDisk) : List RowCell → List RowCell → List RowCell → Bool
  | b :: bs, a :: as, t :: ts => cellB P a.q b.c b.f t.f a.c a.f && rowB P bs as ts
  | [], [], [] => true
  | _, _, _ => false

/-- All rows of a step; `tops` is the tail of the current rows, `lastTop` the previous step's
first row. -/
def rowsB (P : NDisk) (lastTop : List RowCell) :
    List (List RowCell) → List (List RowCell) → List (List RowCell) → Bool
  | pr :: prs, r :: rs, tops => rowB P (rot pr) r (tops.headD lastTop) && rowsB P lastTop prs rs tops.tail
  | [], [], _ => true
  | _, _, _ => false

def stepB (P : NDisk) (prev cur : List (List RowCell)) : Bool :=
  rowsB P (prev.headD []) prev cur cur.tail

def stepsB (P : NDisk) : List (List RowCell) → List (List (List RowCell)) → Bool
  | _, [] => true
  | prev, s :: ss => stepB P prev s && stepsB P s ss

def lastRows : List (List RowCell) → List (List (List RowCell)) → List (List RowCell)
  | prev, [] => prev
  | _, s :: ss => lastRows s ss

/-! ### The initial rows `integerCompactDisks_0`, `integerCompactEndpoints_0` -/

/-- `OFF + m` for a nonnegative sign, `OFF - m` otherwise. -/
def sgnOff (pos : Bool) (m : ℕ) : ℕ := cond pos (Nat.add OFF m) (Nat.sub OFF m)

/-- Signs of `traceUnitIntX` and `traceUnitIntY`. -/
def uxPos : List Bool := [false, false, false, true, true, false, true, false, true, false]
def uyPos : List Bool := [true, true, true, true, false, true, true, false, false, true]

/-- `|traceUnitIntX j|` and `|traceUnitIntY j|`. -/
def uxAbs : List ℕ := [650207, 154463, 952283, 813684, 324164, 789835, 247678, 877311, 539348, 418206]
def uyAbs : List ℕ := [759757, 987999, 305218, 581307, 946001, 613319, 968842, 479923, 842083, 908352]

def initCell (k i : ℕ) (sx sy : Bool) (ax ay : ℕ) : RowCell :=
  ⟨⟨0, 0, 0, 0, 0⟩,
    ⟨sgnOff sx (Nat.mul (Nat.mul 3 (Nat.pow 2 (Nat.add k i))) (Nat.mul ax 1000000)),
      sgnOff sy (Nat.mul (Nat.mul 3 (Nat.pow 2 (Nat.add k i))) (Nat.mul ay 1000000)),
      Nat.add (Nat.mul (Nat.add (Nat.pow 2 (Nat.add k i)) 2) 1000000000000)
        (Nat.mul (Nat.mul 3 (Nat.pow 2 (Nat.add k i))) 1000000000)⟩,
    ⟨sgnOff sx (Nat.mul (Nat.pow 2 (Nat.add (Nat.add k 1) i)) (Nat.mul ax 1000000)),
      sgnOff sy (Nat.mul (Nat.pow 2 (Nat.add (Nat.add k 1) i)) (Nat.mul ay 1000000)),
      Nat.add 2000000000000 (Nat.mul (Nat.pow 2 (Nat.add (Nat.add k 1) i)) 1000000000)⟩⟩

def initRow (k i : ℕ) : List RowCell :=
  List.zipWith (fun (s : Bool × Bool) (a : ℕ × ℕ) => initCell k i s.1 s.2 a.1 a.2)
    (List.zip uxPos uyPos) (List.zip uxAbs uyAbs)

def initRows (k : ℕ) : List (List RowCell) := (List.range (k + 1)).map (initRow k)

/-! ### The final checks -/

/-- `IntegerCompactInside` for one row against the cycle disks. -/
def insideRowB : List RowCell → List NDisk → Bool
  | a :: as, c :: cs => Nat.blt a.c.r c.r && Nat.blt (dsq a.c c) (sq (Nat.sub c.r a.c.r)) &&
      insideRowB as cs
  | [], [] => true
  | _, _ => false

def insideB (cyc : List NDisk) : List (List RowCell) → Bool
  | [] => true
  | r :: rs => insideRowB r cyc && insideB cyc rs

/-- `IntegerSphereCheck.Valid` of the decoded data. -/
def sphereCellB (P : NDisk) (q : NSphere) (D E : NDisk) : Bool :=
  Nat.ble (sq q.lower) (nsq D) && Nat.ble (imgsq P D E) (Nat.mul (sq q.error) S2) &&
  cond q.critical
    (Nat.beq D.x OFF && Nat.beq D.y OFF &&
      Nat.blt (Nat.mul (Nat.add (Nat.add E.r q.error) P.r) S) (sq D.r))
    (Nat.ble D.r (Nat.mul 2 q.lower) &&
      Nat.blt (Nat.mul (Nat.add (Nat.add E.r q.error) P.r) S)
        (Nat.mul D.r (Nat.sub (Nat.mul 2 q.lower) D.r)))

def sphereB (P : NDisk) : List NSphere → List NDisk → List NDisk → Bool
  | q :: qs, d :: ds, e :: es => sphereCellB P q d e && sphereB P qs ds es
  | [], [], [] => true
  | _, _, _ => false

/-- Whether every `lower - radius` is nonnegative. -/
def repLeB : List NSphere → List NDisk → Bool
  | q :: qs, d :: ds => Nat.ble d.r q.lower && repLeB qs ds
  | [], [] => true
  | _, _ => false

/-- The product of the `lower - radius`. -/
def repProd : List NSphere → List NDisk → ℕ
  | q :: qs, d :: ds => Nat.mul (Nat.sub q.lower d.r) (repProd qs ds)
  | _, _ => 1

/-- `integerRayScale ^ 10`. -/
def S10 : ℕ := 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def repB (sph : List NSphere) (cyc : List NDisk) : Bool :=
  repLeB sph cyc && Nat.blt S10 (Nat.mul 1024 (repProd sph cyc))

/-! ### The whole certificate -/

def caseB (P : IntegerRayDisk) (c : FastCase) : Bool :=
  decide (c.param.toInt = P) && Nat.ble 2 c.k && Nat.ble c.k 15 &&
  stepsB c.param (initRows c.k) c.steps &&
  insideB c.cyc (lastRows (initRows c.k) c.steps) &&
  sphereB c.param c.sph c.cyc (rot c.cyc) && repB c.sph c.cyc

/-- A checked fast certificate for the parameter disk `P`. The data modules prove these with
small imports; `FastRepellingSound.repelling_of_checked` turns them into
`RepellingCertificate P`. -/
def Checked (P : IntegerRayDisk) : Prop := ∃ c : FastCase, caseB P c = true

/-! ### Reading the lists as the `Fin`-indexed data of `IntegerCertificateData`
(used in the soundness proofs only, never evaluated by the checks) -/

def ddisk : NDisk := ⟨0, 0, 0⟩
def dsum : NSum := ⟨0, 0, 0, 0, 0⟩
def dcell : RowCell := ⟨dsum, ddisk, ddisk⟩
def dsph : NSphere := ⟨0, 0, false⟩

def cellAt (rows : List (List RowCell)) (i j : ℕ) : RowCell := (rows.getD i []).getD j dcell

def rowsDisks (k : ℕ) (rows : List (List RowCell)) : IntegerCompactRow k :=
  fun i j => (cellAt rows i j).c.toInt

def rowsEnds (k : ℕ) (rows : List (List RowCell)) : IntegerCompactRow k :=
  fun i j => (cellAt rows i j).f.toInt

def rowsChecks (k : ℕ) (rows : List (List RowCell)) : Fin (k + 1) → Fin 10 → IntegerSumCheck :=
  fun i j => (cellAt rows i j).q.toInt

def toStep (k : ℕ) (rows : List (List RowCell)) : IntegerCompactStep k :=
  ⟨rowsDisks k rows, rowsEnds k rows, rowsChecks k rows⟩

def cycDisks (cyc : List NDisk) : IntegerCycleDisks := fun j => (cyc.getD j ddisk).toInt

def sphChecks (sph : List NSphere) : Fin 10 → IntegerSphereCheck := fun j => (sph.getD j dsph).toInt

end Submission.Obl.characteristic_ray_cover_first_quadrant_high.FastRepelling
