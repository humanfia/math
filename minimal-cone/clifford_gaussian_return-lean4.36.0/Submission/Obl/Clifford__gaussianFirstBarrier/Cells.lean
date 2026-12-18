import Submission.Obl.Clifford__gaussianFirstBarrier.Score

/-! ## Enclosures for the angular derivative test -/
set_option autoImplicit false
namespace Submission.Obl.Clifford__gaussianFirstBarrier.Angle
open Arithmetic
open scoped Intervals Step

def sym (i : ℤ) : Segment := ⟨-i,i⟩
def upto (i : ℤ) : Segment := ⟨0,i⟩

def marks : List ℤ := [0,10,100,1000,10000,100000,500000,800000,900000,950000,980000,
  995000,999700,999970,999995,1000000]

def mark (i : ℕ) := (marks[i]?.getD 1000000)*1000000

def cell (i : ℕ) : Segment := ⟨mark (min 14 i),mark (min 14 i + 1)⟩

/-- Split the very last angular cell according to B and |α|. -/
def radii (i : ℕ) : Segment :=
  if i = 14 then upto 300000000
  else if i = 16 then ⟨300000000,18000000000⟩
  else upto 18000000000
def slopeBox (i : ℕ) : Segment :=
  if i = 15 then sym 15000 else sym 1200000
def squared (i : ℕ) : Segment :=
  if i = 16 then ⟨2250000000000,14400000000000000⟩ else upto 14400000000000000

def height (z : Segment) : Segment :=
  (⟨930000000000,991000000000⟩ : Segment) + upto 160000000000 * (1-z*z)

def values (i : ℕ) : Inputs Segment :=
  let z := cell i
  ⟨radii i,⟨-2000000000000,-1300000000000⟩,⟨-310000000000,0⟩,z,height z,
    sym 500000000000,z*(⟨-320000000000,-40000000000⟩ : Segment),
    sym (500*scale),sym (40*scale),sym (14*scale),sym (20*scale),sym (2500*scale),
    sym (600*scale),sym (400*scale),sym scale,⟨80000000*scale,120000000*scale⟩,
    sym 1,slopeBox i,⟨28000,1000000⟩,sym 1200000,squared i⟩

def check (i : ℕ) :=
  let o := samples (values i)
  decide (1000000 ≤ (score (values i)).lo ∧ 0 < o.C.finish.lo ∧
    o.C.finish.hi ≤ 40*scale ∧ -(10^6)*scale ≤ o.C.slope.lo ∧ o.C.slope.hi ≤ (10^6)*scale)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
theorem checked : ∀ i : Fin 17, check i.val = true := by
  -- Each interval has a separate kernel certificate.
  simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true, Fin.val_succ, Fin.val_zero,
    Nat.reduceAdd]
  repeat' apply And.intro
  all_goals decide +kernel

end Submission.Obl.Clifford__gaussianFirstBarrier.Angle
