import Submission.Obl.Clifford__gaussianFirstBarrier.Radial

/-! ## Certification by radial and angular intervals -/
set_option autoImplicit false
namespace Submission.Obl.Clifford__gaussianFirstBarrier.Spoke
open Arithmetic
open Angle (sym upto height)
open scoped Angle.Step Angle.Intervals

def angleMarks : List ℤ := [0,600,760,860,910,945,970,985,995,1000]

def radialMarks : List ℤ := [0,2,8,100,5000,700000]

def mark (m : List ℤ) (s : ℤ) (i : ℕ) := (m[i]?.getD 0)*s

def cell (m : List ℤ) (s : ℤ) (i : ℕ) : Segment :=
  ⟨mark m s i,mark m s (i+1)⟩

def angular := cell angleMarks 1000000000
def gap := cell radialMarks 100000

def inward (j : ℕ) : Segment :=
  ⟨if j = 0 then 200000000000 else 0,400000000000⟩

def boxes (i j : ℕ) : Input Segment :=
  let z := angular i
  ⟨⟨930000000000,scale⟩,gap j,⟨-2*scale,-1300000000000⟩,⟨-310000000000,0⟩,
    ⟨-11*scale,-4*scale⟩,sym (8*scale),z,height z,sym 500000000000,
    ⟨-320000000000,-40000000000⟩,sym (500*scale),sym (20*scale),sym (14*scale),
    sym (10000000000*scale),sym (5000*scale),sym (300*scale),sym (300*scale),
    sym scale,sym (1000000000*scale),sym 1,⟨200000,510000⟩,sym 50000,sym 700000,inward j,⟨1,1⟩⟩

def check (i j : ℕ) : Bool :=
  let x := boxes i j
  let y := (sample x).Y
  decide (1000000000 ≤ (score x).lo ∧ 0 < y.finish.lo ∧
    y.finish.hi ≤ 20*scale ∧ -(10^6)*scale ≤ y.slope.lo ∧ y.slope.hi ≤ (10^6)*scale)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 7000 in
theorem checked : ∀ i : Fin 9, ∀ j : Fin 5, check i.val j.val = true := by
  -- Each interval has a separate kernel certificate.
  simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true, Fin.val_succ, Fin.val_zero,
    Nat.reduceAdd]
  repeat' apply And.intro
  all_goals decide +kernel

end Submission.Obl.Clifford__gaussianFirstBarrier.Spoke
