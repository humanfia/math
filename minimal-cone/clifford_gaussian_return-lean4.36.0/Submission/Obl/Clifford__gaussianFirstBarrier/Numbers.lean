import Submission.Obl.Clifford__gaussianFirstBarrier.Rows

/-! ## Integer inequalities on the radial subintervals -/
set_option autoImplicit false
namespace Submission.Obl.Clifford__gaussianFirstBarrier.Cartesian.Row
open N (dec)
open scoped N

def bounds : List ℕ := [1,8,12,18,30,40,60,80,100,150,200,300,400,500,600,700,800,850,900,930,950]
def mark (i : ℕ) := dec (bounds[i]?.getD 950) 3

def amplitudes : List (ℕ × ℕ) :=
  [(8000000,8000000),(8000000,8000000),(8000000,8000000),(6000000,6000000),
   (5775236,6000000),(5001126,6000000),(4083096,6000000),(3535932,5303301),
   (3162563,4743417),(2582144,3872984),(2236169,3354102),(1825797,2738613),
   (1581175,2371709),(1414240,2121321),(1291014,1936492),(1195244,1792843),
   (1118047,1677051),(1084664,1626979),(1054104,1581139),(1036962,1555428)]

def band (i : ℕ) (near : Bool) : Row :=
  let p := amplitudes[i]?.getD (8000000,8000000)
  ⟨mark i,mark (i+1),false,near,dec (if near then p.1 else p.2) 6⟩

def top : Row := ⟨0,dec 2 3,true,false,8⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 6500000 in
theorem top_ok : top.provision := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 6500000 in
theorem bands_ok : ∀ i : Fin 20, ∀ b : Bool, (band i.val b).provision := by
  -- Each interval has a separate kernel certificate.
  simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true, Fin.val_succ, Fin.val_zero,
    Nat.reduceAdd]
  repeat' apply And.intro
  all_goals decide +kernel

end Submission.Obl.Clifford__gaussianFirstBarrier.Cartesian.Row
