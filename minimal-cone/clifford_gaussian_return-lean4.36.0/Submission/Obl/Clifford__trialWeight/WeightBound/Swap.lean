-- Adapted from o046 x0120 d084a4a, WeightBound/Swap.lean
import Submission.Obl.Clifford__trialWeight.WeightBound.SwapTest
import Submission.Lib.CliffordRanges.Shift

/-! ## Switching from angular latitude to its square -/
open Set Finset
set_option autoImplicit false
set_option maxRecDepth 65536
namespace Submission.Obl.Clifford__trialWeight.Bezier
open Submission.Obl.Clifford__trialGrowth
open Repair

def coefficientsA (j : Fin 19) (k : Fin 37) : ℤ :=
  (areaRows[j.val]?.getD [])[k.val]?.getD 0

def coefficientsB (k j : Fin 37) : ℤ :=
  if j.val%2 = 0 then coefficientsA ⟨j.val/2,by omega⟩ k else 0

set_option maxHeartbeats 6000000 in
theorem rowsA : areaRows = coefficients coefficientsA := by decide +kernel

set_option maxHeartbeats 6000000 in
theorem rowsB : swapped = coefficients coefficientsB := by decide +kernel

def twice (j : Fin 19) : Fin 37 := ⟨j.val*2,by omega⟩

theorem swap (s t : ℝ) :
    table 80 areaRows (s,(2*t-1)^2) = table 80 swapped (t,s) := by
  rw [rowsA,rowsB,rectangular_eq (B := fun j k => Repair.multiplicity j.val * Repair.multiplicity k.val *
    coefficientsA j k) _ (fun _ _ => rfl),
    rectangular_eq (B := fun k j => Repair.multiplicity k.val * Repair.multiplicity j.val * coefficientsB k j)
      _ (fun _ _ => rfl)]
  unfold rectangular
  dsimp only
  rw [sum_comm]
  congr 1
  refine sum_congr rfl fun k _ => sum_of_injOn twice ?_ (by simp [MapsTo]) ?_ ?_
  · intro i _ j _ h
    simp only [twice,Fin.mk.injEq] at h
    omega
  · intro j _ hj
    have h : j.val % 2 ≠ 0 := by
      intro e
      apply hj
      exact ⟨⟨j.val/2,by omega⟩,mem_univ _,Fin.ext (show j.val/2*2 = j.val by omega)⟩
    simp [coefficientsB,h]
  · intro i _
    have hm : Repair.multiplicity (i.val*2) = Repair.multiplicity i.val := by simp [Repair.multiplicity]
    have he : coefficientsB k (twice i) = coefficientsA i k := by
      simp [coefficientsB,twice]
    rw [he]
    simp only [twice,hm,Submission.Lib.CliffordRanges.Shift.double]
    simp only [mul_comm, mul_left_comm, mul_assoc]

theorem on_strip {s z : ℝ} (hs : s ∈ Icc (0:ℝ) 1) (hz : |z| ≤ 1) :
    ‖surface 55 (control controls) (s,((s*z:ℝ):ℂ)) -
      (table 80 areaRows (s,z^2) : ℂ)‖ ≤ 1/10^6 := by
  let t := (1+z)/2
  have ht : t ∈ Icc (0:ℝ) 1 := by
    unfold t
    constructor <;> linarith [abs_le.mp hz]
  convert comparison net_ok layout surface_check hs ht using 1
  rw [← swap,show 2*t-1=z by unfold t; ring]

end Submission.Obl.Clifford__trialWeight.Bezier
