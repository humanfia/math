import Submission.Obl.Clifford__trialRealJets.DiffBounds
import Submission.Lib.CliffordBernsteinFit.Expansion

/-! # The packed coefficients represent the projected radial modes exactly -/

open Finset
open Submission.Lib.CliffordBernsteinFit (packed_spec digit value and_entries Expansion double_angle)
open Submission.Lib.CliffordAngular.Spectral (cheb)
open Submission.Obl.Clifford__trialGrowth
open Submission.Obl.Clifford__trialGrowth.Series (rest run scalar repeatDiff)
open Submission.Obl.Clifford__trialGrowth.Repair.High (adjust Level116.data)
set_option autoImplicit false
set_option maxRecDepth 8000
set_option exponentiation.threshold 1024
noncomputable section
namespace Submission.Obl.Clifford__trialRealJets.Full

def entry (m : ℕ) : List ℤ := rows[m]?.getD []

set_option maxHeartbeats 6000000 in
theorem valid : ∀ j : Fin 54,
    2*j.val + (entry j.val).length ≤ D+1 ∧ weight (D-2*j.val) 0 (entry j.val) ≤ 2^520 := by
  decide +kernel

def evalRow (s : ℝ) : ℕ → List ℤ → ℝ
  | _, [] => 0
  | k, z::zs => ((mult k * z:ℤ):ℝ) * cheb k (2*s-1) + evalRow s (k+1) zs

theorem series_expansion {n k : ℕ} {l : List ℤ} (h : k + l.length ≤ n+1) (s : ℝ) :
    Expansion n s (series n k l) (weight n k l) (evalRow s k l) := by
  induction l generalizing k with
  | nil => exact Expansion.zero _ _
  | cons z zs ih =>
    rw [List.length_cons] at h
    exact ((packed_spec (k := k) (n := n) (by omega) s).scale (mult k*z)).add
      (ih (k := k+1) (by omega))

theorem eval_adjust (m : ℕ) (l : List ℤ) (s : ℝ) :
    scalar 0 (adjust 99 m l) s = 2^(621-4*m) * evalRow s 0 l := by
  have h (i : ℕ) (q : List ℤ) : rest i ((adjust 99 m q).map (Int.castRingHom ℝ)) s =
      2^(621-4*m)*evalRow s (i+1) q := by
    induction q generalizing i with
    | nil => simp [adjust,rest,evalRow]
    | cons a q ih =>
      simp only [adjust,List.map_cons,rest,evalRow,mult,Nat.succ_ne_zero,ite_false]
      rw [show 720-99=621 by decide]
      have h' := ih (i+1)
      unfold adjust at h'
      rw [h']
      simp only [Pack.bit_eq, Int.coe_castRingHom]
      push_cast
      ring
  cases l with
  | nil => simp [scalar,adjust,run,rest,repeatDiff,evalRow]
  | cons a q =>
    rw [scalar,repeatDiff,run,evalRow]
    change (Int.castRingHom ℝ (a * (Pack.bit (720-99-4*m) : ℤ))) + _ = _
    rw [show 720-99=621 by decide]
    have h' := h 0 q
    simp only [adjust,List.map_cons,List.tail_cons] at h' ⊢
    rw [h']
    simp only [Pack.bit_eq,Int.coe_castRingHom,mult,ite_true,cheb,Nat.cast_zero,
      Polynomial.Chebyshev.T_zero,Polynomial.eval_one]
    push_cast
    ring

theorem unpack {m : ℕ} (hm : m < 54) (s : ℝ) :
    value (D-2*m) (digit (code m)) s (1-s) = evalRow s 0 (entry m) := by
  obtain ⟨h₁,h₂⟩ := valid ⟨m,hm⟩
  change 2*m + (entry m).length ≤ D+1 at h₁
  exact ((series_expansion (n := D-2*m) (k := 0) (l := entry m) (by omega) s).read h₂).2

theorem line_eval {i : ℕ} (hi : i ≤ D) (z : ℝ) :
    value i (base i) ((1+z)/2) (1-(1+z)/2) =
      ∑ m ∈ range 54, (coeff i m:ℝ)*cheb m (2*z^2-1) := by
  have h : Expansion i ((1+z)/2) (line i) ((54:ℕ) * (2^510:ℤ))
      (∑ m ∈ range 54, (coeff i m:ℝ)*cheb m (2*z^2-1)) := by
    apply Expansion.sum
    intro m hm
    have hs := of_decide_eq_true (and_entries (Bool.and_eq_true_iff.mp (all_rows i hi)).1 hm)
    by_cases hl : 2*m ≤ i
    · rw [← double_angle]
      exact ((packed_spec hl ((1+z)/2)).scale _).weaken hs
    rw [show coeff i m = 0 by simp [coeff,hl],zero_mul,Int.cast_zero,zero_mul]
    exact (Expansion.zero i _).weaken (by positivity)
  exact (h.read (by norm_num)).2

theorem radial_sum {m : ℕ} (hm : m < 54) (s : ℝ) :
    ∑ i ∈ range (D+1), (coeff i m:ℝ) * s^i * (1-s)^(D-i) =
      (mult m:ℝ) * s^(2*m) * evalRow s 0 (entry m) := by
  have h : 2*m ≤ D := by unfold D; omega
  rw [← unpack hm s,show D+1=2*m+(D-2*m+1) by omega,sum_range_add]
  rw [sum_eq_zero (s := range (2*m)) (fun i hi => by
    simp [coeff,not_le.mpr (mem_range.mp hi)]),zero_add,value,mul_sum]
  refine sum_congr rfl fun j hj => ?_
  rw [coeff,ite_eq_left (Nat.le_add_right _ _),Nat.add_sub_cancel_left,
    ← Nat.sub_sub, pow_add,Int.cast_mul]
  ring

end Submission.Obl.Clifford__trialRealJets.Full
