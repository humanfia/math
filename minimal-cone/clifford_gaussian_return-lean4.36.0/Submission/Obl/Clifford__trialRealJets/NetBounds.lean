import Submission.Obl.Clifford__trialRealJets.DiffBounds
import Submission.Lib.CliffordBernsteinFit.SimplexDeriv

/-! # Bounds for every mixed control difference through order nine -/

open Submission.Lib.CliffordBernsteinFit (Net dp dm Bounded denom bin_eq commute and_entries)
open Submission.Lib.CliffordJetWindow (accumulate)

set_option autoImplicit false
namespace Submission.Obl.Clifford__trialRealJets.Full

theorem low {k l : ℕ} (h : k+l ≤ 5) :
    Bounded (D-(k+l)) (diff k l) (scale (k+l) * R) := by
  intro i hi j hj
  have hi' : i ≤ D := hi.trans (Nat.sub_le ..)
  have ht := and_entries (Bool.and_eq_true_iff.mp (all_rows i hi')).2 (Nat.lt_succ_of_le hj)
  have hh := and_entries (j := k+l) (show testAt i j from ht) (by omega)
  have hh' := (Bool.or_eq_true_iff.mp hh).resolve_left (by simp [hi.not_gt])
  have hk := and_entries (j := k) hh' (by omega)
  simpa using hk

theorem plus_next (k l : ℕ) : dp (D-(k+l)) (diff k l) = diff (k+1) l := by
  induction l with
  | zero => rfl
  | succ l ih =>
    simp only [diff]
    rw [show k+(l+1)=k+l+1 by omega,
      show k+1+l=k+l+1 by omega,← Nat.sub_sub,commute,ih]

theorem shift_bound {n M : ℕ} {a : Net} (h : Bounded (n+1) a M)
    {i j r t : ℕ} (hi : i ≤ n) (hj : j ≤ i) (hr : r ≤ i+1)
    (he : (i+1).choose r * t = (i+1)*i.choose j) :
    (↑t * a (i+1) r - ↑(n+1-i) * a i j).natAbs ≤ 2*(n+1)*M*denom n i j := by
  have h₁ := h _ (Nat.succ_le_succ hi) r hr
  have h₂ := h i (Nat.le_succ_of_le hi) j hj
  rw [denom, bin_eq (Nat.succ_le_succ hi), bin_eq hr] at h₁
  rw [denom, bin_eq (Nat.le_succ_of_le hi), bin_eq hj] at h₂
  rw [denom, bin_eq hi, bin_eq hj]
  refine (Int.natAbs_sub_le ..).trans ?_
  simp only [Int.natAbs_mul,Int.natAbs_natCast]
  refine (Nat.add_le_add (Nat.mul_le_mul_left _ h₁) (Nat.mul_le_mul_left _ h₂)).trans_eq ?_
  calc
    _ = M * Submission.Lib.CliffordBernsteinFit.S *
        ((n+1).choose (i+1)*((i+1).choose r*t) + (n+1).choose i*(n+1-i)*i.choose j) := by ring
    _ = _ := by rw [he,← mul_assoc,← Nat.add_one_mul_choose_eq,← Nat.choose_mul_succ_eq]; ring

theorem common {n M : ℕ} {a : Net} (h : Bounded (n+1) a M) :
    Bounded n (dp (n+1) a) (2*(n+1)*M) ∧ Bounded n (dm (n+1) a) (2*(n+1)*M) := by
  constructor
  · intro i hi j hj
    exact shift_bound h hi hj (Nat.succ_le_succ hj) (Nat.add_one_mul_choose_eq i j).symm
  · intro i hi j hj
    exact shift_bound h hi hj (Nat.le_succ_of_le hj)
      ((Nat.choose_mul_succ_eq i j).symm.trans (Nat.mul_comm ..))

theorem all_diff (d : ℕ) (hd : d ≤ 9) (k l : ℕ) (hkl : k+l = d) :
    Bounded (D-d) (diff k l) (scale d * R) := by
  induction d generalizing k l with
  | zero => rw [← hkl]; exact low (by omega)
  | succ d ih =>
    by_cases h : d < 5
    · rw [← hkl]; exact low (by omega)
    have hs : scale (d+1) = 370 * scale d := by
      have h₁ : 5 ≤ d := by omega
      have h₂ : d ≤ 8 := by omega
      interval_cases d <;> decide +kernel
    have hr : 2*(D-(d+1)+1)*(scale d*R) ≤ scale (d+1)*R := by
      rw [hs,mul_assoc 370]
      apply Nat.mul_le_mul_right
      unfold D
      omega
    have he : D-d = D-(d+1)+1 := by unfold D; omega
    have hl (i j : ℕ) (hij : i+j = d) :=
      common (n := D-(d+1)) (a := diff i j) (M := scale d*R)
        (by rw [← he]; exact ih (by omega) i j hij)
    have hm {a : Net} (ha : Bounded (D-(d+1)) a (2*(D-(d+1)+1)*(scale d*R))) :
        Bounded (D-(d+1)) a (scale (d+1)*R) := fun i hi j hj =>
      (ha i hi j hj).trans (Nat.mul_le_mul_right _ hr)
    cases l with
    | zero =>
      rw [show k=d+1 by omega,← plus_next,show d+0=d by omega,he]
      exact hm (hl d 0 rfl).1
    | succ l =>
      rw [diff,show k+l=d by omega,he]
      exact hm (hl k l (by omega)).2

end Submission.Obl.Clifford__trialRealJets.Full
