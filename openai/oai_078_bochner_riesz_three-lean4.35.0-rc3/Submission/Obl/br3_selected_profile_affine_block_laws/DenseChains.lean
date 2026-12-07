/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/DenseChains.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

import Mathlib

namespace Submission.Obl.br3_selected_profile_affine_block_laws

open Set

/-- Requested times can be selected inside every positive interval. -/
def PositiveDenseTimes (D : Set ℝ) : Prop :=
  ∀ r t : ℝ, 0 < r → r < t → t ≤ 1 → ∃ u ∈ D, r < u ∧ u < t

/-- A finite chain of retained times can be arbitrarily fine relative to
its span, while all nodes stay in one prescribed neighborhood. -/
theorem exists_dense_chain {D : Set ℝ} (hD : PositiveDenseTimes D)
    {x h : ℝ} (hh : 0 < h) (hleft : 0 < x - h) (hright : x + h ≤ 1)
    {k : ℕ} (hk : 2 ≤ k) :
    ∃ q : Fin (k + 1) → ℝ, StrictMono q ∧ (∀ j, q j ∈ D) ∧
      (∀ j, |q j - x| < h) ∧ h ≤ q (Fin.last k) - q 0 ∧
      (∀ j : Fin k, q j.succ - q j.castSucc ≤ 3 * h / ((k : ℝ) + 1)) := by
  let s := h / ((k : ℝ) + 1)
  have hs : 0 < s := div_pos hh (by positivity)
  have hsh : s * ((k : ℝ) + 1) = h := by dsimp [s]; field_simp
  have hinterval (j : Fin (k + 1)) :
      0 < x - h + 2 * (j.val : ℝ) * s ∧
      x - h + 2 * (j.val : ℝ) * s < x - h + (2 * (j.val : ℝ) + 1) * s ∧
      x - h + (2 * (j.val : ℝ) + 1) * s ≤ 1 := by
    have hj0 : 0 ≤ (j.val : ℝ) := Nat.cast_nonneg _
    have hjk : (j.val : ℝ) ≤ k := Nat.cast_le.mpr (Nat.le_of_lt_succ j.isLt)
    have hjmul := mul_nonneg hj0 hs.le
    have hkmul := mul_le_mul_of_nonneg_right hjk hs.le
    constructor
    · nlinarith only [hleft, hjmul]
    constructor
    · nlinarith only [hs]
    · nlinarith only [hkmul, hsh, hs, hright]
  choose q hqD hqlo hqhi using fun j => hD _ _ (hinterval j).1
    (hinterval j).2.1 (hinterval j).2.2
  have hmono : StrictMono q := by
    intro i j hij
    have hijR : (i.val : ℝ) + 1 ≤ (j.val : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hij
    have hm := mul_le_mul_of_nonneg_right hijR hs.le
    nlinarith only [hqhi i, hqlo j, hm, hs]
  refine ⟨q, hmono, hqD, ?_, ?_, ?_⟩
  · intro j
    have hj0 : 0 ≤ (j.val : ℝ) := Nat.cast_nonneg _
    have hjk : (j.val : ℝ) ≤ k := Nat.cast_le.mpr (Nat.le_of_lt_succ j.isLt)
    have hjmul := mul_nonneg hj0 hs.le
    have hkmul := mul_le_mul_of_nonneg_right hjk hs.le
    rw [abs_lt]
    constructor <;> nlinarith only [hqlo j, hqhi j, hjmul, hkmul, hsh, hs]
  · have h₀ := hqhi (0 : Fin (k + 1))
    have h₁ := hqlo (Fin.last k)
    simp only [Fin.val_zero, Nat.cast_zero, Fin.val_last, zero_mul, zero_add, one_mul] at h₀ h₁
    have hkr : (2 : ℝ) ≤ k := Nat.cast_le.mpr hk
    have hm := mul_le_mul_of_nonneg_right hkr hs.le
    nlinarith only [h₀, h₁, hsh, hm]
  · intro j
    have h₀ := hqlo j.castSucc
    have h₁ := hqhi j.succ
    simp only [Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one] at h₀ h₁
    have hh' : q j.succ - q j.castSucc ≤ 3 * s := by linarith only [h₀, h₁]
    simpa only [s, mul_div_assoc] using hh'

/-- Differentiability supplies a simultaneous Taylor estimate at every
point of a sufficiently small neighborhood, including its center. -/
theorem hasDerivAt_local_error {f : ℝ → ℝ} {x f' η : ℝ}
    (hf : HasDerivAt f f' x) (hη : 0 < η) :
    ∃ R : ℝ, 0 < R ∧ ∀ u : ℝ, |u - x| < R →
      |f u - f x - f' * (u - x)| ≤ η * |u - x| := by
  have hh := hf.isLittleO.bound hη
  obtain ⟨R, hR, hbound⟩ := Metric.eventually_nhds_iff.mp hh
  refine ⟨R, hR, ?_⟩
  intro u hu
  have he := hbound (by simpa only [Real.dist_eq] using hu)
  simpa only [Real.norm_eq_abs, smul_eq_mul, mul_comm] using he

end Submission.Obl.br3_selected_profile_affine_block_laws
