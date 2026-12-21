/- Adapted from: here:o267
   Session x0945, commit 0ec669f1, Submission/Obl/k4_original_potential_reference_completion/DominantHomogeneousLayer.lean.
   General library export; earlier provenance comments are retained below. -/
import Submission.Lib.K4PotentialPlaneMenus.Basic
import Mathlib

namespace Submission.Lib.K4PotentialPlaneMenus

open scoped BigOperators

/-- Choose one homogeneous layer globally. Maximizing its weighted size
makes EVERY higher layer smaller by a factor T, while keeping a definite
fraction of the original total coefficient mass. -/
theorem exists_dominant_homogeneous_layer
    (I : Finset ℕ) (a : ℕ → ℝ) {q : ℕ} {T : ℝ}
    (hT : 1 ≤ T) (ha : ∀ i ∈ I, 0 ≤ a i) (hq : ∀ i ∈ I, i ≤ q)
    (hpos : 0 < ∑ i ∈ I, a i) :
    ∃ k ∈ I, 0 < a k ∧
      (∑ i ∈ I, a i) ≤ (I.card : ℝ) * T ^ q * a k ∧
      (∀ j ∈ I, a j ≤ T ^ q * a k) ∧
      ∀ j ∈ I, k < j → a j * T ≤ a k := by
  have hTpos : 0 < T := zero_lt_one.trans_le hT
  have hne : I.Nonempty := by
    by_contra hn
    simp only [Finset.not_nonempty_iff_eq_empty.mp hn, Finset.sum_empty, lt_self_iff_false] at hpos
  obtain ⟨k, hk, hmax⟩ := I.exists_max_image (fun i => a i * T ^ i) hne
  have hmasspos : 0 < a k := by
    by_contra hn
    have hak : a k ≤ 0 := le_of_not_gt hn
    have hall : ∀ i ∈ I, a i ≤ 0 := by
      intro i hi
      have hh := (hmax i hi).trans (mul_nonpos_of_nonpos_of_nonneg hak (by positivity))
      nlinarith [pow_pos hTpos i]
    exact (not_lt_of_ge (Finset.sum_nonpos hall)) hpos
  have hpoint (i : ℕ) (hi : i ∈ I) : a i ≤ T ^ q * a k := by
    calc
      _ ≤ a i * T ^ i := le_mul_of_one_le_right (ha i hi) (one_le_pow₀ hT)
      _ ≤ a k * T ^ k := hmax i hi
      _ ≤ a k * T ^ q := mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ hT (hq k hk)) hmasspos.le
      _ = _ := mul_comm _ _
  refine ⟨k, hk, hmasspos, ?_, hpoint, ?_⟩
  · calc
      _ ≤ ∑ _i ∈ I, T ^ q * a k := Finset.sum_le_sum hpoint
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]; ring
  · intro j hj hkj
    have hpow : T ^ (k + 1) ≤ T ^ j := pow_le_pow_right₀ hT (by omega)
    have hh : a j * T ^ (k + 1) ≤ a k * T ^ k :=
      (mul_le_mul_of_nonneg_left hpow (ha j hj)).trans (hmax j hj)
    rw [pow_succ] at hh
    have hc : (a j * T) * T ^ k ≤ a k * T ^ k := by convert hh using 1 <;> ring
    exact (mul_le_mul_iff_left₀ (pow_pos hTpos k)).mp hc

end Submission.Lib.K4PotentialPlaneMenus
