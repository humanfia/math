/-
Adapted from: here:o071

Finite pair cap helpers written by session x0270 on o071;
PairInformation was written by session x0303 (commit d13489b).
The library form has no dependency on any obligation module.
-/

import Submission.Lib.BR3Transport

namespace Submission.Obl.br3_pair_intersection_information

open Finset

noncomputable def copyMass {n m : ℕ} (p : Fin n → Fin m → ℝ)
    (μ : Fin n → ℝ) (i : Fin n) (j k : Fin m) : ℝ := p i j * p i k / μ i

noncomputable def pairLaw {n m : ℕ} (p : Fin n → Fin m → ℝ)
    (μ : Fin n → ℝ) (j k : Fin m) : ℝ := ∑ i, copyMass p μ i j k

noncomputable def pairParticleInfo {n m : ℕ} (p : Fin n → Fin m → ℝ)
    (μ : Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, ∑ k, copyMass p μ i j k *
    Real.log (copyMass p μ i j k / (μ i * pairLaw p μ j k))

noncomputable def pairMutualInfo {n m : ℕ} (p : Fin n → Fin m → ℝ)
    (μ : Fin n → ℝ) (ν : Fin m → ℝ) : ℝ :=
  ∑ j, ∑ k, pairLaw p μ j k * Real.log (pairLaw p μ j k / (ν j * ν k))

section Copies

variable {n m : ℕ} {p : Fin n → Fin m → ℝ} {μ : Fin n → ℝ}
  {ν : Fin m → ℝ}

lemma entry_le_row (hp : ∀ i j, 0 ≤ p i j)
    (hrow : ∀ i, μ i = ∑ j, p i j) (i : Fin n) (j : Fin m) : p i j ≤ μ i := by
  rw [hrow i]
  exact single_le_sum (fun k _ => hp i k) (mem_univ j)

lemma entry_le_col (hp : ∀ i j, 0 ≤ p i j)
    (hcol : ∀ j, ν j = ∑ i, p i j) (i : Fin n) (j : Fin m) : p i j ≤ ν j := by
  rw [hcol j]
  exact single_le_sum (fun k _ => hp k j) (mem_univ i)

lemma copyMass_nonneg (hp : ∀ i j, 0 ≤ p i j)
    (hrow : ∀ i, μ i = ∑ j, p i j) (i : Fin n) (j k : Fin m) :
    0 ≤ copyMass p μ i j k := by
  exact div_nonneg (mul_nonneg (hp i j) (hp i k))
    (by rw [hrow i]; exact sum_nonneg fun j _ => hp i j)

lemma sum_copyMass_right (hp : ∀ i j, 0 ≤ p i j)
    (hrow : ∀ i, μ i = ∑ j, p i j) (i : Fin n) (j : Fin m) :
    ∑ k, copyMass p μ i j k = p i j := by
  by_cases hμ : μ i = 0
  · have hpij : p i j = 0 := le_antisymm
      (by simpa [hμ] using entry_le_row hp hrow i j) (hp i j)
    simp [copyMass, hμ, hpij]
  · simp only [copyMass, ← sum_div, ← mul_sum, ← hrow i]
    exact mul_div_cancel_right₀ _ hμ

lemma sum_copyMass_left (hp : ∀ i j, 0 ≤ p i j)
    (hrow : ∀ i, μ i = ∑ j, p i j) (i : Fin n) (k : Fin m) :
    ∑ j, copyMass p μ i j k = p i k := by
  simpa only [copyMass, mul_comm] using sum_copyMass_right hp hrow i k

lemma pairLaw_nonneg (hp : ∀ i j, 0 ≤ p i j)
    (hrow : ∀ i, μ i = ∑ j, p i j) (j k : Fin m) : 0 ≤ pairLaw p μ j k :=
  sum_nonneg fun i _ => copyMass_nonneg hp hrow i j k

lemma sum_pairLaw_row (hp : ∀ i j, 0 ≤ p i j)
    (hrow : ∀ i, μ i = ∑ j, p i j) (hcol : ∀ j, ν j = ∑ i, p i j)
    (j : Fin m) : ∑ k, pairLaw p μ j k = ν j := by
  unfold pairLaw
  rw [sum_comm]
  simp_rw [sum_copyMass_right hp hrow]
  exact (hcol j).symm

lemma pairLaw_prob (hp : ∀ i j, 0 ≤ p i j)
    (hprob : (∑ i, ∑ j, p i j) = 1)
    (hrow : ∀ i, μ i = ∑ j, p i j) (hcol : ∀ j, ν j = ∑ i, p i j) :
    (∑ j, ∑ k, pairLaw p μ j k) = 1 := by
  simp_rw [sum_pairLaw_row hp hrow hcol, hcol]
  rw [sum_comm]
  exact hprob

lemma sum_copyMass_pair_mul (f : Fin m → Fin m → ℝ) :
    (∑ i, ∑ j, ∑ k, copyMass p μ i j k * f j k) =
      ∑ j, ∑ k, pairLaw p μ j k * f j k := by
  unfold pairLaw
  simp_rw [sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [sum_comm]

private lemma copy_log_identity {x y R S T H : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hR : 0 < R) (hS : 0 < S)
    (hT : 0 < T) (hH : 0 < H) :
    (x * y / R) * Real.log ((x * y / R) / (R * H)) +
      (x * y / R) * Real.log (H / (S * T)) =
      (x * y / R) * Real.log (x / (R * S)) +
        (x * y / R) * Real.log (y / (R * T)) := by
  rw [Real.log_div (by positivity) (by positivity),
    Real.log_div (by positivity) hR.ne',
    Real.log_div hH.ne' (by positivity),
    Real.log_div hx.ne' (by positivity), Real.log_div hy.ne' (by positivity),
    Real.log_mul hx.ne' hy.ne', Real.log_mul hR.ne' hH.ne',
    Real.log_mul hS.ne' hT.ne', Real.log_mul hR.ne' hS.ne',
    Real.log_mul hR.ne' hT.ne']
  ring

lemma copy_information_identity (hp : ∀ i j, 0 ≤ p i j)
    (hrow : ∀ i, μ i = ∑ j, p i j) (hcol : ∀ j, ν j = ∑ i, p i j) :
    pairParticleInfo p μ + pairMutualInfo p μ ν =
      2 * (∑ i, ∑ j, p i j * Real.log (p i j / (μ i * ν j))) := by
  have hpoint (i : Fin n) (j k : Fin m) :
      copyMass p μ i j k * Real.log (copyMass p μ i j k / (μ i * pairLaw p μ j k)) +
        copyMass p μ i j k * Real.log (pairLaw p μ j k / (ν j * ν k)) =
      copyMass p μ i j k * Real.log (p i j / (μ i * ν j)) +
        copyMass p μ i j k * Real.log (p i k / (μ i * ν k)) := by
    by_cases hx : p i j = 0
    · simp [copyMass, hx]
    by_cases hy : p i k = 0
    · simp [copyMass, hy]
    have hxpos : 0 < p i j := lt_of_le_of_ne (hp i j) (Ne.symm hx)
    have hypos : 0 < p i k := lt_of_le_of_ne (hp i k) (Ne.symm hy)
    have hμ : 0 < μ i := hxpos.trans_le (entry_le_row hp hrow i j)
    have hνj : 0 < ν j := hxpos.trans_le (entry_le_col hp hcol i j)
    have hνk : 0 < ν k := hypos.trans_le (entry_le_col hp hcol i k)
    have hP : 0 < pairLaw p μ j k :=
      (div_pos (mul_pos hxpos hypos) hμ).trans_le
        (single_le_sum (fun l _ => copyMass_nonneg hp hrow l j k) (mem_univ i))
    exact copy_log_identity hxpos hypos hμ hνj hνk hP
  have hfirst : (∑ i, ∑ j, ∑ k, copyMass p μ i j k *
      Real.log (p i j / (μ i * ν j))) =
      ∑ i, ∑ j, p i j * Real.log (p i j / (μ i * ν j)) := by
    simp_rw [← sum_mul, sum_copyMass_right hp hrow]
  have hsecond : (∑ i, ∑ j, ∑ k, copyMass p μ i j k *
      Real.log (p i k / (μ i * ν k))) =
      ∑ i, ∑ k, p i k * Real.log (p i k / (μ i * ν k)) := by
    apply sum_congr rfl
    intro i _
    rw [sum_comm]
    simp_rw [← sum_mul, sum_copyMass_left hp hrow]
  calc
    _ = ∑ i, ∑ j, ∑ k,
        (copyMass p μ i j k * Real.log (copyMass p μ i j k / (μ i * pairLaw p μ j k)) +
          copyMass p μ i j k * Real.log (pairLaw p μ j k / (ν j * ν k))) := by
      unfold pairParticleInfo pairMutualInfo
      rw [← sum_copyMass_pair_mul]
      simp only [sum_add_distrib]
    _ = ∑ i, ∑ j, ∑ k,
        (copyMass p μ i j k * Real.log (p i j / (μ i * ν j)) +
          copyMass p μ i j k * Real.log (p i k / (μ i * ν k))) := by
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
        sum_congr rfl fun k _ => hpoint i j k
    _ = _ := by
      simp only [sum_add_distrib]
      rw [hfirst, hsecond]
      ring

end Copies

end Submission.Obl.br3_pair_intersection_information
