/-
Adapted from: here:o001
Checked workspace proofs by sessions x0011, x0018 and x0021.
-/

import Submission.Lib.ForrelationSupport.GaussianMoments
import Submission.Lib.ForrelationSupport.GaussianProduct

namespace Submission.Lib.ForrelationSupport

/-- Regroup the rounded input means into factors depending on one Gaussian row. -/
theorem prod_gaussianBias (k t : ℕ) (G : Fin (k + 1) × Fin (4 ^ t) → ℝ)
    (S : Fin (k + 2) → Finset (Fin (4 ^ t))) :
    (∏ h, ∏ j ∈ S h, gaussianBias k t G h j) =
      ∏ h : Fin (k + 1),
        (∏ j ∈ S h.castSucc, gaussianCDF (G (h, j))) *
        (∏ j ∈ S h.succ, gaussianCDF (∑ i, walsh t i j * G (h, i))) := by
  have hf : ∀ h : Fin (k + 1), Fin.ofNat (k + 1) h.val = h := by
    intro h
    apply Fin.ext
    simp
  simp only [gaussianBias, Finset.prod_mul_distrib]
  congr 1
  · rw [Fin.prod_univ_castSucc]
    simp only [Fin.val_last, ↓reduceIte, Finset.prod_const_one, mul_one]
    apply Finset.prod_congr rfl
    intro h _
    apply Finset.prod_congr rfl
    intro j _
    simp only [Fin.val_castSucc, if_neg (Nat.ne_of_lt h.isLt), hf h]
  · rw [Fin.prod_univ_succ]
    simp only [Fin.val_zero, ↓reduceIte, Finset.prod_const_one, one_mul]
    apply Finset.prod_congr rfl
    intro h _
    apply Finset.prod_congr rfl
    intro j _
    have hz : h.val + 1 ≠ 0 := by omega
    simp only [Fin.val_succ, if_neg hz, Nat.add_sub_cancel, hf h]

/-- Correlation of products of smooth coordinates on the two ends of one link. -/
noncomputable def gaussianRowMoment (t : ℕ) (A B : Finset (Fin (4 ^ t))) : ℝ :=
  ∫ x : Fin (4 ^ t) → ℝ,
    (∏ i ∈ A, gaussianCDF (x i)) *
    (∏ j ∈ B, gaussianCDF (∑ i, walsh t i j * x i))
    ∂MeasureTheory.Measure.pi (fun _ : Fin (4 ^ t) => ProbabilityTheory.gaussianReal 0 1)

/-- All Gaussian-chain moments factor over links. -/
theorem integral_prod_gaussianBias (k t : ℕ) (S : Fin (k + 2) → Finset (Fin (4 ^ t))) :
    (∫ G : Fin (k + 1) × Fin (4 ^ t) → ℝ,
      ∏ h, ∏ j ∈ S h, gaussianBias k t G h j
      ∂MeasureTheory.Measure.pi (fun _ : Fin (k + 1) × Fin (4 ^ t) =>
        ProbabilityTheory.gaussianReal 0 1)) =
      ∏ h : Fin (k + 1), gaussianRowMoment t (S h.castSucc) (S h.succ) := by
  simp_rw [prod_gaussianBias]
  exact integral_prod_rows (fun (h : Fin (k + 1)) (x : Fin (4 ^ t) → ℝ) =>
    (∏ j ∈ S h.castSucc, gaussianCDF (x j)) *
    (∏ j ∈ S h.succ, gaussianCDF (∑ i, walsh t i j * x i)))

theorem walsh_column_sum_eq_mulVec (t : ℕ) (x : Fin (4 ^ t) → ℝ) (j : Fin (4 ^ t)) :
    (∑ i, walsh t i j * x i) = (walshMatrix t).mulVec x j := by
  change (∑ i, walsh t i j * x i) = ∑ i, walsh t j i * x i
  apply Finset.sum_congr rfl
  intro i _
  rw [walsh_symm t i j]

theorem gaussianRowMoment_empty_left (t : ℕ) (B : Finset (Fin (4 ^ t))) :
    gaussianRowMoment t ∅ B = if B = ∅ then 1 else 0 := by
  unfold gaussianRowMoment
  simp only [Finset.prod_empty, one_mul, walsh_column_sum_eq_mulVec]
  exact integral_prod_gaussianCDF_walsh t B

theorem gaussianRowMoment_empty_right (t : ℕ) (A : Finset (Fin (4 ^ t))) :
    gaussianRowMoment t A ∅ = if A = ∅ then 1 else 0 := by
  unfold gaussianRowMoment
  simp only [Finset.prod_empty, mul_one]
  exact integral_prod_gaussianCDF A

/-- If a link has nonzero moment, its two selected coordinate sets are either
both empty or both nonempty. -/
theorem gaussianRowMoment_nonzero_empty_iff (t : ℕ) (A B : Finset (Fin (4 ^ t)))
    (h : gaussianRowMoment t A B ≠ 0) : A = ∅ ↔ B = ∅ := by
  constructor
  · intro hA
    by_contra hB
    rw [hA, gaussianRowMoment_empty_left, if_neg hB] at h
    exact h rfl
  · intro hB
    by_contra hA
    rw [hB, gaussianRowMoment_empty_right, if_neg hA] at h
    exact h rfl

/-- A nonzero chain moment either selects every block or selects no block. -/
theorem gaussian_chain_moment_zero_of_missing_block (k t : ℕ)
    (S : Fin (k + 2) → Finset (Fin (4 ^ t)))
    (hEmpty : ∃ h, S h = ∅) (hNonempty : ∃ h, (S h).Nonempty) :
    (∫ G : Fin (k + 1) × Fin (4 ^ t) → ℝ,
      ∏ h, ∏ j ∈ S h, gaussianBias k t G h j
      ∂MeasureTheory.Measure.pi (fun _ : Fin (k + 1) × Fin (4 ^ t) =>
        ProbabilityTheory.gaussianReal 0 1)) = 0 := by
  rw [integral_prod_gaussianBias]
  by_contra hn
  have hlinks : ∀ h : Fin (k + 1), S h.castSucc = ∅ ↔ S h.succ = ∅ := by
    intro h
    apply gaussianRowMoment_nonzero_empty_iff
    exact (Finset.prod_ne_zero_iff.mp hn) h (Finset.mem_univ h)
  have hconst : ∀ h : Fin (k + 2), S h = ∅ ↔ S 0 = ∅ := by
    apply Fin.induction
    · exact Iff.rfl
    · intro h ih
      exact (hlinks h).symm.trans ih
  obtain ⟨h₀, hh₀⟩ := hEmpty
  obtain ⟨h₁, hh₁⟩ := hNonempty
  exact hh₁.ne_empty ((hconst h₁).mpr ((hconst h₀).mp hh₀))

end Submission.Lib.ForrelationSupport
