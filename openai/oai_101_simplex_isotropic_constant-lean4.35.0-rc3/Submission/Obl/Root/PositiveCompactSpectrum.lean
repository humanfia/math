import Submission.Obl.Root.PositiveMatrixLinear
import Submission.Obl.Root.LogDetSpectralBounds

open Set Matrix
open scoped NNReal MatrixOrder Matrix.Norms.L2Operator

namespace Submission.Obl.Root
open Submission.Lib.GaussianTransport

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Compact subsets of the positive cone have a common strictly positive spectral floor. -/
theorem compact_positive_spectral_floor {K : Set (PositiveMatrix ι)} (hK : IsCompact K) :
    ∃ a : ℝ, 0 < a ∧ ∀ P ∈ K, a • (1 : Matrix ι ι ℝ) ≤ (P.val : Matrix ι ι ℝ) := by
  obtain ⟨R, hR, hb⟩ :=
    (hK.image (gaussianHazardHomeomorph (ι := ι)).symm.continuous).isBounded.exists_pos_norm_le
  refine ⟨gaussianHazard (-R), gaussianHazard_pos _, ?_⟩
  intro P hP
  let A := gaussianHazardHomeomorph.symm P
  have hn : ‖A‖ ≤ R := hb A ⟨P, hP, rfl⟩
  have h : gaussianHazard (-R) • (1 : Matrix ι ι ℝ) ≤
      cfc gaussianHazard (A : Matrix ι ι ℝ) := by
    rw [← Algebra.algebraMap_eq_smul_one]
    apply (algebraMap_le_cfc_iff gaussianHazard _ _
      contDiff_gaussianHazard.continuous.continuousOn A.property).2
    intro x hx
    have hxnorm := IsometricContinuousFunctionalCalculus.norm_spectrum_le
      (A : Matrix ι ι ℝ) hx A.property
    have hxbound : -R ≤ x :=
      (neg_le_neg hn).trans (abs_le.mp (by simpa only [Real.norm_eq_abs, AddSubgroup.coe_norm] using hxnorm)).1
    exact strictMono_gaussianHazard.monotone hxbound
  simpa only [A, gaussianHazardHomeomorph_symm_apply, selfAdjointCFC,
    cfc_gaussianHazard_inverseGaussianHazard P.property] using h

/-- Contraction estimates give common Jacobian spectral intervals on compact parameter sets. -/
theorem compact_spectrum_of_contraction
    {T : Type*} [TopologicalSpace T] {K : Set T} (hK : IsCompact K)
    {P : T → PositiveMatrix ι} (hP : Continuous P)
    {α : Type*} {J : T → α → Matrix ι ι ℝ} (hJ : ∀ t x, (J t x).IsHermitian)
    {d D : ℝ} (hd : 0 < d) (hD : 0 ≤ D)
    (hlo : ∀ t, ∀ r : ℝ, 0 < r → r • (1 : Matrix ι ι ℝ) ≤ (P t).val →
      ∀ x, (d * r) • (1 : Matrix ι ι ℝ) ≤ J t x)
    (hhi : ∀ t x, J t x ≤ (D * ‖(P t).val‖) • (1 : Matrix ι ι ℝ)) :
    ∃ a : ℝ, ∃ B : ℝ≥0, 0 < a ∧
      ∀ t ∈ K, ∀ x, spectrum ℝ (J t x) ⊆ Icc a (B : ℝ) := by
  obtain ⟨a, ha, hfloor⟩ := compact_positive_spectral_floor (hK.image hP)
  obtain ⟨M, hM, hnorm⟩ :=
    (hK.image (continuous_subtype_val.comp hP)).isBounded.exists_pos_norm_le
  refine ⟨d * a, ⟨D * M, mul_nonneg hD hM.le⟩, mul_pos hd ha, ?_⟩
  intro t ht x z hz
  have hl := (algebraMap_le_iff_le_spectrum (hJ t x).isSelfAdjoint).mp
    (by simpa only [Algebra.algebraMap_eq_smul_one] using
      hlo t a ha (hfloor _ ⟨t, ht, rfl⟩) x) z hz
  have hu := (le_algebraMap_iff_spectrum_le (hJ t x).isSelfAdjoint).mp
    (by simpa only [Algebra.algebraMap_eq_smul_one] using hhi t x) z hz
  exact ⟨hl, hu.trans (mul_le_mul_of_nonneg_left (hnorm _ ⟨t, ht, rfl⟩) hD)⟩

end Submission.Obl.Root
