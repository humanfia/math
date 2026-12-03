import Submission.Obl.Root.HazardCoordinates
import Submission.Obl.Root.BoxContinuation

open Set Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator

namespace Submission.Obl.Root

open Submission.Lib.GaussianTransport

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Continuation of the Gaussian normalization map on the positive definite
cone. Hazard coordinates reduce its initial map to the identity. -/
theorem exists_positive_zero_of_gaussian_homotopy
    (F : ℝ → selfAdjoint (Matrix ι ι ℝ) → selfAdjoint (Matrix ι ι ℝ))
    (hF : ContinuousOn (fun p : ℝ × selfAdjoint (Matrix ι ι ℝ) => F p.1 p.2)
      (Icc (0 : ℝ) 1 ×ˢ {P : selfAdjoint (Matrix ι ι ℝ) | (P : Matrix ι ι ℝ).PosDef}))
    (hinit : ∀ P : selfAdjoint (Matrix ι ι ℝ), (P : Matrix ι ι ℝ).PosDef →
      F 0 P = selfAdjointCFC inverseGaussianHazard P)
    {K : Set (selfAdjoint (Matrix ι ι ℝ))} (hK : IsCompact K)
    (hKpos : ∀ P ∈ K, (P : Matrix ι ι ℝ).PosDef)
    (hzero : ∀ t ∈ Icc (0 : ℝ) 1, ∀ P : selfAdjoint (Matrix ι ι ℝ),
      (P : Matrix ι ι ℝ).PosDef → F t P = 0 → P ∈ K) :
    ∃ P : selfAdjoint (Matrix ι ι ℝ), (P : Matrix ι ι ℝ).PosDef ∧ F 1 P = 0 := by
  letI := finiteDimensional_selfAdjointMatrix (ι := ι)
  obtain ⟨R, _, hb⟩ := exists_bound_hazard_coordinates_of_compact hK hKpos hzero
  have h0 (A : selfAdjoint (Matrix ι ι ℝ)) : F 0 (selfAdjointCFC gaussianHazard A) = A := by
    rw [hinit _ (posDef_cfc_gaussianHazard A.property)]
    exact (gaussianHazardHomeomorph (ι := ι)).symm_apply_apply A
  obtain ⟨A, hA⟩ := BoxHomotopy.exists_zero_of_continuous_homotopy
    (fun t A => F t (selfAdjointCFC gaussianHazard A))
    (continuousOn_hazard_coordinates_of_positive hF) h0 R
    (fun t ht A he => (hb t ht A he).le)
  exact ⟨selfAdjointCFC gaussianHazard A, posDef_cfc_gaussianHazard A.property, hA⟩

/-- The quantitative lower and upper matrix bounds suffice for the
normalization zero; no degree hypothesis is needed. -/
theorem exists_positive_zero_of_gaussian_homotopy_bounds
    (F : ℝ → selfAdjoint (Matrix ι ι ℝ) → selfAdjoint (Matrix ι ι ℝ))
    (hF : ContinuousOn (fun p : ℝ × selfAdjoint (Matrix ι ι ℝ) => F p.1 p.2)
      (Icc (0 : ℝ) 1 ×ˢ {P : selfAdjoint (Matrix ι ι ℝ) | (P : Matrix ι ι ℝ).PosDef}))
    (hinit : ∀ P : selfAdjoint (Matrix ι ι ℝ), (P : Matrix ι ι ℝ).PosDef →
      F 0 P = selfAdjointCFC inverseGaussianHazard P)
    {a b : ℝ} (ha : 0 < a)
    (hzero : ∀ t ∈ Icc (0 : ℝ) 1, ∀ P : selfAdjoint (Matrix ι ι ℝ),
      (P : Matrix ι ι ℝ).PosDef → F t P = 0 →
        a • (1 : Matrix ι ι ℝ) ≤ (P : Matrix ι ι ℝ) ∧ ‖P‖ ≤ b) :
    ∃ P : selfAdjoint (Matrix ι ι ℝ), (P : Matrix ι ι ℝ).PosDef ∧ F 1 P = 0 := by
  exact exists_positive_zero_of_gaussian_homotopy F hF hinit
    (NormalizationBounds.normalizationRegion_isCompact a b)
    (fun P hP => posDef_of_pos_scalar_le ha hP.1) hzero

end Submission.Obl.Root
