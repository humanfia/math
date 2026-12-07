-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Spectral/FiniteDimensional/LeastEigenvector.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added.
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Mathlib.Analysis.Normed.Module.RCLike.Real

set_option maxSynthPendingDepth 3


noncomputable section
open Set Metric
open scoped InnerProductSpace

namespace DifferentialGeometry.Analysis

theorem exists_unit_least_eigenvector
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E]
    (A : E →L[ℝ] E) (hA : IsSelfAdjoint A) :
    ∃ (μ : ℝ) (w : E), ‖w‖ = 1 ∧ A w = μ • w ∧
      ∀ x : E, ‖x‖ = 1 → μ ≤ ⟪A x, x⟫_ℝ := by
  obtain ⟨w, hw, hmin⟩ := (isCompact_sphere (0 : E) 1).exists_isMinOn
    (NormedSpace.sphere_nonempty.mpr zero_le_one) A.reApplyInnerSelf_continuous.continuousOn
  have hnorm : ‖w‖ = 1 := by simpa only [mem_sphere_zero_iff_norm] using hw
  have heigen := hA.eq_smul_self_of_isLocalExtrOn_real
    (show IsLocalExtrOn A.reApplyInnerSelf (sphere (0 : E) ‖w‖) w from
      hnorm ▸ Or.inl hmin.isLocalMinOn)
  refine ⟨⟪A w, w⟫_ℝ, w, hnorm, ?_, ?_⟩
  · simpa [ContinuousLinearMap.rayleighQuotient, ContinuousLinearMap.reApplyInnerSelf_apply,
      hnorm] using heigen
  · intro x hx
    exact hmin (mem_sphere_zero_iff_norm.mpr hx)

end DifferentialGeometry.Analysis
