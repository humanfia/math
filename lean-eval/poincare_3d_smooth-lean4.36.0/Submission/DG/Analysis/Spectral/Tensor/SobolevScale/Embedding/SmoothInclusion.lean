-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Spectral/Tensor/SobolevScale/Embedding/SmoothInclusion.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added.
import Submission.DG.Analysis.Spectral.Tensor.SobolevScale.Embedding.SmoothCompactSupportDense

set_option maxSynthPendingDepth 3


section

open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Analysis.Spectral

open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
  [T2Space M] [SigmaCompactSpace M]

theorem tensorHsInclusion_ccTensorToHs (g : SmoothRiemannianMetric I M)
    (s : ℕ) {τ σ : ℝ} (h : τ ≤ σ) (S : SmoothCcTensor g 0 s) :
    tensorHsInclusion h (ccTensorToHs (I := I) (M := M) g s σ S) =
      ccTensorToHs (I := I) (M := M) g s τ S := by
  ext i
  rw [tensorHsInclusion_coeff_apply, ccTensorToHs_coeff, ccTensorToHs_coeff]

end DifferentialGeometry.Analysis.Spectral

end
