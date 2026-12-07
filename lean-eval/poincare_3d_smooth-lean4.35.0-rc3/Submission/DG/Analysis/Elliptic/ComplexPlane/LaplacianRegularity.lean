-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Elliptic/ComplexPlane/LaplacianRegularity.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added.
import Submission.DG.Analysis.InnerProductSpace.Laplacian

set_option maxSynthPendingDepth 3




noncomputable section

open InnerProductSpace Laplacian
open scoped ContDiff

namespace DifferentialGeometry.Analysis




theorem continuous_laplacian {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} (hf : ContDiff ℝ 2 f) : Continuous (laplacian f) := by
  exact continuous_iff_continuousAt.mpr (fun _ => hf.contDiffAt.continuousAt_laplacian)

end DifferentialGeometry.Analysis
