-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/BackwardFlowSequence.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added.
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.BackwardSliceSequence

set_option maxSynthPendingDepth 3


set_option autoImplicit false
noncomputable section
namespace DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
open DifferentialGeometry.CheegerGromovCompactness CanonicalNeighborhood
open scoped ContDiff
universe u uE uH
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  (F : PointedFlowData.{u, uE, uH} (I := I) ancientTimeInterval)
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact

def backwardFlowSequence (tau : ℕ → ℝ) (htau : ∀ i, 0 < tau i) (q : ℕ → F.M) :
    PointedFlowSeq.{u, uE, uH} (I := I) := by
  let _ : CompleteSpace E := FiniteDimensional.complete ℝ E
  exact { D := ancientTimeInterval
          term := fun i => curvatureNormalizedFlow F rfl rfl (-tau i) (tau i)⁻¹
            (inv_pos.mpr (htau i)) (neg_nonpos.mpr (htau i).le) (q i) }

theorem backwardFlowSequence_metric
    (tau : ℕ → ℝ) (htau : ∀ i, 0 < tau i) (q : ℕ → F.M) (i : ℕ) (t : ℝ) :
    ((backwardFlowSequence F tau htau q).term i).S.base.metric t =
      scaleMetric (tau i)⁻¹ (inv_pos.mpr (htau i))
        (F.S.base.metric (tau i * (t - 1))) := by
  change scaleMetric (tau i)⁻¹ (inv_pos.mpr (htau i)) (F.S.base.metric (-tau i + t / (tau i)⁻¹)) = _
  congr 2
  rw [div_inv_eq_mul]
  ring

theorem backwardFlowSequence_atZero
    (tau : ℕ → ℝ) (htau : ∀ i, 0 < tau i) (q : ℕ → F.M) :
    (backwardFlowSequence F tau htau q).atZero = backwardSliceSequence F tau htau q := by
  simp only [backwardFlowSequence, PointedFlowSeq.atZero, PointedFlowSeq.atTime,
    PointedFlowData.atTime, curvatureNormalizedFlow, curvatureNormalizedSolution,
    SolutionOn.timeRestrict, parabolicSolution, parabolicFamily, SolutionOn.family, backwardSliceSequence,
    parabolicTime_zero]

end DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

end
