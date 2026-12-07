-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/ReducedVolume/Measure.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added.
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.LGeometry.ReducedVolume.Defs
import Submission.DG.Analysis.Integration.Measure.Riemannian.Invariance

set_option maxSynthPendingDepth 3


noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman

open MeasureTheory
open Integral.Measure (riemannianVolumeMeasure)
open scoped ContDiff

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
variable {D : Geometry.Curvature.RealTimeInterval}

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

def redVolume (S : SolutionOn (I := I) (M := M) D) (T : ℝ) (x : M) (tau : ℝ) :
    ENNReal :=
  ∫⁻ y, ENNReal.ofReal (redDensity S T x y tau)
    ∂riemannianVolumeMeasure I M (S.base.metric (T - tau))

def redDensityMeasure (S : SolutionOn (I := I) (M := M) D) (T : ℝ) (x : M) (tau : ℝ) :
    Measure M :=
  (riemannianVolumeMeasure I M (S.base.metric (T - tau))).withDensity
    (fun y => ENNReal.ofReal (redDensity S T x y tau))

@[simp]
theorem redDensityMeasure_apply (S : SolutionOn (I := I) (M := M) D)
    (T : ℝ) (x : M) (tau : ℝ) {A : Set M} (hA : MeasurableSet A) :
    redDensityMeasure S T x tau A =
      ∫⁻ y in A, ENNReal.ofReal (redDensity S T x y tau)
        ∂riemannianVolumeMeasure I M (S.base.metric (T - tau)) :=
  withDensity_apply _ hA

theorem redDensityMeasure_univ (S : SolutionOn (I := I) (M := M) D)
    (T : ℝ) (x : M) (tau : ℝ) :
    redDensityMeasure S T x tau Set.univ = redVolume S T x tau := by
  rw [redDensityMeasure_apply _ _ _ _ MeasurableSet.univ]
  exact MeasureTheory.setLIntegral_univ _

end DifferentialGeometry.PDE.RicciFlow.Perelman
