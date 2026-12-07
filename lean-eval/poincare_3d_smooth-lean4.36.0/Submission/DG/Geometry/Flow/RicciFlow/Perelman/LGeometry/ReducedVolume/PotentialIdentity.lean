-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/ReducedVolume/PotentialIdentity.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added.
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.LGeometry.ReducedVolume.Defs
import Submission.DG.Geometry.Flow.RicciFlow.Entropy.W.Potential.Defs

set_option maxSynthPendingDepth 3



noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman

open DifferentialGeometry.PDE.RicciFlow.Entropy
open scoped ContDiff

variable {E H M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}

theorem perelmanPotential_redDensity
    (S : SolutionOn (I := I) (M := M) D) (T : ℝ) (x : M)
    {tau : ℝ} (htau : 0 < tau) :
    perelmanPotential (Module.finrank ℝ E) tau (fun y => redDensity S T x y tau) =
      fun y => redLength S T x y tau := by
  funext y
  dsimp only [perelmanPotential, redDensity]
  rw [Real.log_div (Real.exp_ne_zero _)
    (prefactor_pos (Module.finrank ℝ E) htau).ne']
  simp only [Real.log_exp]
  rw [log_prefactor (Module.finrank ℝ E) htau,
    Real.log_mul (by positivity : (4 * Real.pi : ℝ) ≠ 0) htau.ne']
  ring

theorem redDensity_eq_perelmanDensity
    (S : SolutionOn (I := I) (M := M) D) (T : ℝ) (x : M)
    {tau : ℝ} (htau : 0 < tau) :
    (fun y => redDensity S T x y tau) =
      perelmanDensity (Module.finrank ℝ E) tau (fun y => redLength S T x y tau) := by
  rw [← perelmanPotential_redDensity S T x htau]
  exact (density_potential (Module.finrank ℝ E)
    (fun y => redDensity S T x y tau) htau (fun _ => Real.exp_pos _)).symm

end DifferentialGeometry.PDE.RicciFlow.Perelman
