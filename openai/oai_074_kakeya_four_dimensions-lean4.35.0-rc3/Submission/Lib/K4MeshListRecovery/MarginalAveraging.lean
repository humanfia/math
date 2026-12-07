import Submission.Lib.K4MeshListRecovery.MarginalVariation
import Submission.Lib.K4ModelReduction.CellAveraging
import Submission.Lib.K4MarginalAveraging.MarginalAveraging

/-!
Adapted from: here:o064

Hidden-coordinate integration commutes with base-cell averaging.  Together
with joint L1 contraction this transfers polynomial fiber estimates to the
original observed joint law without exposing any hidden coordinate.
-/

namespace Submission.Lib.K4MeshListRecovery

open Finset MeasureTheory
open Submission.Lib.K4ModelReduction

theorem integrable_meshCell_prod
    {Y : Type*} [MeasurableSpace Y] (ν : Measure Y) [SFinite ν]
    (f : ℝ → Y → ℝ) (hf : Integrable (Function.uncurry f) (volume.prod ν))
    {ρ : ℝ} (hρ : 0 < ρ) (x : ℝ) :
    Integrable (Function.uncurry f)
      ((ProbabilityTheory.cond volume (meshCell ρ x)).prod ν) := by
  rw [ProbabilityTheory.cond, Measure.prod_smul_left]
  apply (hf.mono_measure (Measure.prod_mono Measure.restrict_le_self le_rfl)).smul_measure
  rw [meshCell_volume]
  exact ENNReal.inv_ne_top.mpr (ne_of_gt (ENNReal.ofReal_pos.mpr hρ))

/-- Fubini on the finite base cell is valid at every cell, without a
pointwise integrability assertion on every hidden fiber. -/
theorem meshAverage_marginal_commute
    {Y : Type*} [MeasurableSpace Y] (ν : Measure Y) [SFinite ν]
    (f : ℝ → Y → ℝ) (hf : Integrable (Function.uncurry f) (volume.prod ν))
    {ρ : ℝ} (hρ : 0 < ρ) (x : ℝ) :
    meshAverage (fun u => ∫ y, f u y ∂ν) ρ x =
      ∫ y, meshAverage (fun u => f u y) ρ x ∂ν := by
  have : IsProbabilityMeasure (ProbabilityTheory.cond volume (meshCell ρ x)) :=
    meshCell_law_isProbabilityMeasure hρ x
  exact Submission.Lib.K4MarginalAveraging.meshAverage_integral_of_integrable ν
    (fun y u => f u y) ρ x (integrable_meshCell_prod ν f hf hρ x).swap

/-- Marginal mesh error is at most the error before integrating hidden
variables. All finite tags are retained jointly on both sides. -/
theorem marginal_mesh_vector_error_le
    {Y β : Type*} [MeasurableSpace Y] [Fintype β]
    (ν : Measure Y) [SFinite ν] (f : ℝ → Y → β → ℝ)
    {ρ : ℝ} (hρ : 0 < ρ)
    (hf : ∀ a, Integrable (fun q : ℝ × Y => f q.1 q.2 a) (volume.prod ν))
    (havg : ∀ a, Integrable (fun q : ℝ × Y =>
      meshAverage (fun u => f u q.2 a) ρ q.1) (volume.prod ν)) :
    (∫⁻ x : ℝ, ENNReal.ofReal (∑ a,
      |(∫ y, f x y a ∂ν) - meshAverage (fun u => ∫ y, f u y a ∂ν) ρ x|)) ≤
      ∫⁻ q : ℝ × Y, ENNReal.ofReal (∑ a,
        |f q.1 q.2 a - meshAverage (fun u => f u q.2 a) ρ q.1|) ∂volume.prod ν := by
  have hcomm (a : β) (x : ℝ) :=
    meshAverage_marginal_commute ν (fun u y => f u y a) (hf a) hρ x
  simp_rw [hcomm]
  exact lintegral_marginal_vector_difference_le volume ν f
    (fun x y a => meshAverage (fun u => f u y a) ρ x) hf havg

end Submission.Lib.K4MeshListRecovery
