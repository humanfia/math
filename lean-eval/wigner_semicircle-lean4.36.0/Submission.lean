import ChallengeDeps
import Submission.Helpers
import Submission.Walks
import Submission.Moments
import Submission.Concentration
import Submission.Transfer

open LeanEval.Analysis.WignerSemicircleProblem
open scoped ENNReal NNReal Topology
open MeasureTheory ProbabilityTheory Filter

namespace Submission

theorem wigner_semicircle {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → ℕ → Ω → ℝ)
    (_hX_meas : ∀ i j, Measurable (X i j))
    (_hX_indep : iIndepFun
      (fun ij : {p : ℕ × ℕ // p.1 ≤ p.2} => X ij.val.1 ij.val.2) μ)
    (_hX_iid : ∀ i j i' j', i ≤ j → i' ≤ j' →
      ProbabilityTheory.IdentDistrib (X i j) (X i' j') μ μ)
    (_hX_int : ∀ i j, i ≤ j → Integrable (X i j) μ)
    (_hX_sq_int : ∀ i j, i ≤ j → Integrable (fun ω => (X i j ω) ^ 2) μ)
    (_hX_mean : ∀ i j, i ≤ j → ∫ ω, X i j ω ∂μ = 0)
    (_hX_var : ∀ i j, i ≤ j → ∫ ω, (X i j ω) ^ 2 ∂μ = 1) :
    ∀ᵐ ω ∂μ,
      ∀ (f : ℝ → ℝ), Continuous f → (∃ M, ∀ x, ‖f x‖ ≤ M) →
        Tendsto
          (fun n : ℕ =>
            ∫ x, f x ∂ (empiricalSpectralMeasureHerm
              (wignerMatrix_isHermitian X n ω)).map
                (fun x : ℝ => x / Real.sqrt n))
          atTop (𝓝 (∫ x, f x ∂semicircleLaw)) := by
  let h : Helpers.WignerEntryFamily μ X :=
    Helpers.wignerEntryFamily_of_hypotheses μ X
      _hX_meas _hX_indep _hX_iid _hX_int _hX_sq_int _hX_mean _hX_var
  filter_upwards [Transfer.ae_tendsto_originalESDProbability h]
      with ω weakLimit
  intro f fContinuous fBounded
  let boundedFunction : BoundedContinuousFunction ℝ ℝ :=
    { toFun := f
      continuous_toFun := fContinuous
      map_bounded' := by
        obtain ⟨bound, boundPointwise⟩ := fBounded
        exact ⟨2 * bound,
          BoundedContinuousFunction.dist_le_two_norm' boundPointwise⟩ }
  have probabilityIntegralLimit :=
    (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp weakLimit)
      boundedFunction
  change Tendsto
    (fun n => ∫ x, f x ∂(Transfer.originalESDProbability X n ω : Measure ℝ))
    atTop
    (𝓝 (∫ x, f x ∂(Moments.semicircleProbability : Measure ℝ)))
      at probabilityIntegralLimit
  have originalIntegralLimit : Tendsto
      (fun n => ∫ x, f x ∂(Transfer.originalESDProbability X n ω : Measure ℝ))
      atTop (𝓝 (∫ x, f x ∂semicircleLaw)) := by
    simpa only [Moments.coe_semicircleProbability] using
      probabilityIntegralLimit
  apply (tendsto_congr' ?_).2 originalIntegralLimit
  filter_upwards [eventually_gt_atTop 0] with n nPos
  rw [Transfer.coe_originalESDProbability_of_pos X nPos]

end Submission
