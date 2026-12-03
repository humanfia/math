import Submission.Obl.Root.WeakPairEstimate
import Submission.Obl.Root.WeakRemainderAssembly
import Submission.Obl.Root.WeakCovarianceCompletion
import Submission.Obl.Root.WeakChaosResolvent
import Submission.Obl.Root.MeasurableAbsorption

open MeasureTheory ProbabilityTheory
open scoped BigOperators

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.Root.WeakRemainder

open Submission.Lib.EntropyRemainder
open Submission.Lib.EntropyTools (rigidityWeight)

variable {m : ℕ} {A : E m → Mat m} {Z K Db Df : Fin m → E m → Mat m}
local notation "γ" => stdGaussian (E m)

/-- All analytic and matrix remainder estimates combined for a normalized weak
transport. The energy surplus is the only transport PDE input. -/
theorem normalized_remainder (F : E m ≃ₜ E m) {C : NNReal} (hF : LipschitzWith C F)
    {f : E m → ℝ} (hfm : Measurable f) (hf0 : ∀ x, 0 < f x)
    (hf : Integrable f volume) (hprob : (∫ x, f x) = 1)
    (hf2 : Integrable (fun x => f x * ‖x‖ ^ 2) volume)
    (hfent : Integrable (fun x => f x * Real.log (f x)) volume)
    (hlaw : Measure.map F γ = volume.withDensity (fun x => ENNReal.ofReal (f x)))
    (hr : Regularity A K Db Df)
    (hJac : ∀ᵐ x ∂γ, HasFDerivAt F (Matrix.toEuclideanCLM (𝕜 := ℝ) (cfc hazard (A x))) x)
    (hmean : ∀ i j, (∫ x, A x i j ∂γ) = 0)
    (hZ : ∀ r, SquareIntegrable (Z r)) (hZs : ∀ r x, (Z r x).IsHermitian)
    (hw : ∀ i j, GaussianH1Duality.HasWeakGradient (fun x => A x i j)
      (fun r x => Z r x i j))
    (hchain : SpectralChain A hr.hermitian Z K Db Df)
    (henergy : (∑ r, fieldEnergy (Z r)) - (∑ r, fieldEnergy (K r)) +
      separationSurplus A hr.hermitian Z ≤ fieldEnergy (multiplierField A)) :
    ∃ hB : (firstGram A).PosSemidef,
      fieldEnergy (nonlinearPart A) / 500 +
        (∑ i, rigidityWeight (hB.isHermitian.eigenvalues i)) / 1000 ≤
      2 * (-(∫ x, f x * Real.log (f x))) - 2 * (m : ℝ) -
        Real.log (covarianceOfDensity f).det := by
  obtain ⟨R, hR⟩ := hr.bounded
  obtain ⟨g, hgs, hg, hdiv, hchaos⟩ := WeakChaosResolvent.chaos_estimate
    hr.hermitian hr.measurable hR hmean hZ hZs hw
  have hpair := integrated_pair hr hZ hZs hchain hgs hg
  obtain ⟨u, v, hu, hv, hweak, hmatrix⟩ := assembly hr hpair.1 hgs hg hdiv
  have hB := firstGram_posSemidef hr.hermitian
  have habs := MeasurableAbsorption.absorption hr.hermitian hr.measurable hR hmean hB
  have hcov := WeakCovarianceCompletion.completion F hF hr.hermitian hr.measurable hR
    hfm hf0 hf hprob hf2 hfent hlaw hJac K hr.K_memLp hr.K_hermitian hr.K_weak
    (dualS (firstGram A)) (dualS_posDef hB) u v hu hv hweak
  change 2 * (m : ℝ) + Real.log (covarianceOfDensity f).det +
      2 * (∫ x, f x * Real.log (f x)) ≤
    fieldEnergy A - fieldEnergy (multiplierField A) - (∑ r, fieldEnergy (K r)) +
      expectation (fun x => Matrix.trace ((dualS (firstGram A) - 1) * covarianceRemainder A K x)) +
      weightedEnergy (dualS (firstGram A)) u +
      (∑ r, weightedEnergy (dualS (firstGram A)) (v r)) -
      Real.log (dualS (firstGram A)).det at hcov
  change fieldEnergy A - (∑ r, fieldEnergy (Z r)) + chaosBudget A Z g ≤
    -(7/50) * fieldEnergy (nonlinearPart A) at hchaos
  refine ⟨hB, ?_⟩
  linarith only [henergy, hchaos, hpair.2, hmatrix, habs, hcov]

end Submission.Obl.Root.WeakRemainder
