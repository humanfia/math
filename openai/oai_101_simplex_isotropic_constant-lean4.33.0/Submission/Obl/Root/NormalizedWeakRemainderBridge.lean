import Submission.Obl.Root.WeakNormalizedRemainder
import Submission.Obl.Root.NormalizedWeakDerivatives
import Submission.Obl.Root.WeakEntropyBridge

open MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix.Norms.L2Operator

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.Root

open Submission.Lib.EntropyRemainder
open Submission.Lib.EntropyTools (rigidityWeight)
open Submission.Obl.Entropy__smooth_approximation (Regular density)
open Submission.Obl.Entropy__affine_exponential_moments

variable {m : ℕ}
local notation "Sym" => selfAdjoint (Mat m)
local notation "γ" => stdGaussian (E m)

/-- Convert the weak remainder into the precise input used by both final
entropy and simplex reductions. -/
theorem normalized_transport_remainder {V : E m → ℝ} (hV : Regular V)
    (T : NormalizedWeakTransport V) {Z : Fin m → E m → Sym}
    {K Db Df : Fin m → E m → Mat m}
    (hr : WeakRemainder.Regularity T.parameter K Db Df)
    (hZ : ∀ r, SquareIntegrable (fun x => (Z r x : Mat m)))
    (hw : ∀ i j, GaussianH1Duality.HasWeakGradient (fun x => T.parameter x i j)
      (fun r x => (Z r x : Mat m) i j))
    (hchain : WeakRemainder.SpectralChain T.parameter T.hermitian
      (fun r x => (Z r x : Mat m)) K Db Df)
    (henergy : (∑ r, fieldEnergy (fun x => (Z r x : Mat m))) -
        (∑ r, fieldEnergy (K r)) +
        WeakRemainder.separationSurplus T.parameter T.hermitian
          (fun r x => (Z r x : Mat m)) ≤ fieldEnergy (multiplierField T.parameter)) :
    ∃ hB : (WeakEntropyBridge.gram T.parameter).PosSemidef,
      WeakEntropyBridge.residualEnergy T.parameter / 500 +
        (∑ i, rigidityWeight (hB.isHermitian.eigenvalues i)) / 1000 ≤
      2 * densityEntropy (density V) - 2 * (m : ℝ) - Real.log (densityCov (density V)).det := by
  obtain ⟨C, D, hF, hFi⟩ := T.bilipschitz
  have hlaw : Measure.map T.transport γ =
      volume.withDensity (fun x => ENNReal.ofReal (density V x)) := by
    rw [T.transport_eq]
    exact T.law
  have hJac : ∀ᵐ x ∂γ, HasFDerivAt T.transport
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (cfc hazard (T.parameter x))) x := by
    rw [T.transport_eq]
    exact T.derivative
  have hm : Measurable (density V) := (Real.continuous_exp.comp hV.1.1.continuous.neg).measurable
  obtain ⟨hB, hh⟩ := WeakRemainder.normalized_remainder T.transport hF hm
    (fun x => Real.exp_pos (-V x)) hV.2.1 hV.2.2.1 hV.2.2.2.1 hV.2.2.2.2
    hlaw hr hJac T.mean_entry_zero hZ (fun r x => (Z r x).property) hw hchain henergy
  refine ⟨hB, ?_⟩
  change _ ≤ 2 * (-(∫ x, density V x * Real.log (density V x))) -
    2 * (m : ℝ) - Real.log (covarianceOfDensity (density V)).det
  simpa only [WeakEntropyBridge.coefficients, WeakEntropyBridge.residualEnergy,
    firstCoeff, nonlinearPart, linearPart, fieldEnergy, Matrix.of_apply,
    Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] using hh

end Submission.Obl.Root
