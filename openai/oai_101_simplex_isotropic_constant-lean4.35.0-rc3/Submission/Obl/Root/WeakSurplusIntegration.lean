import Submission.Obl.Root.WeakRemainderBudgets
import Submission.Obl.Root.MeasurableSeparation
import Submission.Lib.PairEstimate.Integration

open MeasureTheory ProbabilityTheory
open scoped BigOperators

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.Root.WeakSurplusIntegration

open Submission.Lib.EntropyRemainder
open Submission.Obl.Entropy__two_eigenvalue_matrix_bridge (rotate)

variable {m : ℕ} {A : E m → Mat m} {Z K : Fin m → E m → Mat m}
local notation "γ" => stdGaussian (E m)

/-- The spectral surplus is integrable without continuity of A or derivatives
of Z: the cutoff-projector representation only needs a bounded measurable A. -/
theorem separation_integrable (hA : ∀ x, (A x).IsHermitian)
    (hAm : ∀ i j, Measurable (fun x => A x i j))
    {R : ℝ} (hAb : ∀ᵐ x ∂γ, ∀ i j, |A x i j| ≤ R)
    (hZ : ∀ r, SquareIntegrable (Z r)) :
    Integrable (fun x => ∑ r, ∑ i, ∑ j,
      separationWeight ((hA x).eigenvalues i) ((hA x).eigenvalues j) *
        (rotate (hA x).eigenvectorUnitary (Z r x)) i j ^ 2) γ := by
  have hlog : Continuous (fun a => Real.log (hazard a)) :=
    Submission.Lib.GaussianTransport.contDiff_gaussianHazard.continuous.log
      (fun a => (Submission.Lib.GaussianTransport.gaussianHazard_pos a).ne')
  have hs (r : Fin m) := MeasurableSeparation.integrable_separation
    (μ := γ) (A := A) (Z := Z r) (v := fun a => Real.log (hazard a))
    hA hAm hAb (hZ r) hlog
  exact integrable_finsetSum Finset.univ fun r _ => hs r

/-- The pointwise spectral estimate can hold only almost everywhere, as is
natural for weak Jacobian derivatives. Its integral still gives exactly the
energy premise in the normalized weak remainder theorem. -/
theorem integrate_surplus_ae (hA : ∀ x, (A x).IsHermitian)
    (hAm : ∀ i j, Measurable (fun x => A x i j))
    {R₀ : ℝ} (hAb : ∀ᵐ x ∂γ, ∀ i j, |A x i j| ≤ R₀)
    (hZ : ∀ r, SquareIntegrable (Z r)) (hK : ∀ r, SquareIntegrable (K r))
    {R : E m → ℝ} (hR : Integrable R γ)
    (hpoint : ∀ᵐ x ∂γ,
      (∑ r, ∑ i, ∑ j, (Z r x i j)^2) - (∑ r, ∑ i, ∑ j, (K r x i j)^2) +
        (∑ r, ∑ i, ∑ j,
          separationWeight ((hA x).eigenvalues i) ((hA x).eigenvalues j) *
            (rotate (hA x).eigenvectorUnitary (Z r x)) i j ^ 2) ≤ R x) :
    (∑ r, fieldEnergy (Z r)) - (∑ r, fieldEnergy (K r)) +
      WeakRemainder.separationSurplus A hA Z ≤ expectation R := by
  have hZi (r : Fin m) := Submission.Lib.PairEstimate.integrable_squareSum (hZ r)
  have hKi (r : Fin m) := Submission.Lib.PairEstimate.integrable_squareSum (hK r)
  have hZsum := integrable_finsetSum Finset.univ fun r _ => hZi r
  have hKsum := integrable_finsetSum Finset.univ fun r _ => hKi r
  have hS := separation_integrable hA hAm hAb hZ
  have hh := integral_mono_ae ((hZsum.sub hKsum).add hS) hR hpoint
  simp only [Pi.add_apply, Pi.sub_apply] at hh
  erw [integral_add (hZsum.sub hKsum) hS, integral_sub hZsum hKsum,
    integral_finsetSum _ (fun r _ => hZi r), integral_finsetSum _ (fun r _ => hKi r)] at hh
  exact hh

end Submission.Obl.Root.WeakSurplusIntegration
