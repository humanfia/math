import Submission.Obl.Root.MeasurableMatrixCalculus
import Submission.Obl.Entropy__first_chaos_absorption.Certificates
import Submission.Obl.Entropy__first_chaos_absorption.Transfer
import Submission.Lib.EntropyRemainder.Interfaces

open Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace Submission.Obl.Root.MeasurableAbsorption

open Submission.Lib.EntropyTools Submission.Lib.EntropyRemainder
open Submission.Obl.Entropy__first_chaos_absorption

set_option backward.isDefEq.respectTransparency false

variable {m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "Mat" => Matrix (Fin m) (Fin m) ℝ
local notation "γ" => stdGaussian E

/-- First-chaos absorption needs only a bounded measurable field, rather than
any derivatives or continuity of the field. -/
theorem absorption {A : E → Mat} (hA : ∀ x, (A x).IsHermitian)
    (hAm : ∀ i j, Measurable (fun x => A x i j))
    {R : ℝ} (hAb : ∀ᵐ x ∂γ, ∀ i j, |A x i j| ≤ R)
    (hmean : ∀ i j, (∫ x, A x i j ∂γ) = 0)
    (hB : (firstGram A).PosSemidef) :
    absorptionCost A ≤ (69 / 500) * fieldEnergy (nonlinearPart A) -
      (∑ i, rigidityWeight (hB.isHermitian.eigenvalues i)) / 1000 := by
  have hL2 (i j) : MemLp (fun x => A x i j) 2 γ :=
    (MeasurableMatrixCalculus.memLp_top_entries hAm hAb i j).mono_exponent le_top
  have hpint (i j) : Integrable (fun x => cfc pValue (A x) i j) γ :=
    (MeasurableMatrixCalculus.memLp_top_cfc hA hAm hAb continuous_pValue i j).integrable
      le_top
  have hsecond (i j) : (∫ x, (A x * A x) i j ∂γ) = firstGram A i j +
      ∫ x, (nonlinearPart A x * nonlinearPart A x) i j ∂γ :=
    congrArg (fun M : Mat => M i j) (matrix_second_moment hL2)
  have hmain := absorption_from_scalar hA (nonlinearPart_isHermitian hA) hB
    (fun i j => (hL2 i j).integrable (by norm_num))
    (matrix_square_integrable A hL2)
    (matrix_square_integrable (nonlinearPart A) (nonlinearPart_memLp hL2))
    hmean hsecond hpint
    (fun z hz a => quadratic_minorant
      (fun a ha => (pValue_lower_bounds a).1 ha)
      (fun a ha => (pValue_lower_bounds a).2.1 ha)
      (fun a ha => (pValue_lower_bounds a).2.2 ha)
      (rigidityCutoff_pos hz) (rigidityCutoff_le z) a)
    yCostValue_le (fun z hz r hr e he => scalar_absorption_bound hz hr he)
  have hp : scalarP = pValue := frozen_p_eq
  have hc : absorptionWeight = yCostValue := frozen_cost_eq
  simpa only [absorptionCost, fieldEnergy, expectation, dualS, dualDenom, dualRho,
    hp, hc] using hmain

end Submission.Obl.Root.MeasurableAbsorption
