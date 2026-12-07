import Mathlib
import ChallengeDeps
import Submission.Obl.DeploymentSmallComplete.Complete
set_option linter.unusedVariables false

/-!
# Small Borel complete sets

Restrict the ambient enumeration to the Borel subequivalence relation. Reciprocal class
sizes are measurable by the accepted enumeration theorem. The small complete set is obtained
from finite separating partitions, averaging over their atom orderings, and dominated convergence.
-/

theorem Submission.DeploymentSmallComplete : ∀ (Z : Type) (_ : MeasurableSpace Z) (_ : StandardBorelSpace Z) (ν : MeasureTheory.Measure Z) (_ : MeasureTheory.IsFiniteMeasure ν) (R : Setoid Z) (ψ : FixedPrice.Graphing ν), (∀ z w : Z, R.r z w ↔ FixedPrice.Graphing.Step ψ z w) → ∀ U : Setoid Z, U ≤ R → MeasurableSet {p : Z × Z | (U).r p.1 p.2} → Measurable (fun z : Z => (ENat.toENNReal (Set.encard {w : Z | (U).r z w}))⁻¹) ∧ ∀ e : ENNReal, 0 < e → ∃ M : Set Z, MeasurableSet M ∧ (∀ z : Z, ∃ w ∈ M, U.r z w) ∧ ν M ≤ (MeasureTheory.lintegral ν (fun z : Z => (ENat.toENNReal (Set.encard {w : Z | (U).r z w}))⁻¹)) + e := by
  intro Z _ _ ν _ R ψ hR U hUR hU
  let A := Submission.Lib.GraphingTools.GraphingOps.subrelation ψ U.r hU
  have hA : ∀ z w, U.r z w ↔ FixedPrice.Graphing.Step A z w := by
    intro z w
    exact (Submission.Lib.GraphingTools.GraphingOps.step_subrelation ψ U.r hU
      (fun z w h => (hR z w).mp (hUR h)) z w).symm
  exact ⟨Submission.Obl.DeploymentSmallComplete.measurable_reciprocal U A hA,
    Submission.Obl.DeploymentSmallComplete.enumerated_small_complete U A hA⟩
