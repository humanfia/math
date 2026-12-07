import Submission.Obl.Root.WeakRemainderExpansion
import Submission.Obl.Entropy__noncommuting_remainder_assembly.Pointwise
import Submission.Obl.Entropy__noncommuting_remainder_assembly.CommutatorInvariant

open MeasureTheory ProbabilityTheory
open scoped BigOperators ContDiff

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.Root.WeakRemainder

open Submission.Lib.EntropyRemainder

variable {m : ℕ} {A : E m → Mat m} {K Db Df g : Fin m → E m → Mat m}
local notation "γ" => stdGaussian (E m)

/-- The matrix completion estimates are pointwise and therefore unchanged
when the three derivative fields are interpreted weakly. -/
theorem pointwise_bound (hA : ∀ x, (A x).IsHermitian)
    (hp : ∀ a, 0 < scalarP a) (hg : ∀ r x, (g r x).IsHermitian) (x : E m) :
    core A K Db Df g x + commutator A K g x ≤ rightSide A K Db Df g x := by
  have hc := Submission.Obl.Entropy__noncommuting_remainder_assembly.commutator_bound_constants
    (firstCoeff A) (fun r => witnessW A K g r x) (cfc scalarB (A x))
    (firstCoeff_isHermitian hA) (cfc_predicate scalarB (A x))
  change commutator A K g x ≤ (42/37 : ℝ) * ∑ r, squareSum (witnessW A K g r x) at hc
  have hm := Submission.Obl.Entropy__noncommuting_remainder_assembly.pointwise_weighted_remainder
    (firstCoeff A) (firstCoeff_isHermitian hA) (A x) (nonlinearPart A x)
    (hA x) (nonlinearPart_isHermitian hA x) scalarB scalarH scalarP hp
    (fun r => derivativeResidual A K r x) (fun r => secondResidual A Db r x)
    (fun r => mixedResidual A K Db Df g r x) (fun r => g r x) (fun r => hg r x)
  have hcore : core A K Db Df g x ≤
      -Matrix.trace (dualH (firstGram A) * dualRho (firstGram A) * cfc scalarP (A x)) +
        Matrix.trace (nonlinearPart A x * nonlinearPart A x * cfc absorptionWeight (A x)) +
        ∑ r, ((40/37 : ℝ) * squareSum (witnessV A K g r x) +
          (27/592 : ℝ) * squareSum (g r x) + (40/3 : ℝ) * squareSum (secondResidual A Db r x) +
          (5/17 : ℝ) * squareSum (weightedM A K Db Df g r x)) := by
    convert! hm using 1 <;>
      simp only [core, dualH, dualT, dualS, dualDenom, firstGram, dualRho, witnessF,
        witnessV, squareSum, weightedM, absorptionWeight,
        Submission.Obl.Entropy__noncommuting_remainder_assembly.squareSum, Matrix.neg_mul] <;> rfl
  simp only [Finset.sum_add_distrib, Finset.mul_sum] at hc hcore
  simp only [rightSide, budget, Finset.sum_add_distrib]
  linarith only [hcore, hc]

/-- The complete noncommuting remainder assembly for bounded matrix H1 fields. -/
theorem assembly (hr : Regularity A K Db Df) (hp : ∀ a, 0 < scalarP a)
    (hgs : ∀ r x, (g r x).IsHermitian) (hg : ∀ r, SquareIntegrable (g r))
    (hdiv : WeakDivergence (nonlinearPart A) g) :
    ∃ u : E m → Mat m, ∃ v : Fin m → E m → Mat m,
      SquareIntegrable u ∧ (∀ r, SquareIntegrable (v r)) ∧
      WeakDivergence (fun x => u x - (jacobianField A x - multiplierField A x))
        (fun r x => v r x - K r x) ∧
      expectation (fun x => Matrix.trace ((dualS (firstGram A) - 1) * covarianceRemainder A K x)) +
        weightedEnergy (dualS (firstGram A)) u +
        (∑ r, weightedEnergy (dualS (firstGram A)) (v r)) - Real.log (dualS (firstGram A)).det ≤
      absorptionCost A + residualBudget A K Db Df g := by
  refine ⟨witnessU A Db, witnessV A K g, hr.U_memLp, hr.V_memLp hg,
    weak_witnesses hr hg hdiv, ?_⟩
  obtain ⟨hleft, hexact⟩ := exact_expansion hr hgs hg hdiv
  obtain ⟨hright, hbudget⟩ := hr.right_integral hg hp
  have hbound := integral_mono hleft hright (pointwise_bound hr.hermitian hp hgs)
  have habs : absorptionCost A =
      Matrix.trace (dualT (firstGram A)) - Real.log (dualS (firstGram A)).det -
        (∫ x, Matrix.trace (dualH (firstGram A) * dualRho (firstGram A) * cfc scalarP (A x)) ∂γ) +
        (∫ x, Matrix.trace (nonlinearPart A x * nonlinearPart A x * cfc absorptionWeight (A x)) ∂γ) := by
    simp only [absorptionCost, dualT, dualH, Matrix.neg_mul, expectation]
  rw [habs]
  change expectation (fun x => Matrix.trace (dualT (firstGram A) * covarianceRemainder A K x)) +
    weightedEnergy (dualS (firstGram A)) (witnessU A Db) +
    (∑ r, weightedEnergy (dualS (firstGram A)) (witnessV A K g r)) - _ ≤ _
  simp only [expectation] at hexact ⊢
  linarith only [hexact, hbudget, hbound]

end Submission.Obl.Root.WeakRemainder
