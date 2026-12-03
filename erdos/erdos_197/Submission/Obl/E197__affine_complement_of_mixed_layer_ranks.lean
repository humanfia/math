import Mathlib
import ChallengeDeps
import Submission.Lib.RankedDilation
import Submission.Lib.ResidueArcs
import Submission.Obl.E197__affine_complement_of_mixed_layer_ranks.Transfer
set_option linter.unusedVariables false

/-!
# `Submission.E197.affine_complement_of_mixed_layer_ranks`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.E197__affine_complement_of_mixed_layer_ranks`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/E197__affine_complement_of_mixed_layer_ranks/`
belong to this obligation.
-/

theorem Submission.E197.affine_complement_of_mixed_layer_ranks : ∀ (e : Bool → ℕ → ℕ) (d m : Submission.Lib.RankedDilation.Model) (i : ℕ → ℕ) (P Q : Submission.Lib.RankedDilation.Law), Submission.Lib.RankedDilation.AvoidingPartition e → d.Full e → m.Full e → Submission.Lib.RankedDilation.IsFactor d m i → Submission.Lib.RankedDilation.projectLaw i d.law = P → ∀ (c : Bool) (A : Set Submission.Lib.RankedDilation.Phase), MeasurableSet A → 0 < m.ordinaryHaar A → Submission.Lib.ResidueArcs.MixedAt m P c A → Submission.Lib.ResidueArcs.BalancedArcs m P (!c) → (∀ᵐ v ∂(ProbabilityTheory.expMeasure 1).prod m.haar, Submission.Lib.RankedDilation.weight Q m.haar (!c) v = Submission.Lib.RankedDilation.weight P m.haar (!c) (2 * v.1,v.2)) → ∀ᵐ s ∂m.ordinaryHaar.restrict A, ∀ᵐ x ∂ProbabilityTheory.expMeasure 1, ∃ b : Submission.Lib.RankedDilation.Phase, MeasureTheory.MeasurePreserving (fun z ↦ z + z + b) (Submission.Lib.ResidueArcs.fibre m s) (Submission.Lib.ResidueArcs.fibre m s) ∧ (fun z ↦ z + z + b) ⁻¹' Submission.Lib.ResidueArcs.region m Q (!c) x =ᵐ[Submission.Lib.ResidueArcs.fibre m s] (Submission.Lib.ResidueArcs.region m P (!c) x)ᶜ := by
  intro e d m i P Q he hd hm hi hP c A hA _ hmix hbal hcov
  exact Submission.Obl.E197__affine_complement_of_mixed_layer_ranks.affine_complement
    e d m i P Q he hd hm hi hP c A hA hmix hbal hcov
