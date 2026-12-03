import Mathlib
import ChallengeDeps
import Submission.Obl.hs304_acyclic_base_mapping_fiber_homology.DressData
set_option linter.unusedVariables false

/-!
# Rational homology of the mapping-path fiber

Apply the existing Dress model to the identity of the base and then to the
original map. Rational coefficient change and finite bicomplex collapse
supply the comparison. The only unproved input is the reused o099 theorem.
-/

theorem Submission.hs304_acyclic_base_mapping_fiber_homology : ∀ (X B : Type) [TopologicalSpace X] [TopologicalSpace B], SimplyConnectedSpace X → SimplyConnectedSpace B → ∀ (f : ContinuousMap X B) (x : X), (∀ q : ℕ, Subsingleton (((AlgebraicTopology.singularHomologyFunctor.{0, 0, 1} (ModuleCat.{0} ℚ) (q + 1)).obj (ModuleCat.of ℚ ℚ)).obj (TopCat.of B))) → ∀ q : ℕ, Nonempty ((((AlgebraicTopology.singularHomologyFunctor.{0, 0, 1} (ModuleCat.{0} ℚ) (q + 1)).obj (ModuleCat.of ℚ ℚ)).obj (TopCat.of ({ p : X × ContinuousMap ↥unitInterval B // p.2 0 = f p.1 ∧ p.2 1 = f x }))) ≃ₗ[ℚ] (((AlgebraicTopology.singularHomologyFunctor.{0, 0, 1} (ModuleCat.{0} ℚ) (q + 1)).obj (ModuleCat.of ℚ ℚ)).obj (TopCat.of X))) := by
  intro X B _ _ hX hB f x hAcyclic q
  let := hB
  let baseModel :=
    Submission.Obl.hs304_acyclic_base_mapping_fiber_homology.rationalDressData
      (TopCat.of B) (TopCat.of B) (f x) (f x) (ContinuousMap.id B) rfl hB
  let fiberModel :=
    Submission.Obl.hs304_acyclic_base_mapping_fiber_homology.rationalDressData
      (TopCat.of X) (TopCat.of B) x (f x) f rfl hX
  exact ⟨(Submission.Obl.hs304_acyclic_base_mapping_fiber_homology.comparisonFromRationalDressData
    (TopCat.of X) (TopCat.of B) (f x) f hAcyclic baseModel fiberModel (q + 1)).toLinearEquiv⟩
