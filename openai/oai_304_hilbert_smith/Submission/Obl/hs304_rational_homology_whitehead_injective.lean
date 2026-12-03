import Mathlib
import ChallengeDeps
import Submission.Lib.HS304HomotopyMaps
import Submission.Obl.hs304_rational_homology_whitehead_injective.Reduction
import Submission.Obl.hs304_rational_homology_whitehead_injective.Fiber
import Submission.Obl.hs304_homotopy_fiber_rational_acyclic
import Submission.Obl.hs304_acyclic_simply_connected_map_fiber_torsion
set_option linter.unusedVariables false

/-!
# `Submission.hs304_rational_homology_whitehead_injective`

The children give rational acyclicity of the based homotopy fiber and
torsion of its homotopy groups. A source kernel class lifts to that fiber,
so its projection has finite order. The localization criterion then gives
injectivity of the specific rational tensor map in the frozen statement.
-/

theorem Submission.hs304_rational_homology_whitehead_injective : ∀ (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y], SimplyConnectedSpace X → SimplyConnectedSpace Y → ∀ f : ContinuousMap X Y, (∀ q : ℕ, CategoryTheory.IsIso (((AlgebraicTopology.singularHomologyFunctor.{0, 0, 1} (ModuleCat.{0} ℚ) q).obj (ModuleCat.of ℚ ℚ)).map (TopCat.ofHom f))) → ∀ (m : ℕ) (x : X), Function.Injective (TensorProduct.map (LinearMap.id : ℚ →ₗ[ℤ] ℚ) (Submission.Lib.HS304HomotopyMaps.inducedMapHom (m + 1) x f).toAdditive.toIntLinearMap) := by
  intro X Y _ _ hX hY f hf m x
  apply (Submission.Obl.hs304_rational_homology_whitehead_injective.rational_inducedMap_injective_iff
    m x f).mpr
  intro a ha
  obtain ⟨b, hb⟩ :=
    Submission.Obl.hs304_rational_homology_whitehead_injective.fiber_kernel_lift m x f a ha
  have hF := Submission.hs304_homotopy_fiber_rational_acyclic X Y hX hY f x hf
  have ht := Submission.hs304_acyclic_simply_connected_map_fiber_torsion X Y hX hY f x hF
    (m + 1) (Submission.Obl.hs304_rational_homology_whitehead_injective.fiberPoint f x) b
  rw [← hb]
  exact (Submission.Lib.HS304HomotopyMaps.inducedMapHom (m + 1)
    (Submission.Obl.hs304_rational_homology_whitehead_injective.fiberPoint f x)
    (Submission.Obl.hs304_rational_homology_whitehead_injective.fiberProjection f x)).isOfFinOrder ht
