import Mathlib

namespace Submission.Obl.hs304_first_cyclic_homology_comparison

/-- A map between free rank-one integer modules is an isomorphism once its image contains a generator. -/
theorem linearMap_bijective_of_generator {M N : Type} [AddCommGroup M] [Module ℤ M] [AddCommGroup N] [Module ℤ N]
    (eM : M ≃ₗ[ℤ] ℤ) (eN : N ≃ₗ[ℤ] ℤ) (f : M →ₗ[ℤ] N)
    (a : M) (ha : eN (f a) = 1) : Function.Bijective f := by
  have hs : Function.Surjective f := by
    intro b
    refine ⟨eN b • a, ?_⟩
    apply eN.injective
    simp [ha]
  let g : ℤ →ₗ[ℤ] ℤ := eN.toLinearMap.comp (f.comp eM.symm.toLinearMap)
  have hgs : Function.Surjective g := eN.surjective.comp (hs.comp eM.symm.surjective)
  have hgi : Function.Injective g := IsNoetherian.injective_of_surjective_endomorphism g hgs
  refine ⟨?_, hs⟩
  intro b c hbc
  apply eM.injective
  apply hgi
  change eN (f (eM.symm (eM b))) = eN (f (eM.symm (eM c)))
  simpa using congrArg eN hbc

/-- Simple connectedness kills the first cubical homotopy group. -/
theorem pi_one_subsingleton {X : Type} [TopologicalSpace X] [SimplyConnectedSpace X] (x : X) :
    Subsingleton (HomotopyGroup.Pi 1 X x) :=
  (HomotopyGroup.pi1EquivFundamentalGroup (X := X) (x := x)).injective.subsingleton

end Submission.Obl.hs304_first_cyclic_homology_comparison
