import Mathlib
import ChallengeDeps
import Submission.Lib.HS304LocalInterfaces
import Submission.Obl.hs304_first_cyclic_homology_comparison.SphereRealization
import Submission.Obl.hs304_first_cyclic_homology_comparison.CyclicAlgebra
import Submission.Obl.hs304_first_cyclic_homology_comparison.HurewiczChoice
import Submission.Obl.hs304_rational_homology_flat_comparison
set_option linter.unusedVariables false

/-!
# The first cyclic homology comparison

Choose an integral homotopy generator and represent it by a map from the
Euclidean sphere. Naturality of the first nonzero Hurewicz map shows that its
homology image contains a generator. Both integral homology groups are free of
rank one, so the map is an isomorphism; flat scalar extension gives the stated
rational comparison.
-/

theorem Submission.hs304_first_cyclic_homology_comparison : ∀ (d : ℕ) (Y : TopCat.{0}), SimplyConnectedSpace Y → (∀ y : Y, Nonempty (HomotopyGroup.Pi (d + 2) Y y ≃* Multiplicative ℤ)) → (∀ (m : ℕ) (y : Y), m + 2 < d + 2 → Subsingleton (HomotopyGroup.Pi (m + 2) Y y)) → ∃ f : ContinuousMap (Submission.Lib.HS304LocalInterfaces.Sphere (d + 2)) Y, CategoryTheory.IsIso (((AlgebraicTopology.singularHomologyFunctor.{0, 0, 1} (ModuleCat.{0} ℚ) (d + 2)).obj (ModuleCat.of ℚ ℚ)).map (TopCat.ofHom f)) := by
  classical
  intro d Y hsc hcyclic hlow
  letI : SimplyConnectedSpace Y := hsc
  let y : Y := Classical.choice (inferInstance : Nonempty Y)
  obtain ⟨eπ⟩ := hcyclic y
  obtain ⟨γ, E, hγ⟩ :=
    Submission.Obl.hs304_first_cyclic_homology_comparison.exists_homology_generator
      d y eπ (fun m hm => hlow m y hm)
  obtain ⟨f, p, hp, hf⟩ :=
    Submission.Obl.hs304_first_cyclic_homology_comparison.exists_sphereMap_realizing
      (d + 2) (by omega) γ
  obtain ⟨z, hz⟩ := hγ f
    (Submission.Obl.hs304_first_cyclic_homology_comparison.sphereLoop (d + 2)) p hp hf
  let HZ := ((AlgebraicTopology.singularHomologyFunctor.{0, 0, 1}
    (ModuleCat.{0} ℤ) (d + 2)).obj (ModuleCat.of ℤ ℤ)).map (TopCat.ofHom f)
  have hi : Function.Bijective HZ.hom :=
    Submission.Obl.hs304_first_cyclic_homology_comparison.linearMap_bijective_of_generator
      (Submission.Seed.HSPort.hs_newman.sphereHomologyCoordinate (d + 1)) E HZ.hom z hz
  have ht : Function.Bijective (TensorProduct.map
      (LinearMap.id : ℚ →ₗ[ℤ] ℚ) HZ.hom) :=
    (TensorProduct.congr (LinearEquiv.refl ℤ ℚ) (LinearEquiv.ofBijective HZ.hom hi)).bijective
  have hq := (Submission.hs304_rational_homology_flat_comparison
    (Submission.Lib.HS304LocalInterfaces.Sphere (d + 2)) Y f (d + 2)).mp ht
  refine ⟨f, ?_⟩
  rw [CategoryTheory.ConcreteCategory.isIso_iff_bijective]
  exact hq
