import Mathlib
import ChallengeDeps
import Submission.Lib.HS304LocalInterfaces
import Submission.Obl.hs304_factorial_telescope_homology.TelescopeHomology
import Submission.Obl.hs304_factorial_rank_one_colimit
import Submission.Obl.hs304_rational_homology_flat_comparison
import Submission.Obl.hs304_sphere_telescope_lower_connectivity.TelescopeRetraction
import LeanPool.HopfProblem.HomologyTheory.SphereHomology3
set_option linter.unusedVariables false

/-!
# `Submission.hs304_factorial_telescope_homology`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.hs304_factorial_telescope_homology`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/hs304_factorial_telescope_homology/`
belong to this obligation.
-/

namespace Submission.Obl.hs304_factorial_telescope_homology

/-- A colimit of zero modules is zero, using just its universal property. -/
theorem subsingleton_of_colimit
    (M N : Type) [AddCommGroup M] [Module ℤ M] [Subsingleton M]
    [AddCommGroup N] [Module ℤ N]
    (a : ℕ → M →ₗ[ℤ] M) (j : ℕ → M →ₗ[ℤ] N)
    (h : ∀ (P : Type) [AddCommGroup P] [Module ℤ P] (g : ℕ → M →ₗ[ℤ] P),
      (∀ k : ℕ, (g (k + 1)).comp (a k) = g k) →
      ∃! L : N →ₗ[ℤ] P, ∀ k : ℕ, L.comp (j k) = g k) :
    Subsingleton N := by
  obtain ⟨L, hL, huniq⟩ := h N (fun _ => 0) (by intro k; simp)
  have hid : ∀ k : ℕ, (LinearMap.id : N →ₗ[ℤ] N).comp (j k) = 0 := by
    intro k
    ext x
    have hx : x = 0 := Subsingleton.elim _ _
    simp [hx]
  have hz : ∀ k : ℕ, (0 : N →ₗ[ℤ] N).comp (j k) = 0 := by
    intro k
    simp
  have heq : (LinearMap.id : N →ₗ[ℤ] N) = 0 :=
    (huniq LinearMap.id hid).trans (huniq 0 hz).symm
  refine ⟨fun x y => ?_⟩
  have hx : x = 0 := LinearMap.congr_fun heq x
  have hy : y = 0 := LinearMap.congr_fun heq y
  exact hx.trans hy.symm

end Submission.Obl.hs304_factorial_telescope_homology

theorem Submission.hs304_factorial_telescope_homology : ∀ (d : ℕ) (f : ℕ → C((Submission.Lib.HS304LocalInterfaces.Sphere (d + 2)), (Submission.Lib.HS304LocalInterfaces.Sphere (d + 2)))) (e : ((((AlgebraicTopology.singularHomologyFunctor.{0, 0, 1} (ModuleCat.{0} ℤ) (d + 2)).obj (ModuleCat.of ℤ ℤ)).obj (TopCat.of (Submission.Lib.HS304LocalInterfaces.Sphere (d + 2))))) ≃ₗ[ℤ] ℤ), (∀ (k : ℕ) (z : ((((AlgebraicTopology.singularHomologyFunctor.{0, 0, 1} (ModuleCat.{0} ℤ) (d + 2)).obj (ModuleCat.of ℤ ℤ)).obj (TopCat.of (Submission.Lib.HS304LocalInterfaces.Sphere (d + 2)))))), e ((((AlgebraicTopology.singularHomologyFunctor.{0, 0, 1} (ModuleCat.{0} ℤ) (d + 2)).obj (ModuleCat.of ℤ ℤ)).map (TopCat.ofHom (f k))) z) = ((k + 2 : ℕ) : ℤ) * e z) → Nonempty (((((AlgebraicTopology.singularHomologyFunctor.{0, 0, 1} (ModuleCat.{0} ℤ) (d + 2)).obj (ModuleCat.of ℤ ℤ)).obj (TopCat.of (Quot (fun p q : ℕ × (↥unitInterval × (Submission.Lib.HS304LocalInterfaces.Sphere (d + 2))) => ∃ (k : ℕ) (x : (Submission.Lib.HS304LocalInterfaces.Sphere (d + 2))), p = (k, 1, x) ∧ q = (k + 1, 0, f k x)))))) ≃ₗ[ℤ] ℚ) ∧ (∀ k : ℕ, 0 < k → k ≠ d + 2 → Subsingleton ((((AlgebraicTopology.singularHomologyFunctor.{0, 0, 1} (ModuleCat.{0} ℤ) k).obj (ModuleCat.of ℤ ℤ)).obj (TopCat.of (Quot (fun p q : ℕ × (↥unitInterval × (Submission.Lib.HS304LocalInterfaces.Sphere (d + 2))) => ∃ (k : ℕ) (x : (Submission.Lib.HS304LocalInterfaces.Sphere (d + 2))), p = (k, 1, x) ∧ q = (k + 1, 0, f k x))))))) ∧ ∃ i : C((Submission.Lib.HS304LocalInterfaces.Sphere (d + 2)), (Quot (fun p q : ℕ × (↥unitInterval × (Submission.Lib.HS304LocalInterfaces.Sphere (d + 2))) => ∃ (k : ℕ) (x : (Submission.Lib.HS304LocalInterfaces.Sphere (d + 2))), p = (k, 1, x) ∧ q = (k + 1, 0, f k x)))), (∀ x : (Submission.Lib.HS304LocalInterfaces.Sphere (d + 2)), i x = Quot.mk (fun p q : ℕ × (↥unitInterval × (Submission.Lib.HS304LocalInterfaces.Sphere (d + 2))) => ∃ (k : ℕ) (x : (Submission.Lib.HS304LocalInterfaces.Sphere (d + 2))), p = (k, 1, x) ∧ q = (k + 1, 0, f k x)) (0, 0, x)) ∧ ∀ k : ℕ, 0 < k → Function.Bijective (((AlgebraicTopology.singularHomologyFunctor.{0, 0, 1} (ModuleCat.{0} ℚ) k).obj (ModuleCat.of ℚ ℚ)).map (TopCat.ofHom i)) := by
  intro d f e hf
  let X := Submission.Lib.HS304LocalInterfaces.Sphere (d + 2)
  let : PathConnectedSpace X :=
    Submission.Obl.hs304_sphere_telescope_lower_connectivity.spherePathConnectedSpace
      (d + 2) (by omega)
  let T := Submission.Obl.hs304_sphere_telescope_lower_connectivity.Telescope f
  let i : ℕ → C(X, T) :=
    Submission.Obl.hs304_sphere_telescope_lower_connectivity.telescopeStageInclusion f
  have hi : ∀ (a : ℕ) (x : X), i a x = Quot.mk
      (fun p q : ℕ × (↥unitInterval × X) =>
        ∃ (k : ℕ) (x : X), p = (k, 1, x) ∧ q = (k + 1, 0, f k x))
      (a, 0, x) := fun _ _ => rfl
  have hc := Submission.Obl.hs304_factorial_telescope_homology.telescope_homology_cocone f i hi
  let H (Y : Type) [TopologicalSpace Y] (k : ℕ) :=
    (((AlgebraicTopology.singularHomologyFunctor.{0, 0, 1} (ModuleCat.{0} ℤ) k).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of Y))
  let a (k r : ℕ) : H X k →ₗ[ℤ] H X k :=
    ((((AlgebraicTopology.singularHomologyFunctor.{0, 0, 1} (ModuleCat.{0} ℤ) k).obj
      (ModuleCat.of ℤ ℤ)).map (TopCat.ofHom (f r)))).hom
  let j (k r : ℕ) : H X k →ₗ[ℤ] H T k :=
    ((((AlgebraicTopology.singularHomologyFunctor.{0, 0, 1} (ModuleCat.{0} ℤ) k).obj
      (ModuleCat.of ℤ ℤ)).map (TopCat.ofHom (i r)))).hom
  obtain ⟨htop, htopQ⟩ := Submission.hs304_factorial_rank_one_colimit
    (H X (d + 2)) (H T (d + 2)) (a (d + 2)) (j (d + 2))
    (hc (d + 2)).1 (hc (d + 2)).2 e hf
  have hsource : ∀ k : ℕ, 0 < k → k ≠ d + 2 → Subsingleton (H X k) := by
    intro k hk hkn
    exact Mathoverflow1973.SphereHomology.unitSphere_homology_subsingleton
      (d + 1) k (by omega) (by omega)
  have hzero : ∀ k : ℕ, 0 < k → k ≠ d + 2 → Subsingleton (H T k) := by
    intro k hk hkn
    let := hsource k hk hkn
    exact Submission.Obl.hs304_factorial_telescope_homology.subsingleton_of_colimit
      (H X k) (H T k) (a k) (j k) (hc k).2
  refine ⟨htop, hzero, i 0, hi 0, ?_⟩
  intro k hk
  apply (Submission.hs304_rational_homology_flat_comparison X T (i 0) k).mp
  by_cases hkn : k = d + 2
  · subst k
    exact htopQ
  · let := hsource k hk hkn
    let := hzero k hk hkn
    exact ⟨Function.injective_of_subsingleton _, Function.surjective_to_subsingleton _⟩
