import Mathlib
import ChallengeDeps
import Submission.Lib.HS304LocalInterfaces
import Submission.Obl.hs304_as_sphere_homology_detection.Assembly
import Submission.Obl.hs304_as_sphere_homology_detection.Rational
import Submission.Obl.hs304_as_sphere_homology_detection.Subdivision
set_option linter.unusedVariables false

/-!
# `Submission.hs304_as_sphere_homology_detection`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.hs304_as_sphere_homology_detection`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/hs304_as_sphere_homology_detection/`
belong to this obligation.
-/

theorem Submission.hs304_as_sphere_homology_detection : ∀ (d : ℕ), 1 ≤ d → ∃ (c : (Fin (d + 1) → Submission.Lib.HS304LocalInterfaces.Sphere d) → ℚ), (∀ x : (Submission.Lib.HS304LocalInterfaces.Sphere d), ∃ U : Set ((Submission.Lib.HS304LocalInterfaces.Sphere d)), IsOpen U ∧ x ∈ U ∧ ∀ v : Fin (d + 2) → (Submission.Lib.HS304LocalInterfaces.Sphere d), (∀ i, v i ∈ U) → (∑ i : Fin (d + 2), (-1 : ℚ) ^ i.val * c (v ∘ i.succAbove)) = 0) ∧ ∀ (N : ℕ) (K : Geometry.SimplicialComplex ℝ (Fin N → ℝ)), Set.Finite K.faces → ∀ (g : C(↥K.space, Submission.Lib.HS304LocalInterfaces.Sphere d)), (∃ u : (Fin d → (↥K.space)) → ℚ, (∀ x : (↥K.space), ∃ U : Set ((↥K.space)), IsOpen U ∧ x ∈ U ∧ ∀ v : Fin (d + 1) → (↥K.space), (∀ i, v i ∈ U) → (c (g ∘ v)) - (∑ i : Fin (d + 1), (-1 : ℚ) ^ i.val * u (v ∘ i.succAbove)) = 0)) → ((AlgebraicTopology.singularHomologyFunctor.{0, 0, 1} (ModuleCat.{0} ℚ) d).obj (ModuleCat.of ℚ ℚ)).map (TopCat.ofHom g) = 0 := by
  apply Submission.Obl.hs304_as_sphere_homology_detection.detection_of_chain_principles
  · intro X Y _ _ d g h
    exact Submission.Obl.hs304_as_sphere_homology_detection.rational_map_eq_zero g d h
  · intro X _ U hU hxU d z hz
    exact Submission.Obl.hs304_as_sphere_homology_detection.exists_small_homologous
      U hU hxU d z hz
