import Mathlib
import ChallengeDeps
import Submission.Lib.HS304LocalInterfaces
import Submission.Seed.HSPort.hs_newman.Degree
import Submission.Obl.hs304_finite_odd_sphere_killing.FiniteStage
import Submission.Obl.hs304_finite_odd_sphere_killing.DegreeRealization
import Submission.Obl.hs304_finite_odd_sphere_killing.SeedHomology
import Submission.Obl.hs304_odd_sphere_serre_finiteness
import Submission.Obl.hs304_odd_sphere_telescope_groups
import Submission.Obl.hs304_rational_em_homology_detection
set_option linter.unusedVariables false

/-!
# `Submission.hs304_finite_odd_sphere_killing`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.hs304_finite_odd_sphere_killing`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/hs304_finite_odd_sphere_killing/`
belong to this obligation.
-/

open CategoryTheory CategoryTheory.Limits
open Submission.Lib.HS304LocalInterfaces
open Submission.Seed.HSPort.hs_newman
open Submission.Obl.hs304_finite_odd_sphere_killing

theorem Submission.hs304_finite_odd_sphere_killing : ∀ (j N : ℕ) (K : Geometry.SimplicialComplex ℝ (Fin N → ℝ)), Set.Finite K.faces → ∀ (g : C(↥K.space, Submission.Lib.HS304LocalInterfaces.Sphere (2 * j + 3))), ((AlgebraicTopology.singularHomologyFunctor.{0, 0, 1} (ModuleCat.{0} ℚ) (2 * j + 3)).obj (ModuleCat.of ℚ ℚ)).map (TopCat.ofHom g) = 0 → ∃ D : C(Submission.Lib.HS304LocalInterfaces.Sphere (2 * j + 3), Submission.Lib.HS304LocalInterfaces.Sphere (2 * j + 3)), Submission.Seed.HSPort.hs_newman.sphereDegree (2 * j + 2) D ≠ 0 ∧ (D.comp g).Nullhomotopic := by
  classical
  intro j N K hK g hg
  choose f hf using fun k : ℕ =>
    exists_sphere_degree_nat (2 * j + 1) (k + 2)
  obtain ⟨hpath, hother, hmain⟩ :=
    Submission.hs304_odd_sphere_telescope_groups j
      (fun m hm => Submission.hs304_odd_sphere_serre_finiteness j m hm)
      f (sphereIntegralHomologyCoordinate (2 * j + 2)) (by
        intro k z
        rw [sphereIntegralHomologyCoordinate_map, hf k])
  have hzero :
      ((AlgebraicTopology.singularHomologyFunctor.{0, 0, 1}
        (ModuleCat.{0} ℚ) (2 * j + 3)).obj (ModuleCat.of ℚ ℚ)).map
        (TopCat.ofHom ((telescopeInclusion f 0).comp g)) = 0 := by
    have heq : TopCat.ofHom ((telescopeInclusion f 0).comp g) =
        TopCat.ofHom g ≫ TopCat.ofHom (telescopeInclusion f 0) := rfl
    rw [heq, Functor.map_comp, hg, zero_comp]
  have hnull : ((telescopeInclusion f 0).comp g).Nullhomotopic :=
    Submission.hs304_rational_em_homology_detection (2 * j + 1) (Telescope f)
      hpath hother hmain N K hK _ hzero
  have hdegree (k : ℕ) : sphereDegree (2 * j + 2) (f k) ≠ 0 := by
    rw [hf k]
    have hpos : (0 : ℤ) < ((k + 2 : ℕ) : ℤ) := by positivity
    exact ne_of_gt hpos
  let : CompactSpace K.space := compactSpace_space K hK
  exact killing_of_telescope (sphereHomologyCoordinate (2 * j + 2)) f hdegree g hnull
