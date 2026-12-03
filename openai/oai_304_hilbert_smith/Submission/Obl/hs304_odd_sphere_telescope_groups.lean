import Mathlib
import ChallengeDeps
import Submission.Lib.HS304LocalInterfaces
import Submission.Obl.hs304_odd_sphere_telescope_groups.TelescopeTopGroup
import Submission.Obl.hs304_odd_sphere_telescope_groups.TelescopeHigherGroups
set_option linter.unusedVariables false

/-!
# `Submission.hs304_odd_sphere_telescope_groups`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.hs304_odd_sphere_telescope_groups`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/hs304_odd_sphere_telescope_groups/`
belong to this obligation.
-/

theorem Submission.hs304_odd_sphere_telescope_groups : ∀ j : ℕ, (∀ m : ℕ, 2 * j + 3 < m → ∀ x : Submission.Lib.HS304LocalInterfaces.Sphere (2 * j + 3), Finite (HomotopyGroup.Pi m (Submission.Lib.HS304LocalInterfaces.Sphere (2 * j + 3)) x)) → ∀ (f : ℕ → C(Submission.Lib.HS304LocalInterfaces.Sphere (2 * j + 3), Submission.Lib.HS304LocalInterfaces.Sphere (2 * j + 3))) (e : (((AlgebraicTopology.singularHomologyFunctor.{0, 0, 1} (ModuleCat.{0} ℤ) (2 * j + 3)).obj (ModuleCat.of ℤ ℤ)).obj (TopCat.of (Submission.Lib.HS304LocalInterfaces.Sphere (2 * j + 3)))) ≃ₗ[ℤ] ℤ), (∀ (k : ℕ) (z : (((AlgebraicTopology.singularHomologyFunctor.{0, 0, 1} (ModuleCat.{0} ℤ) (2 * j + 3)).obj (ModuleCat.of ℤ ℤ)).obj (TopCat.of (Submission.Lib.HS304LocalInterfaces.Sphere (2 * j + 3))))), e ((((AlgebraicTopology.singularHomologyFunctor.{0, 0, 1} (ModuleCat.{0} ℤ) (2 * j + 3)).obj (ModuleCat.of ℤ ℤ)).map (TopCat.ofHom (f k))) z) = ((k + 2 : ℕ) : ℤ) * e z) → PathConnectedSpace (Quot (fun p q : ℕ × (↥unitInterval × Submission.Lib.HS304LocalInterfaces.Sphere (2 * j + 3)) => ∃ (k : ℕ) (x : Submission.Lib.HS304LocalInterfaces.Sphere (2 * j + 3)), p = (k, 1, x) ∧ q = (k + 1, 0, f k x))) ∧ (∀ (t : (Quot (fun p q : ℕ × (↥unitInterval × Submission.Lib.HS304LocalInterfaces.Sphere (2 * j + 3)) => ∃ (k : ℕ) (x : Submission.Lib.HS304LocalInterfaces.Sphere (2 * j + 3)), p = (k, 1, x) ∧ q = (k + 1, 0, f k x)))) (m : ℕ), m ≠ 2 * j + 3 → Subsingleton (HomotopyGroup.Pi m (Quot (fun p q : ℕ × (↥unitInterval × Submission.Lib.HS304LocalInterfaces.Sphere (2 * j + 3)) => ∃ (k : ℕ) (x : Submission.Lib.HS304LocalInterfaces.Sphere (2 * j + 3)), p = (k, 1, x) ∧ q = (k + 1, 0, f k x))) t)) ∧ (∀ t : (Quot (fun p q : ℕ × (↥unitInterval × Submission.Lib.HS304LocalInterfaces.Sphere (2 * j + 3)) => ∃ (k : ℕ) (x : Submission.Lib.HS304LocalInterfaces.Sphere (2 * j + 3)), p = (k, 1, x) ∧ q = (k + 1, 0, f k x))), Nonempty (HomotopyGroup.Pi (2 * j + 3) (Quot (fun p q : ℕ × (↥unitInterval × Submission.Lib.HS304LocalInterfaces.Sphere (2 * j + 3)) => ∃ (k : ℕ) (x : Submission.Lib.HS304LocalInterfaces.Sphere (2 * j + 3)), p = (k, 1, x) ∧ q = (k + 1, 0, f k x))) t ≃* Multiplicative ℚ)) := by
  intro j hfin f e hf
  let : PathConnectedSpace (Submission.Lib.HS304LocalInterfaces.Sphere (2 * j + 3)) :=
    Submission.Obl.hs304_sphere_telescope_lower_connectivity.oddSpherePathConnectedSpace j
  refine ⟨Submission.Obl.hs304_sphere_telescope_lower_connectivity.telescopePathConnectedSpace f,
    ?_, ?_⟩
  · intro t m hmn
    rcases lt_or_gt_of_ne hmn with hlt | hgt
    · exact Submission.Obl.hs304_sphere_telescope_lower_connectivity.telescope_lower_pi_subsingleton
        f hlt t
    · exact Submission.Obl.hs304_odd_sphere_telescope_groups.telescope_higher_pi_subsingleton
        j hfin f e hf t m hgt
  · exact Submission.Obl.hs304_odd_sphere_telescope_groups.telescope_top_pi_equiv_rat
      (2 * j + 1) f e hf
