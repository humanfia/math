import Mathlib
import ChallengeDeps
import Submission.Lib.HS304LocalInterfaces
import Submission.Obl.hs304_first_cyclic_homology_comparison
import Submission.Obl.hs304_odd_em_rational_homology_concentration
import Submission.Obl.hs304_odd_em_rational_homology_comparison.HomologyZero
import Submission.Obl.hs304_odd_em_rational_homology_comparison.RationalHomology
import Submission.Obl.hs304_sphere_telescope_lower_connectivity.Connectivity
set_option linter.unusedVariables false

open scoped Submission.Obl.hs304_sphere_telescope_lower_connectivity

/-!
# `Submission.hs304_odd_em_rational_homology_comparison`

The children supply a comparison in the sphere dimension and rational
homology vanishing in the other positive degrees. Naturality of the
degree-zero augmentation and the pinned sphere calculation complete the
comparison in every degree.
-/

theorem Submission.hs304_odd_em_rational_homology_comparison : ∀ (j : ℕ) (Y : TopCat.{0}), SimplyConnectedSpace Y → (∀ y : Y, Nonempty (HomotopyGroup.Pi (2 * j + 3) Y y ≃* Multiplicative ℤ)) → (∀ (m : ℕ) (y : Y), m + 2 ≠ 2 * j + 3 → Subsingleton (HomotopyGroup.Pi (m + 2) Y y)) → ∃ f : ContinuousMap (Submission.Lib.HS304LocalInterfaces.Sphere (2 * j + 3)) Y, ∀ q : ℕ, CategoryTheory.IsIso (((AlgebraicTopology.singularHomologyFunctor.{0, 0, 1} (ModuleCat.{0} ℚ) q).obj (ModuleCat.of ℚ ℚ)).map (TopCat.ofHom f)) := by
  intro j Y hY hcyclic hother
  have : SimplyConnectedSpace Y := hY
  have hlow : ∀ (m : ℕ) (y : Y), m + 2 < (2 * j + 1) + 2 →
      Subsingleton (HomotopyGroup.Pi (m + 2) Y y) := by
    intro m y hm
    exact hother m y (by omega)
  obtain ⟨f, hf⟩ := Submission.hs304_first_cyclic_homology_comparison
    (2 * j + 1) Y hY (by simpa only [Nat.add_assoc] using hcyclic) hlow
  refine ⟨f, fun q => ?_⟩
  by_cases hq0 : q = 0
  · subst q
    exact Submission.Obl.hs304_odd_em_rational_homology_comparison.singularHomology_zero_map_isIso
      (TopCat.ofHom f) (ModuleCat.of ℚ ℚ)
  by_cases hqn : q = 2 * j + 3
  · subst q
    exact hf
  have := ModuleCat.subsingleton_of_isZero
    (Submission.Obl.hs304_odd_em_rational_homology_comparison.rationalSphereHomology_isZero
      (2 * j + 2) q hq0 hqn)
  have := Submission.hs304_odd_em_rational_homology_concentration
    j Y hY hcyclic hother q hq0 hqn
  apply (CategoryTheory.ConcreteCategory.isIso_iff_bijective _).mpr
  exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun b => ⟨0, Subsingleton.elim _ _⟩⟩
