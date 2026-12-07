import Mathlib
import ChallengeDeps
import Submission.Obl.hs304_odd_em_integral_doldkan_homology_model.FinalComparison
import Submission.Obl.hs304_odd_em_integral_doldkan_homology_model.OddComparison
set_option linter.unusedVariables false

/-!
# `Submission.hs304_odd_em_integral_doldkan_homology_model`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.hs304_odd_em_integral_doldkan_homology_model`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/hs304_odd_em_integral_doldkan_homology_model/`
belong to this obligation.
-/

theorem Submission.hs304_odd_em_integral_doldkan_homology_model : ∀ (j : ℕ) (Y : TopCat.{0}), SimplyConnectedSpace Y → (∀ y : Y, Nonempty (HomotopyGroup.Pi (2 * j + 3) Y y ≃* Multiplicative ℤ)) → (∀ (m : ℕ) (y : Y), m + 2 ≠ 2 * j + 3 → Subsingleton (HomotopyGroup.Pi (m + 2) Y y)) → ∀ q : ℕ, Nonempty (((((AlgebraicTopology.singularHomologyFunctor.{0, 0, 1} (ModuleCat.{0} ℚ) q).obj (ModuleCat.of ℚ ℚ)).obj Y)) ≃ₗ[ℚ] ((((SSet.chainComplexFunctor (ModuleCat.{0} ℚ)).obj (ModuleCat.of ℚ ℚ)).obj (CategoryTheory.Functor.comp (CategoryTheory.Abelian.DoldKan.Γ.obj ((HomologicalComplex.single AddCommGrpCat.{0} (ComplexShape.down ℕ) (2 * j + 3)).obj (AddCommGrpCat.of ℤ))) (CategoryTheory.forget AddCommGrpCat.{0}))).homology q)) := by
  intro j Y hY hπ hvan q
  letI := hY
  let y : Y := Classical.choice (inferInstance : Nonempty Y)
  exact Submission.Obl.hs304_odd_em_integral_doldkan_homology_model.integral_model_homology_comparison
    (2 * j + 1) Y y (Classical.choice (hπ y)) (by exact ⟨j + 1, by omega⟩)
    (Submission.Obl.hs304_odd_em_integral_doldkan_homology_model.odd_positive_homotopy_subsingleton
      j Y hY hvan) q
