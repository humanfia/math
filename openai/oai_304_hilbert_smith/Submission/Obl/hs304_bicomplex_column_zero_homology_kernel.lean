import Mathlib
import ChallengeDeps
import Submission.Obl.hs304_bicomplex_column_zero_homology_kernel.Kernel
set_option linter.unusedVariables false

/-!
The column-one component of a total bounding chain admits a staircase correction
to a vertical cycle. Its horizontal image represents the original column-zero
class. Conversely, every such horizontal image is a total boundary.
-/

open Submission.Obl.hs304_bicomplex_column_one_obstruction in
open Submission.Obl.hs304_bicomplex_column_zero_homology_kernel in
theorem Submission.hs304_bicomplex_column_zero_homology_kernel : ∀ D : HomologicalComplex₂ (ModuleCat.{0} ℤ) (ComplexShape.down ℕ) (ComplexShape.down ℕ), (∀ p q : ℕ, 0 < p → Subsingleton ((((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ) (ComplexShape.down ℕ) q).mapHomologicalComplex (ComplexShape.down ℕ)).obj D).homology p)) → ∀ j : (D.X 0) ⟶ (HomologicalComplex₂.total D (ComplexShape.down ℕ)), (∀ q : ℕ, j.f q = D.ιTotal (ComplexShape.down ℕ) 0 q q (Nat.zero_add q)) → ∀ n : ℕ, LinearMap.ker (HomologicalComplex.homologyMap j n).hom = LinearMap.range (HomologicalComplex.homologyMap (D.d 1 0) n).hom := by
  intro D hE j hj n
  apply le_antisymm
  · intro z hz
    obtain ⟨x, rfl⟩ := Cycles.toHomology_surjective (D.X 0) n z
    have hzero : Cycles.toHomology (D.total (ComplexShape.down ℕ)) n
        (Cycles.map j n x) = 0 := by
      rw [← Cycles.naturality]
      exact hz
    obtain ⟨w, hw⟩ := (Cycles.toHomology_eq_zero_iff _ _ _).mp hzero
    rw [Cycles.map_val] at hw
    obtain ⟨a, ha⟩ := column_zero_boundary_lift D hE j hj n x w hw
    exact ⟨Cycles.toHomology (D.X 1) n a, ha⟩
  · rintro z ⟨a, rfl⟩
    obtain ⟨x, rfl⟩ := Cycles.toHomology_surjective (D.X 1) n a
    exact column_one_image_zero D j hj n x
