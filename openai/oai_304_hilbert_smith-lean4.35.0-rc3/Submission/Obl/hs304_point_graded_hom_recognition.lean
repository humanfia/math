import Mathlib
import ChallengeDeps
import Submission.Lib.HS304SheafWitt
import Submission.Obl.hs304_point_graded_hom_recognition.Recognition
set_option linter.unusedVariables false

/-!
# `Submission.hs304_point_graded_hom_recognition`

On a singleton space, the constant real sheaf is a projective generator.
Vanishing of the graded Hom groups outside degree `d` therefore concentrates
the cohomology in that degree. The canonical t-structure identifies the object
with a single sheaf, and the real-linear Hom calculation identifies that sheaf
with the constant real line. The helper `point_graded_recognition` carries out
this argument for any inhabited singleton space; the theorem below specializes
it to the specified test point.
-/

theorem Submission.hs304_point_graded_hom_recognition : ∀ (B : Submission.Lib.HS304SheafWitt.Ambient Submission.Lib.HS304SheafWitt.TestSpace.point.top) (d : ℤ), (@id (_ → Prop) (fun [_L : ∀ X : TopCat.{0}, CategoryTheory.Linear ℝ (Submission.Lib.HS304SheafWitt.Ambient X)] => (∀ r : ℤ, r ≠ d → Subsingleton ((Submission.Lib.HS304SheafWitt.realConstantComplex Submission.Lib.HS304SheafWitt.TestSpace.point.top) ⟶ B⟦r⟧)) → Nonempty (((Submission.Lib.HS304SheafWitt.realConstantComplex Submission.Lib.HS304SheafWitt.TestSpace.point.top) ⟶ B⟦d⟧) ≃ₗ[ℝ] ℝ) → Nonempty (B ≅ (Submission.Lib.HS304SheafWitt.realConstantComplex Submission.Lib.HS304SheafWitt.TestSpace.point.top)⟦-d⟧)) Submission.Lib.HS304SheafWitt.ambientLinear) := by
  intro B d
  exact @Submission.Obl.hs304_point_graded_hom_recognition.point_graded_recognition
    Submission.Lib.HS304SheafWitt.TestSpace.point.top
    (by
      change Subsingleton ↥({0} : Set (EuclideanSpace ℝ (Fin 1)))
      infer_instance)
    ⟨0, rfl⟩ B d
