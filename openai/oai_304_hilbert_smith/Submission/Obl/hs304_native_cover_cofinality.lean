import Mathlib
import ChallengeDeps
import Submission.Lib.HS304SphereWittInputs
import Submission.Obl.hs304_native_cover_cofinality.NativeSphereCofinality
set_option autoImplicit false
set_option linter.unusedVariables false

/-!
# `Submission.hs304_native_cover_cofinality`

Native cutoffs give support factorization and generation for both sphere
categories. Mathlib's Verdier localization criterion supplies full faithfulness;
thick generation supplies actual retracts. The helper transports these results
to arbitrary localization models and the literal cohomology-stalk support
predicate of the frozen statement.

The owned helper closure and this final application were adapted by session
x1075 at aabff77 from same-tree o194/x0692/82d9ccc. Individual modules retain
their earlier source attributions. The explicit wrapper follows session
x1105 at 99ffb23 in this obligation.
-/

theorem Submission.hs304_native_cover_cofinality : ∀ (d : ℕ) (s : Bool), match (Submission.Lib.HS304SheafWitt.TestSpace.sphere d).top with | X => match (if s then Submission.Lib.HS304SphereWittInputs.semialgebraicObjects d else Submission.Lib.HS304SheafWitt.testObjects X) with | P => ∀ [_hP : CategoryTheory.ObjectProperty.IsTriangulated P], match CategoryTheory.ObjectProperty.FullSubcategory P with | C => match (fun (U : TopologicalSpace.Opens X) (A : C) => ∃ K : Set X, IsCompact K ∧ K ⊆ U ∧ ∀ x, x ∉ K → ∀ r : ℤ, CategoryTheory.Limits.IsZero (Submission.Lib.HS304SheafWitt.sheafStalk X (Submission.Lib.HS304SheafWitt.cohomologySheaf X A.obj r) x)) with | S => ∀ (U V : TopologicalSpace.Opens X), U ⊔ V = ⊤ → ∀ [_hV : CategoryTheory.ObjectProperty.IsTriangulated (S V)] (A B : Type 1) [CategoryTheory.Category.{1} A] [CategoryTheory.Category.{1} B] (L : CategoryTheory.Functor (CategoryTheory.ObjectProperty.FullSubcategory (S V)) A) (R : CategoryTheory.Functor C B) (F : CategoryTheory.Functor A B), L.IsLocalization (CategoryTheory.ObjectProperty.trW (CategoryTheory.ObjectProperty.inverseImage (S U) (CategoryTheory.ObjectProperty.ι (S V)))) → R.IsLocalization (CategoryTheory.ObjectProperty.trW (S U)) → Nonempty (CategoryTheory.Iso (L.comp F) ((CategoryTheory.ObjectProperty.ι (S V)).comp R)) → F.Full ∧ F.Faithful ∧ ∀ Y : B, ∃ X : A, Nonempty (CategoryTheory.Retract Y (F.obj X)) := by
  intro d s
  dsimp only
  intro hP U V hcover hV A B instA instB L R F hL hR he
  exact @Submission.Obl.hs304_native_cover_cofinality.native_sphere_cover_cofinal_cohom
    d s U V hcover A B instA instB L R hL hR F (Classical.choice he)
