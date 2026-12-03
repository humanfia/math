import Mathlib
import ChallengeDeps
import Submission.Lib.HS304DerivedSheaves
import Submission.Lib.HS304SheafWitt
import Submission.Obl.hs304_closed_point_costalk_localization.Restriction
set_option linter.unusedVariables false

open CategoryTheory

/-!
# `Submission.hs304_closed_point_costalk_localization`

The kernel of the germ map from the constant sheaf to the point skyscraper
supplies a short exact sequence. Its derived triangle, together with
restriction on maps out of the kernel, gives the costalk vanishing.
The helpers retain the canonical derived pullback used in the hypothesis.
-/

theorem Submission.hs304_closed_point_costalk_localization : ∀ (X : TopCat.{0}) [T2Space X] (z : X) (t : ℤ), Subsingleton ((Submission.Lib.HS304SheafWitt.realConstantComplex X) ⟶ (Submission.Lib.HS304SheafWitt.realConstantComplex X)⟦t⟧) → Function.Surjective (fun (f : (Submission.Lib.HS304SheafWitt.realConstantComplex X) ⟶ (Submission.Lib.HS304SheafWitt.realConstantComplex X)⟦t - 1⟧) => (@Submission.Lib.HS304DerivedSheaves.derivedPullback ℝ _ (TopCat.of {x : X // x ≠ z}) X (Submission.Lib.HS304SheafWitt.derivedChoice (TopCat.of {x : X // x ≠ z})) (Submission.Lib.HS304SheafWitt.derivedChoice X) (TopCat.ofHom (⟨Subtype.val, continuous_subtype_val⟩ : ContinuousMap {x : X // x ≠ z} X))).map f) → Subsingleton ((Submission.Lib.HS304SheafWitt.derivedPush (TopCat.ofHom (ContinuousMap.const Submission.Lib.HS304SheafWitt.TestSpace.point.top z))).obj (Submission.Lib.HS304SheafWitt.realConstantComplex Submission.Lib.HS304SheafWitt.TestSpace.point.top) ⟶ (Submission.Lib.HS304SheafWitt.realConstantComplex X)⟦t⟧) := by
  intro X _ z t hzero hsurj
  have h := Submission.Obl.hs304_closed_point_costalk_localization.pointTriangle_hom_subsingleton
    X z t hzero hsurj
  let e := Submission.Obl.hs304_closed_point_costalk_localization.pointImageIso X z
  refine ⟨fun f g => ?_⟩
  have hfg : e.inv ≫ f = e.inv ≫ g := h.elim _ _
  have heq := congrArg (fun k => e.hom ≫ k) hfg
  simpa only [← Category.assoc, e.hom_inv_id, Category.id_comp] using heq
