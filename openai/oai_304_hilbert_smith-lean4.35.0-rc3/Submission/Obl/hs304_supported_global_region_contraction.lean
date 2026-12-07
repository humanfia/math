import Mathlib
import ChallengeDeps
import Submission.Lib.HS304DerivedSheaves
import Submission.Lib.HS304PoleRowInputs
import Submission.Obl.hs304_supported_global_region_contraction.EndpointPreservation
import Submission.Obl.hs304_supported_global_region_contraction.GlobalHomotopy
set_option linter.unusedVariables false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

open CategoryTheory
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304PoleRowInputs
open Submission.Obl.hs304_supported_global_region_contraction

/-!
# `Submission.hs304_supported_global_region_contraction`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.hs304_supported_global_region_contraction`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/hs304_supported_global_region_contraction/`
belong to this obligation.
-/

theorem Submission.hs304_supported_global_region_contraction : ∀ (s : Bool) (n k : ℕ) (l : Fin k → EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ) (F : Finset (Finset (Fin k))) (c p : (Submission.Lib.HS304SheafWitt.TestSpace.sphere n).top), (∀ t ∈ F, t.Nonempty) → (∀ t ∈ F, ∀ i ∈ t, 0 < l i c.val) → p ∈ Submission.Lib.HS304PoleRowInputs.positiveRegion n l F → (@id (_ → Prop) (fun [_T : ∀ X : TopCat.{0}, (Submission.Lib.HS304SheafWitt.testObjects X).IsTriangulated] => match Submission.Lib.HS304PoleRowInputs.positiveRegion n l F with | Y => match (fun A : Submission.Lib.HS304SheafWitt.Ambient (Submission.Lib.HS304SheafWitt.TestSpace.sphere n).top => Submission.Lib.HS304PoleRowInputs.sphereObjects n s A ∧ Submission.Lib.HS304PoleRowInputs.CompactSupportIn Y A) with | N => ∃ H : ContinuousMap (unitInterval × (Submission.Lib.HS304SheafWitt.TestSpace.sphere n).top) (Submission.Lib.HS304SheafWitt.TestSpace.sphere n).top, match (⟨fun x => H (0, x), H.continuous.comp (continuous_const.prodMk continuous_id)⟩ : ContinuousMap (Submission.Lib.HS304SheafWitt.TestSpace.sphere n).top (Submission.Lib.HS304SheafWitt.TestSpace.sphere n).top) with | e0 => match (⟨fun x => H (1, x), H.continuous.comp (continuous_const.prodMk continuous_id)⟩ : ContinuousMap (Submission.Lib.HS304SheafWitt.TestSpace.sphere n).top (Submission.Lib.HS304SheafWitt.TestSpace.sphere n).top) with | e1 => match (CategoryTheory.Functor.comp (@Submission.Lib.HS304DerivedSheaves.derivedPullback ℝ _ _ _ (Submission.Lib.HS304SheafWitt.derivedChoice _) (Submission.Lib.HS304SheafWitt.derivedChoice _) (TopCat.ofHom (⟨Prod.snd, continuous_snd⟩ : ContinuousMap (unitInterval × (Submission.Lib.HS304SheafWitt.TestSpace.sphere n).top) (Submission.Lib.HS304SheafWitt.TestSpace.sphere n).top))) (Submission.Lib.HS304SheafWitt.derivedPush (TopCat.ofHom H))) with | cyc => match Submission.Lib.HS304SheafWitt.derivedPush (TopCat.ofHom e1) with | last => IsOpen Y ∧ e0 = ContinuousMap.id _ ∧ (∀ x ∈ Y, e1 x = p) ∧ (∀ (t : unitInterval) (x : (Submission.Lib.HS304SheafWitt.TestSpace.sphere n).top), x ∈ Y → H (t, x) ∈ Y) ∧ (∀ A : Submission.Lib.HS304SheafWitt.Ambient (Submission.Lib.HS304SheafWitt.TestSpace.sphere n).top, N A → N (cyc.obj A)) ∧ (∀ A : Submission.Lib.HS304SheafWitt.Ambient (Submission.Lib.HS304SheafWitt.TestSpace.sphere n).top, N A → N (last.obj A)) ∧ (∀ A : Submission.Lib.HS304SheafWitt.Ambient (Submission.Lib.HS304SheafWitt.TestSpace.sphere n).top, N A → (CategoryTheory.Functor.comp (Submission.Lib.HS304SheafWitt.testInclusion Submission.Lib.HS304SheafWitt.TestSpace.point.top) (Submission.Lib.HS304SheafWitt.derivedPush (TopCat.ofHom (ContinuousMap.const Submission.Lib.HS304SheafWitt.TestSpace.point.top p)))).essImage ((Submission.Lib.HS304SheafWitt.derivedPush (TopCat.ofHom e1)).obj A)) )) (fun X => Submission.Lib.HS304SheafWitt.testObjects_triangulated X) := by
  intro s n k l F c p hne hpos hp
  have hOpen := positiveRegion_isOpen l F
  have hChart := positiveRegion_subset_centerChart l F c hne hpos
  let H := globalHomotopy l F c p hpos (hChart hp)
  have h0 : ∀ x, H (0, x) = x := globalHomotopy_zero l F c p hpos (hChart hp)
  have h1 : ∀ x ∈ positiveRegion n l F, H (1, x) = p :=
    globalHomotopy_one l F c p hne hpos hp
  have hStays := globalHomotopy_stays l F c p hne hpos hp
  have hTwo : TwoStageOn (positiveRegion n l F) c p H :=
    globalHomotopy_twoStage l F c p hne hpos (hChart hp)
  refine ⟨H, hOpen, ?_, h1, hStays, ?_, ?_, ?_⟩
  · ext x
    exact h0 x
  · intro A hA
    exact native_globalCylinder_preserves s ⟨positiveRegion n l F, hOpen⟩ c p
      hChart (hChart hp) H hTwo hStays A hA.1 hA.2
  · intro A hA
    exact native_endpoint_preserves s
      ⟨fun x => H (1, x), H.continuous.comp (continuous_const.prodMk continuous_id)⟩
      (positiveRegion n l F) p hp h1 A hA.1 hA.2
  · intro A hA
    obtain ⟨V, ⟨e⟩⟩ := native_endpoint_point_image s
      ⟨fun x => H (1, x), H.continuous.comp (continuous_const.prodMk continuous_id)⟩
      (positiveRegion n l F) p h1 A hA.1 hA.2
    exact ⟨V, ⟨e.symm⟩⟩
