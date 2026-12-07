-- Reuses the direct proof from this LOT tree, o186, session x0833,
-- branch x0833 at 2472c500ea975cb0266bc9337ad6bba51ccd2b4d.
-- Prepared by x1112 for an offer on the o186 ⇢ o218 line.
import Mathlib
import ChallengeDeps
import Submission.Lib.HS304SphereWittInputs
import Submission.Obl.hs304_compact_source_germ_calculus
import Submission.Obl.hs304_contractible_open_witt_surjectivity.FormLiftGeometry
set_option linter.unusedVariables false
set_option linter.style.haveILetI false

/-!
# `Submission.hs304_contractible_open_witt_surjectivity`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.hs304_contractible_open_witt_surjectivity`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/hs304_contractible_open_witt_surjectivity/`
belong to this obligation.
-/

open CategoryTheory CategoryTheory.Limits
open Submission.Lib.HS304SheafWitt
open Submission.Lib.HS304WittBridge.Witt.SharedBridge

theorem Submission.hs304_contractible_open_witt_surjectivity : ∀ (j : ℕ) (T : Submission.Lib.HS304SheafWitt.Geometry j), Submission.Lib.HS304SphereWittInputs.GermLocalization T → Subsingleton (Submission.Lib.HS304SphereWittInputs.testWittGroup T Submission.Lib.HS304SheafWitt.TestSpace.point) → ∀ (X U : Submission.Lib.HS304SheafWitt.TestSpace) (i : ContinuousMap U.top X.top), Topology.IsOpenEmbedding i → ∀ [hX : (Submission.Lib.HS304SheafWitt.testObjects X.top).IsTriangulated] (C : Type 1) [CategoryTheory.Category.{1} C] [CategoryTheory.Preadditive C] [CategoryTheory.HasShift C ℤ] [CategoryTheory.Limits.HasZeroObject C] [∀ n : ℤ, (CategoryTheory.shiftFunctor C n).Additive] [CategoryTheory.Pretriangulated C] [CategoryTheory.Limits.HasBinaryBiproducts C] (D : Submission.Lib.HS304SheafWitt.Duality C), D.IsExact → ∀ (F : Submission.Lib.HS304SheafWitt.ExactDualityFunctor (T.duality X) D), F.functor.IsLocalization (Submission.Lib.HS304SphereWittInputs.openSupport X U i).trW → ∀ q : Submission.Lib.HS304SheafWitt.WittGroup (T.duality X) →+ Submission.Lib.HS304SheafWitt.WittGroup D, (∀ A : (T.duality X).Form, q (Submission.Lib.HS304SheafWitt.wittClass _ A) = Submission.Lib.HS304SheafWitt.wittClass D (F.toDualityFunctor.mapForm A)) → Nonempty U.top → ContractibleSpace U.top → Function.Surjective q := by
  intro j T hgerm _hpoint X U i hi hX C _ _ _ _ _ _ _ D hD F hF q hq hnonempty hcontractible
  letI := hnonempty
  letI := hcontractible
  have hform : ∀ B : D.Form, ∃ x, q x = wittClass D B := by
    intro B
    obtain ⟨Q, ⟨f⟩⟩ :=
      Submission.Obl.hs304_contractible_open_witt_surjectivity.exists_form_lift_geometry
        j T hgerm X U i hi C D hD F hF B
    exact ⟨wittClass (T.duality X) Q, (hq Q).trans (shared_class_isometry D f).symm⟩
  intro y
  obtain ⟨z, rfl⟩ := QuotientAddGroup.mk'_surjective (wittRelations D) y
  induction z using FreeAbelianGroup.induction_on with
  | zero => exact ⟨0, by simp⟩
  | of B => exact hform B
  | neg z ih =>
      obtain ⟨x, hx⟩ := ih
      exact ⟨-x, by simpa only [map_neg] using congrArg Neg.neg hx⟩
  | add z w ihz ihw =>
      obtain ⟨x, hx⟩ := ihz
      obtain ⟨y, hy⟩ := ihw
      exact ⟨x + y, by simp only [map_add, hx, hy]⟩
