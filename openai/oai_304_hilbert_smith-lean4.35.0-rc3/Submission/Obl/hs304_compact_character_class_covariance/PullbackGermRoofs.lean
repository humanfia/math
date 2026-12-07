import Submission.Obl.hs304_compact_character_class_covariance.FunctorRoofs
import Submission.Lib.HS304TestTopology.OpenSquareBaseChange
import Submission.Lib.HS304DerivedSheaves.DerivedPullback

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false
set_option maxHeartbeats 1000000

namespace Submission.Obl.hs304_compact_character_class_covariance

open CategoryTheory Topology
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304TestTopology
open Submission.Lib.HS304DerivedSheaves
open Submission.Lib.HS304SphereWittInputs
open Submission.Obl.hs304_compact_source_germ_calculus
open scoped Submission.Lib.HS304DerivedSheaves

noncomputable section

local instance pullbackRoofChoice (X : TopCat.{0}) :
    HasDerivedCategory.{1} (RealSheaf X) := derivedChoice X
local instance pullbackRoofTriangulated (X : TopCat.{0}) :
    (testObjects X).IsTriangulated := testObjects_triangulated X

/-- Actual inverse-image morphisms have the same native compact-source
roofs, with the exact open-support denominator unchanged. -/
theorem pullback_germ_roof {j : ℕ} (T : Geometry j) (hT : GermLocalization T)
    (X U : TestSpace) (i : C(U.top, X.top)) (hi : IsOpenEmbedding i)
    (N : TestSpace) (k : C(N.top, X.top)) (hk : IsOpenEmbedding k)
    (hZ : (Set.range i)ᶜ ⊆ Set.range k) (A B : TestCategory X.top)
    (a : (derivedPullback (R := ℝ) (TopCat.ofHom k)).obj A.obj ⟶
      (derivedPullback (R := ℝ) (TopCat.ofHom k)).obj B.obj) :
    ∃ (V : TestSpace) (l : C(V.top, N.top)) (hl : IsOpenEmbedding l),
      (Set.range i)ᶜ ⊆ Set.range (k.comp l) ∧
      ∃ (M : TestCategory X.top) (s : M ⟶ A) (t : M ⟶ B),
        (openSupport X U i).trW s ∧
        IsIso ((derivedPullback (R := ℝ) (TopCat.ofHom l)).map
          ((derivedPullback (R := ℝ) (TopCat.ofHom k)).map s.hom)) ∧
        (derivedPullback (R := ℝ) (TopCat.ofHom l)).map
            ((derivedPullback (R := ℝ) (TopCat.ofHom k)).map t.hom) =
          (derivedPullback (R := ℝ) (TopCat.ofHom l)).map
              ((derivedPullback (R := ℝ) (TopCat.ofHom k)).map s.hom) ≫
            (derivedPullback (R := ℝ) (TopCat.ofHom l)).map a := by
  let e := derivedOpenRestrictionPullbackIso ℝ (TopCat.ofHom k) hk
  let a₀ := e.hom.app A.obj ≫ a ≫ e.inv.app B.obj
  obtain ⟨V, l, hl, hV, M, s, t, hs, hiso, ht⟩ :=
    ambient_germ_roof T hT X U i hi N k hk hZ A B a₀
  let d := derivedOpenRestrictionPullbackIso ℝ (TopCat.ofHom l) hl
  let e₂ := doubleFunctorComparison e d
  let ec := Functor.isoWhiskerLeft (testInclusion X.top) e₂
  have hc : e₂.inv.app A.obj ≫
      (derivedRestriction (TopCat.ofHom l) hl).map a₀ ≫ e₂.hom.app B.obj =
        (derivedPullback (R := ℝ) (TopCat.ofHom l)).map a := by
    rw [doubleFunctorComparison_conjugate]
    congr 1
    dsimp only [a₀]
    simp only [Category.assoc, Iso.inv_hom_id_app_assoc, Iso.inv_hom_id_app]
    exact Category.comp_id a
  refine ⟨V, l, hl, hV, M, s, t, hs, ?_, ?_⟩
  · exact (NatIso.isIso_map_iff ec s).mp hiso
  · have ht' := natIso_transport_roof ec s t
      ((derivedRestriction (TopCat.ofHom l) hl).map a₀) ht
    change (derivedPullback (R := ℝ) (TopCat.ofHom l)).map
        ((derivedPullback (R := ℝ) (TopCat.ofHom k)).map t.hom) =
      (derivedPullback (R := ℝ) (TopCat.ofHom l)).map
          ((derivedPullback (R := ℝ) (TopCat.ofHom k)).map s.hom) ≫
        (e₂.inv.app A.obj ≫ (derivedRestriction (TopCat.ofHom l) hl).map a₀ ≫
          e₂.hom.app B.obj) at ht'
    rw [hc] at ht'
    exact ht'

end
end Submission.Obl.hs304_compact_character_class_covariance
