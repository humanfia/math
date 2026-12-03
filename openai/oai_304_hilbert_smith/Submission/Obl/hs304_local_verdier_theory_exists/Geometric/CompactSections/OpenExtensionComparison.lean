-- Adapted from this LOT tree, o164, session x0609, commit
-- 69b94def4bc4841bd0b7bc76e344a2890dfa93c6,
-- Submission/Obl/hs304_compact_source_duality/CompactSections/OpenExtensionComparison.lean.
-- Original source attributions are retained below.
import Submission.Obl.hs304_local_verdier_theory_exists.Geometric.CompactSections.OpenSupportDiagram
import Submission.Lib.HS304TestTopology.OpenExtension
import Submission.Obl.hs304_compact_source_germ_calculus.Extension

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_local_verdier_theory_exists.Geometric

open CategoryTheory CategoryTheory.Limits TopologicalSpace Topology Opposite
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304TestTopology

noncomputable section

variable {X Y : TopCat.{0}} [T2Space X] [T2Space Y]

/-- A sheaf isomorphism induces its actual compact-section diagram isomorphism. -/
def compactSectionDiagramIsoOfIso {F G : RealSheaf X} (a : F ≅ G) :
    compactSectionDiagram F ≅ compactSectionDiagram G :=
  NatIso.ofComponents (fun U => (compactSectionsFunctor U).mapIso a) (by
    intro U V h
    apply ModuleCat.hom_ext
    exact compactCorestrict_naturality a.hom h.le)

/-- Compact sections of the actual extension by zero are exactly compact
sections on the preimage opens, with their actual extension maps. -/
def openExtensionCompactSectionDiagramIso
    (i : X ⟶ Y) (hi : IsOpenEmbedding i) (F : RealSheaf X) :
    (Opens.map i) ⋙ compactSectionDiagram F ≅
      compactSectionDiagram ((openExtensionByZero ℝ i hi).obj F) := by
  letI := Submission.Obl.hs304_compact_source_germ_calculus.extensionSh_unit_isIso i hi
  exact Functor.isoWhiskerLeft (Opens.map i)
      (compactSectionDiagramIsoOfIso
        (asIso ((openExtensionRestrictionAdjunction ℝ i hi).unit.app F))) ≪≫
    compactSectionSupportedOpenDiagramIso i hi
      ((openExtensionByZero ℝ i hi).obj F) (fun y hy =>
        Submission.Obl.hs304_compact_source_germ_calculus.extensionSh_stalk_isZero i hi F y hy)

/-- The comparison carries coefficients by the actual open-adjunction unit
and then by the unique compact extension. -/
theorem openExtensionCompactSectionDiagramIso_hom_apply
    (i : X ⟶ Y) (hi : IsOpenEmbedding i) (F : RealSheaf X) (V : Opens Y)
    (s : compactSections F ((Opens.map i).obj V)) :
    ((openExtensionCompactSectionDiagramIso i hi F).hom.app V) s =
      compactCorestrict ((openExtensionByZero ℝ i hi).obj F)
        (hi.isOpenMap.adjunction.counit.app V).le
        (openRestrictionCompactSectionsEquiv i hi ((openExtensionByZero ℝ i hi).obj F)
          ((Opens.map i).obj V)
          (compactSectionsMap ((openExtensionRestrictionAdjunction ℝ i hi).unit.app F)
            ((Opens.map i).obj V) s)) := rfl

/-- No coefficient choice enters the compact-section extension comparison. -/
theorem openExtensionCompactSectionDiagramIso_naturality
    (i : X ⟶ Y) (hi : IsOpenEmbedding i) {F G : RealSheaf X} (a : F ⟶ G) :
    Functor.whiskerLeft (Opens.map i) (compactSectionDiagramMap a) ≫
        (openExtensionCompactSectionDiagramIso i hi G).hom =
      (openExtensionCompactSectionDiagramIso i hi F).hom ≫
        compactSectionDiagramMap ((openExtensionByZero ℝ i hi).map a) := by
  apply NatTrans.ext
  funext V
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro s
  change ((openExtensionCompactSectionDiagramIso i hi G).hom.app V)
      (compactSectionsMap a ((Opens.map i).obj V) s) =
    compactSectionsMap ((openExtensionByZero ℝ i hi).map a) V
      (((openExtensionCompactSectionDiagramIso i hi F).hom.app V) s)
  rw [openExtensionCompactSectionDiagramIso_hom_apply,
    openExtensionCompactSectionDiagramIso_hom_apply]
  let t := openRestrictionCompactSectionsEquiv i hi ((openExtensionByZero ℝ i hi).obj F)
    ((Opens.map i).obj V)
    (compactSectionsMap ((openExtensionRestrictionAdjunction ℝ i hi).unit.app F)
      ((Opens.map i).obj V) s)
  have hn := LinearMap.congr_fun
    (compactCorestrict_naturality ((openExtensionByZero ℝ i hi).map a)
      (hi.isOpenMap.adjunction.counit.app V).le) t
  erw [hn]
  apply congrArg (compactCorestrict ((openExtensionByZero ℝ i hi).obj G)
    (hi.isOpenMap.adjunction.counit.app V).le)
  apply Subtype.ext
  exact congrArg (fun b : F ⟶ (hi.sheafPullback (ModuleCat.{0} ℝ)).obj
      ((openExtensionByZero ℝ i hi).obj G) =>
        b.hom.app (op ((Opens.map i).obj V)) s.val)
    ((openExtensionRestrictionAdjunction ℝ i hi).unit.naturality a)

end

end Submission.Obl.hs304_local_verdier_theory_exists.Geometric
