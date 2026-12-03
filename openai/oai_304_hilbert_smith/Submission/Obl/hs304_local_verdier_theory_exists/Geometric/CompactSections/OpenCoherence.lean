-- Adapted from this LOT tree, o164, session x0609, commit
-- 33954bf9a009ec7e607466f4a4f89aff5526a621,
-- Submission/Obl/hs304_compact_source_duality/CompactSections/OpenCoherence.lean.
-- Shared source pending HS304CompactSections acceptance; retain its original source comments.
import Submission.Obl.hs304_local_verdier_theory_exists.Geometric.CompactSections.OpenRestriction
import Submission.Obl.hs304_local_verdier_theory_exists.Geometric.CompactSections.OpenProperBaseChange

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_local_verdier_theory_exists.Geometric

open CategoryTheory CategoryTheory.Limits TopologicalSpace Topology Opposite

noncomputable section

variable {R : Type} [Ring R] {X Y Z : TopCat.{0}}

theorem openRestrictionCompositeOpens (i : X ⟶ Y) (k : Z ⟶ X)
    (hi : IsOpenEmbedding i) (hk : IsOpenEmbedding k) (hik : IsOpenEmbedding (k ≫ i))
    (U : Opens Z) : hik.functor.obj U = hi.functor.obj (hk.functor.obj U) := by
  apply Opens.ext
  exact Set.image_comp i k (U : Set Z)

/-- The actual sectionwise open restriction composition comparison. -/
def openRestrictionSheafCompIso (i : X ⟶ Y) (k : Z ⟶ X)
    (hi : IsOpenEmbedding i) (hk : IsOpenEmbedding k) (hik : IsOpenEmbedding (k ≫ i)) :
    hi.sheafPullback (ModuleCat.{0} R) ⋙ hk.sheafPullback (ModuleCat.{0} R) ≅
      hik.sheafPullback (ModuleCat.{0} R) :=
  NatIso.ofComponents (fun F => ObjectProperty.isoMk _
    (NatIso.ofComponents (fun U =>
      F.obj.mapIso (eqToIso (openRestrictionCompositeOpens i k hi hk hik U.unop)).op) (by
        intro U V a
        change F.obj.map _ ≫ F.obj.map _ = F.obj.map _ ≫ F.obj.map _
        rw [← F.obj.map_comp, ← F.obj.map_comp]
        congr 1))) (by
    intro F G a
    apply ObjectProperty.hom_ext
    apply NatTrans.ext
    funext U
    exact (a.hom.naturality (eqToHom (openRestrictionCompositeOpens i k hi hk hik U.unop)).op).symm)

theorem openRestrictionIdentityOpens (h : IsOpenEmbedding (𝟙 X)) (U : Opens X) :
    h.functor.obj U = U := by
  apply Opens.ext
  exact Set.image_id _

/-- The actual sectionwise open restriction identity comparison. -/
def openRestrictionSheafIdIso (h : IsOpenEmbedding (𝟙 X)) :
    h.sheafPullback (ModuleCat.{0} R) ≅ 𝟭 (X.Sheaf (ModuleCat.{0} R)) :=
  NatIso.ofComponents (fun F => ObjectProperty.isoMk _
    (NatIso.ofComponents (fun U =>
      F.obj.mapIso (eqToIso (openRestrictionIdentityOpens h U.unop)).symm.op) (by
        intro U V a
        change F.obj.map _ ≫ F.obj.map _ = F.obj.map _ ≫ F.obj.map _
        rw [← F.obj.map_comp, ← F.obj.map_comp]
        congr 1))) (by
    intro F G a
    apply ObjectProperty.hom_ext
    apply NatTrans.ext
    funext U
    exact (a.hom.naturality (eqToHom (openRestrictionIdentityOpens h U.unop).symm).op).symm)

variable [T2Space X] [T2Space Y] [T2Space Z]

theorem openRestrictionCompactSections_comp (F : Y.Sheaf (ModuleCat.{0} R))
    (i : X ⟶ Y) (k : Z ⟶ X)
    (hi : IsOpenEmbedding i) (hk : IsOpenEmbedding k) (hik : IsOpenEmbedding (k ≫ i))
    (U : Opens Z) (s : compactSections ((hik.sheafPullback (ModuleCat.{0} R)).obj F) U) :
    ((compactSectionDiagram F).mapIso
      (eqToIso (openRestrictionCompositeOpens i k hi hk hik U))).hom
        (openRestrictionCompactSectionsEquiv (k ≫ i) hik F U s) =
      openRestrictionCompactSectionsEquiv i hi F (hk.functor.obj U)
        (openRestrictionCompactSectionsEquiv k hk ((hi.sheafPullback (ModuleCat.{0} R)).obj F) U
          (compactSectionsMap ((openRestrictionSheafCompIso i k hi hk hik).inv.app F) U s)) := by
  apply Subtype.ext
  rw [compactSectionDiagram_iso_val]
  rfl

theorem openRestrictionCompactSections_id (F : X.Sheaf (ModuleCat.{0} R))
    (h : IsOpenEmbedding (𝟙 X)) (U : Opens X)
    (s : compactSections ((h.sheafPullback (ModuleCat.{0} R)).obj F) U) :
    ((compactSectionDiagram F).mapIso (eqToIso (openRestrictionIdentityOpens h U))).hom
      (openRestrictionCompactSectionsEquiv (𝟙 X) h F U s) =
        compactSectionsMap ((openRestrictionSheafIdIso h).hom.app F) U s := by
  apply Subtype.ext
  rw [compactSectionDiagram_iso_val]
  rfl

end

end Submission.Obl.hs304_local_verdier_theory_exists.Geometric
