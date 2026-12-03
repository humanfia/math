-- Adapted from this LOT tree, o164, session x0609, commit
-- 33954bf9a009ec7e607466f4a4f89aff5526a621,
-- Submission/Obl/hs304_compact_source_duality/CompactDual/OpenEvaluation.lean.
-- Shared source pending HS304CompactSections acceptance; retain its original source comments.
import Submission.Obl.hs304_local_verdier_theory_exists.Geometric.CompactDual.OpenRestriction

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_local_verdier_theory_exists.Geometric

open CategoryTheory CategoryTheory.Limits TopologicalSpace Topology Opposite

noncomputable section

variable {K : Type} [Field K] {X Y : TopCat.{0}} [T2Space X] [T2Space Y]
    [LocallyCompactSpace X] [LocallyCompactSpace Y] (i : X ⟶ Y) (hi : IsOpenEmbedding i)

local instance openEvaluationDualFlasque (Z : TopCat.{0}) [T2Space Z] [LocallyCompactSpace Z]
    (F : Z.Sheaf (ModuleCat.{0} K)) [TopCat.Sheaf.IsFlasque F] :
    TopCat.Sheaf.IsFlasque (compactDualSheaf F) := compactDualSheaf_isFlasque F

local instance openEvaluationRestrictionFlasque (F : Y.Sheaf (ModuleCat.{0} K))
    [TopCat.Sheaf.IsFlasque F] :
    TopCat.Sheaf.IsFlasque ((hi.sheafPullback (ModuleCat.{0} K)).obj F) :=
  openRestriction_isFlasque i hi F

theorem compactBidualValue_openRestriction (F : Y.Sheaf (ModuleCat.{0} K))
    [TopCat.Sheaf.IsFlasque F] (U : Opens X)
    (s : F.obj.obj (op (hi.functor.obj U)))
    (t : compactSections (compactDualSheaf ((hi.sheafPullback (ModuleCat.{0} K)).obj F)) U) :
    compactBidualValue ((hi.sheafPullback (ModuleCat.{0} K)).obj F) U s t =
      compactBidualValue F (hi.functor.obj U) s
        (openRestrictionCompactSectionsEquiv i hi (compactDualSheaf F) U
          (compactSectionsMap (compactDualSheafOpenRestrictionIso i hi F).hom U t)) := by
  let G := (hi.sheafPullback (ModuleCat.{0} K)).obj F
  let a := (compactDualSheafOpenRestrictionIso i hi F).hom
  let u := openRestrictionCompactSectionsEquiv i hi (compactDualSheaf F) U (compactSectionsMap a U t)
  obtain ⟨C, hC, hCU, htC⟩ := t.property
  have huC : u.val ∈ sectionsSupportedIn (compactDualSheaf F) (hi.functor.obj U) (i '' C) :=
    sectionsSupportedIn_openRestriction_image i hi (compactDualSheaf F) U C _
      (sectionsSupportedIn_map a U C htC)
  obtain ⟨b, W, hWU, hCW, hb⟩ := exists_compactSection_cutoff G U C hC hCU s
  have hbF : (F.obj.map (hi.functor.map (homOfLE hWU)).op).hom
      (openRestrictionCompactSectionsEquiv i hi F U b).val =
        (F.obj.map (hi.functor.map (homOfLE hWU)).op).hom s := hb
  rw [compactBidualValue_eq G U s t C hC hCU htC b W hWU hCW hb,
    compactBidualValue_eq F (hi.functor.obj U) s u (i '' C)
      (hC.image i.hom.continuous) (Set.image_mono hCU) huC
      (openRestrictionCompactSectionsEquiv i hi F U b) (hi.functor.obj W)
      (hi.functor.map (homOfLE hWU)).le (Set.image_mono hCW) hbF]
  rfl

/-- The actual open comparison preserves the same compact-cutoff evaluation. -/
theorem compactBidualEvaluation_openRestriction (F : Y.Sheaf (ModuleCat.{0} K))
    [TopCat.Sheaf.IsFlasque F] :
    (hi.sheafPullback (ModuleCat.{0} K)).map (compactBidualEvaluation F) ≫
        (compactDualSheafOpenRestrictionIso i hi (compactDualSheaf F)).inv ≫
        compactDualSheafMap (compactDualSheafOpenRestrictionIso i hi F).hom =
      compactBidualEvaluation ((hi.sheafPullback (ModuleCat.{0} K)).obj F) := by
  apply ObjectProperty.hom_ext
  apply NatTrans.ext
  funext U
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro s
  apply LinearMap.ext
  intro t
  exact (compactBidualValue_openRestriction i hi F U.unop s t).symm

end

end Submission.Obl.hs304_local_verdier_theory_exists.Geometric
