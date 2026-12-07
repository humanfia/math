-- Adapted from this LOT tree, o164, session x0609, commit
-- 33954bf9a009ec7e607466f4a4f89aff5526a621,
-- Submission/Obl/hs304_compact_source_duality/CompactDual/ProperCoherence.lean.
-- Shared source pending HS304CompactSections acceptance; retain its original source comments.
import Submission.Obl.hs304_local_verdier_theory_exists.Geometric.CompactDual.ProperFunctor
import Submission.Obl.hs304_local_verdier_theory_exists.Geometric.CompactSections.ProperCoherence

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_local_verdier_theory_exists.Geometric

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

noncomputable section

variable {K : Type} [Field K] {X Y Z : TopCat.{0}}
    [T2Space X] [T2Space Y] [T2Space Z]
    [LocallyCompactSpace X] [LocallyCompactSpace Y] [LocallyCompactSpace Z]

/-- The actual proper compact-dual comparison respects composition under the
literal ordinary direct-image composition identification. -/
theorem compactDualSheafProperIso_comp (F : X.Sheaf (ModuleCat.{0} K))
    [TopCat.Sheaf.IsFlasque F] (q : X ⟶ Y) (r : Y ⟶ Z)
    (hq : IsProperMap q) (hr : IsProperMap r) (hqr : IsProperMap (q ≫ r)) :
    (compactDualSheafProperIso F (q ≫ r) hqr).hom =
      (compactDualSheafProperIso ((TopCat.Sheaf.pushforward (ModuleCat.{0} K) q).obj F) r hr).hom ≫
        (TopCat.Sheaf.pushforward (ModuleCat.{0} K) r).map
          (compactDualSheafProperIso F q hq).hom := by
  apply ObjectProperty.hom_ext
  apply NatTrans.ext
  funext U
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro φ
  apply LinearMap.ext
  intro s
  rfl

theorem compactDualSheafProperIso_id (F : X.Sheaf (ModuleCat.{0} K))
    [TopCat.Sheaf.IsFlasque F] (h : IsProperMap (𝟙 X)) :
    (compactDualSheafProperIso F (𝟙 X) h).hom = 𝟙 (compactDualSheaf F) := by
  apply ObjectProperty.hom_ext
  apply NatTrans.ext
  funext U
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro φ
  apply LinearMap.ext
  intro s
  rfl

def rawCompactDualProperIso (F : X.Sheaf (ModuleCat.{0} K))
    [TopCat.Sheaf.IsFlasque F] (q : X ⟶ Y) (hq : IsProperMap q) :
    rawCompactDualFunctor.obj (op ((TopCat.Sheaf.pushforward (ModuleCat.{0} K) q).obj F)) ≅
      (TopCat.Sheaf.pushforward (ModuleCat.{0} K) q).obj (rawCompactDualFunctor.obj (op F)) :=
  (rawCompactDualProperNatIso (K := K) q hq).app
    (op (⟨F, show TopCat.Sheaf.IsFlasque F from inferInstance⟩ : FlasqueSheaf K X))

theorem rawCompactDualProperIso_comp (F : X.Sheaf (ModuleCat.{0} K))
    [TopCat.Sheaf.IsFlasque F] (q : X ⟶ Y) (r : Y ⟶ Z)
    (hq : IsProperMap q) (hr : IsProperMap r) (hqr : IsProperMap (q ≫ r)) :
    (rawCompactDualProperIso F (q ≫ r) hqr).hom =
      (rawCompactDualProperIso ((TopCat.Sheaf.pushforward (ModuleCat.{0} K) q).obj F) r hr).hom ≫
        (TopCat.Sheaf.pushforward (ModuleCat.{0} K) r).map
          (rawCompactDualProperIso F q hq).hom := by
  let P := TopCat.Sheaf.pushforward (ModuleCat.{0} K) r
  let E := rawCompactDualFunctor_flabbyIso
    ((TopCat.Sheaf.pushforward (ModuleCat.{0} K) q).obj F)
  have hc : P.map E.inv ≫ P.map E.hom = 𝟙 _ := by
    rw [← P.map_comp, E.inv_hom_id, P.map_id]
  change (rawCompactDualFunctor_flabbyIso
      ((TopCat.Sheaf.pushforward (ModuleCat.{0} K) (q ≫ r)).obj F)).hom ≫
      (compactDualSheafProperIso F (q ≫ r) hqr).hom ≫
      (TopCat.Sheaf.pushforward (ModuleCat.{0} K) (q ≫ r)).map
        (rawCompactDualFunctor_flabbyIso F).inv =
    (rawCompactDualFunctor_flabbyIso
      (P.obj ((TopCat.Sheaf.pushforward (ModuleCat.{0} K) q).obj F))).hom ≫
      (compactDualSheafProperIso ((TopCat.Sheaf.pushforward (ModuleCat.{0} K) q).obj F) r hr).hom ≫
      P.map E.inv ≫ P.map (E.hom ≫ (compactDualSheafProperIso F q hq).hom ≫
        (TopCat.Sheaf.pushforward (ModuleCat.{0} K) q).map (rawCompactDualFunctor_flabbyIso F).inv)
  rw [compactDualSheafProperIso_comp]
  simp only [Functor.map_comp, Category.assoc]
  rw [← Category.assoc (P.map E.inv) (P.map E.hom) _, hc, Category.id_comp]
  rfl

theorem rawCompactDualProperIso_id (F : X.Sheaf (ModuleCat.{0} K))
    [TopCat.Sheaf.IsFlasque F] (h : IsProperMap (𝟙 X)) :
    (rawCompactDualProperIso F (𝟙 X) h).hom = 𝟙 (rawCompactDualFunctor.obj (op F)) := by
  change (rawCompactDualFunctor_flabbyIso F).hom ≫
    (compactDualSheafProperIso F (𝟙 X) h).hom ≫ (rawCompactDualFunctor_flabbyIso F).inv = 𝟙 _
  rw [compactDualSheafProperIso_id, Category.id_comp, Iso.hom_inv_id]

end

end Submission.Obl.hs304_local_verdier_theory_exists.Geometric
