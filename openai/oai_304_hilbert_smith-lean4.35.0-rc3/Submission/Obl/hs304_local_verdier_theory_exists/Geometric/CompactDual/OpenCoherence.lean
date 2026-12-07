-- Adapted from this LOT tree, o164, session x0609, commit
-- 33954bf9a009ec7e607466f4a4f89aff5526a621,
-- Submission/Obl/hs304_compact_source_duality/CompactDual/OpenCoherence.lean.
-- Shared source pending HS304CompactSections acceptance; retain its original source comments.
import Submission.Obl.hs304_local_verdier_theory_exists.Geometric.CompactSections.OpenCoherence
import Submission.Obl.hs304_local_verdier_theory_exists.Geometric.CompactDual.OpenRestriction
import Submission.Obl.hs304_local_verdier_theory_exists.Geometric.CompactDual.OpenProperBaseChange

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_local_verdier_theory_exists.Geometric

open CategoryTheory CategoryTheory.Limits TopologicalSpace Topology Opposite

noncomputable section

attribute [local instance] openProperDualFlasque openProperRestrictionFlasque

variable {K : Type} [Field K]

local instance openCompositeFlasque {A B C : TopCat.{0}}
    (i : B ⟶ A) (k : C ⟶ B) (hi : IsOpenEmbedding i) (hk : IsOpenEmbedding k)
    (F : A.Sheaf (ModuleCat.{0} K)) [TopCat.Sheaf.IsFlasque F] :
    TopCat.Sheaf.IsFlasque
      ((hi.sheafPullback (ModuleCat.{0} K) ⋙ hk.sheafPullback (ModuleCat.{0} K)).obj F) := by
  change TopCat.Sheaf.IsFlasque ((hk.sheafPullback (ModuleCat.{0} K)).obj
    ((hi.sheafPullback (ModuleCat.{0} K)).obj F))
  exact openRestriction_isFlasque k hk _

variable {X Y Z : TopCat.{0}} [T2Space X] [T2Space Y] [T2Space Z]
    [LocallyCompactSpace X] [LocallyCompactSpace Y] [LocallyCompactSpace Z]

/-- Actual compact-dual restriction comparisons respect the actual sectionwise
composition isomorphism. -/
theorem compactDualSheafOpenRestrictionIso_comp
    (i : X ⟶ Y) (k : Z ⟶ X)
    (hi : IsOpenEmbedding i) (hk : IsOpenEmbedding k) (hik : IsOpenEmbedding (k ≫ i))
    (F : Y.Sheaf (ModuleCat.{0} K)) [TopCat.Sheaf.IsFlasque F] :
    compactDualSheafMap ((openRestrictionSheafCompIso i k hi hk hik).hom.app F) ≫
        (compactDualSheafOpenRestrictionIso k hk ((hi.sheafPullback (ModuleCat.{0} K)).obj F)).hom ≫
        (hk.sheafPullback (ModuleCat.{0} K)).map (compactDualSheafOpenRestrictionIso i hi F).hom ≫
        (openRestrictionSheafCompIso i k hi hk hik).hom.app (compactDualSheaf F) =
      (compactDualSheafOpenRestrictionIso (k ≫ i) hik F).hom := by
  apply ObjectProperty.hom_ext
  apply NatTrans.ext
  funext U
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro φ
  change Module.Dual K (compactSections ((hik.sheafPullback (ModuleCat.{0} K)).obj F) U.unop) at φ
  apply LinearMap.ext
  intro c
  let C := (openRestrictionSheafCompIso (R := K) i k hi hk hik).app F
  let E := (compactSectionDiagram F).mapIso
    (eqToIso (openRestrictionCompositeOpens i k hi hk hik U.unop))
  let Oi := openRestrictionCompactSectionsEquiv i hi F (hk.functor.obj U.unop)
  let Ok := openRestrictionCompactSectionsEquiv k hk ((hi.sheafPullback (ModuleCat.{0} K)).obj F) U.unop
  let Oik := openRestrictionCompactSectionsEquiv (k ≫ i) hik F U.unop
  let t := Oik.symm c
  let u := Ok.symm (Oi.symm (E.hom c))
  have hu : u = compactSectionsMap C.inv U.unop t := by
    apply Ok.injective
    rw [LinearEquiv.apply_symm_apply]
    apply Oi.injective
    rw [LinearEquiv.apply_symm_apply]
    have h := openRestrictionCompactSections_comp F i k hi hk hik U.unop t
    dsimp only [t] at h
    rw [LinearEquiv.apply_symm_apply] at h
    exact h
  have hc : compactSectionsMap C.hom U.unop u = t := by
    rw [hu]
    change ((compactSectionsFunctor U.unop).map C.inv ≫
      (compactSectionsFunctor U.unop).map C.hom) t = t
    rw [← Functor.map_comp, C.inv_hom_id]
    rfl
  change φ (compactSectionsMap C.hom U.unop u) = φ t
  exact congrArg φ hc

/-- The identity restriction comparison is compatible with actual compact duality. -/
theorem compactDualSheafOpenRestrictionIso_id (h : IsOpenEmbedding (𝟙 X))
    (F : X.Sheaf (ModuleCat.{0} K)) [TopCat.Sheaf.IsFlasque F] :
    (compactDualSheafOpenRestrictionIso (𝟙 X) h F).hom ≫
        (openRestrictionSheafIdIso h).hom.app (compactDualSheaf F) ≫
        compactDualSheafMap ((openRestrictionSheafIdIso h).hom.app F) =
      𝟙 (compactDualSheaf ((h.sheafPullback (ModuleCat.{0} K)).obj F)) := by
  apply ObjectProperty.hom_ext
  apply NatTrans.ext
  funext U
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro φ
  change Module.Dual K (compactSections ((h.sheafPullback (ModuleCat.{0} K)).obj F) U.unop) at φ
  apply LinearMap.ext
  intro c
  have hc := openRestrictionCompactSections_id F h U.unop c
  change φ ((openRestrictionCompactSectionsEquiv (𝟙 X) h F U.unop).symm
    (((compactSectionDiagram F).mapIso (eqToIso (openRestrictionIdentityOpens h U.unop))).inv
      (compactSectionsMap ((openRestrictionSheafIdIso h).hom.app F) U.unop c))) = φ c
  rw [← hc]
  have he := ConcreteCategory.congr_hom
    ((compactSectionDiagram F).mapIso (eqToIso (openRestrictionIdentityOpens h U.unop))).hom_inv_id
    (openRestrictionCompactSectionsEquiv (𝟙 X) h F U.unop c)
  change (((compactSectionDiagram F).mapIso
    (eqToIso (openRestrictionIdentityOpens h U.unop))).inv
      (((compactSectionDiagram F).mapIso
        (eqToIso (openRestrictionIdentityOpens h U.unop))).hom
          (openRestrictionCompactSectionsEquiv (𝟙 X) h F U.unop c))) =
    openRestrictionCompactSectionsEquiv (𝟙 X) h F U.unop c at he
  rw [he, LinearEquiv.symm_apply_apply]

/-- The sheafification-based dual has the same actual open-composition square. -/
theorem rawCompactDualOpenRestrictionIso_comp
    (i : X ⟶ Y) (k : Z ⟶ X)
    (hi : IsOpenEmbedding i) (hk : IsOpenEmbedding k) (hik : IsOpenEmbedding (k ≫ i))
    (F : Y.Sheaf (ModuleCat.{0} K)) [TopCat.Sheaf.IsFlasque F] :
    rawCompactDualFunctor.map ((openRestrictionSheafCompIso i k hi hk hik).hom.app F).op ≫
        (rawCompactDualOpenRestrictionIso k hk ((hi.sheafPullback (ModuleCat.{0} K)).obj F)).hom ≫
        (hk.sheafPullback (ModuleCat.{0} K)).map (rawCompactDualOpenRestrictionIso i hi F).hom ≫
        (openRestrictionSheafCompIso i k hi hk hik).hom.app (rawCompactDualFunctor.obj (op F)) =
      (rawCompactDualOpenRestrictionIso (k ≫ i) hik F).hom := by
  let Ri := hi.sheafPullback (ModuleCat.{0} K)
  let Rk := hk.sheafPullback (ModuleCat.{0} K)
  let Rik := hik.sheafPullback (ModuleCat.{0} K)
  let A := (Ri ⋙ Rk).obj F
  let B := Rik.obj F
  let σ := rawCompactDualFunctor_flabbyIso F
  let σR := rawCompactDualFunctor_flabbyIso (Ri.obj F)
  let σA := rawCompactDualFunctor_flabbyIso A
  let σB := rawCompactDualFunctor_flabbyIso B
  let e := (openRestrictionSheafCompIso (R := K) i k hi hk hik).hom.app F
  let eD := (openRestrictionSheafCompIso (R := K) i k hi hk hik).hom.app (compactDualSheaf F)
  let eR := (openRestrictionSheafCompIso (R := K) i k hi hk hik).hom.app
    (rawCompactDualFunctor.obj (op F))
  let aK := (compactDualSheafOpenRestrictionIso k hk (Ri.obj F)).hom
  let aI := (compactDualSheafOpenRestrictionIso i hi F).hom
  let aIK := (compactDualSheafOpenRestrictionIso (k ≫ i) hik F).hom
  let e' : (⟨A, show TopCat.Sheaf.IsFlasque A from inferInstance⟩ : FlasqueSheaf K Z) ⟶
      ⟨B, show TopCat.Sheaf.IsFlasque B from inferInstance⟩ := ObjectProperty.homMk e
  have hσ := (rawCompactDualOnFlasqueIso (K := K) (X := Z)).hom.naturality e'.op
  change rawCompactDualFunctor.map e.op ≫ σA.hom = σB.hom ≫ compactDualSheafMap e at hσ
  have hc : Rk.map σR.inv ≫ Rk.map σR.hom = 𝟙 _ := by
    rw [← Rk.map_comp, σR.inv_hom_id, Rk.map_id]
  have he : Rk.map (Ri.map σ.inv) ≫ eR = eD ≫ Rik.map σ.inv :=
    (openRestrictionSheafCompIso (R := K) i k hi hk hik).hom.naturality σ.inv
  have hd : compactDualSheafMap e ≫ aK ≫ Rk.map aI ≫ eD = aIK :=
    compactDualSheafOpenRestrictionIso_comp i k hi hk hik F
  change rawCompactDualFunctor.map e.op ≫ (σA.hom ≫ aK ≫ Rk.map σR.inv) ≫
      Rk.map (σR.hom ≫ aI ≫ Ri.map σ.inv) ≫ eR = σB.hom ≫ aIK ≫ Rik.map σ.inv
  simp only [Functor.map_comp, Category.assoc]
  rw [reassoc_of% hσ]
  rw [← Category.assoc (Rk.map σR.inv) (Rk.map σR.hom) _, hc, Category.id_comp]
  rw [he]
  simpa only [Category.assoc] using congrArg (fun m => σB.hom ≫ m ≫ Rik.map σ.inv) hd

theorem rawCompactDualOpenRestrictionIso_id (h : IsOpenEmbedding (𝟙 X))
    (F : X.Sheaf (ModuleCat.{0} K)) [TopCat.Sheaf.IsFlasque F] :
    (rawCompactDualOpenRestrictionIso (𝟙 X) h F).hom ≫
        (openRestrictionSheafIdIso h).hom.app (rawCompactDualFunctor.obj (op F)) ≫
        rawCompactDualFunctor.map ((openRestrictionSheafIdIso h).hom.app F).op =
      𝟙 (rawCompactDualFunctor.obj (op ((h.sheafPullback (ModuleCat.{0} K)).obj F))) := by
  letI : TopCat.Sheaf.IsFlasque ((𝟭 (X.Sheaf (ModuleCat.{0} K))).obj F) :=
    show TopCat.Sheaf.IsFlasque F from inferInstance
  let R := h.sheafPullback (ModuleCat.{0} K)
  let A := R.obj F
  let σ := rawCompactDualFunctor_flabbyIso F
  let σA := rawCompactDualFunctor_flabbyIso A
  let e := (openRestrictionSheafIdIso (R := K) h).hom.app F
  let eD := (openRestrictionSheafIdIso (R := K) h).hom.app (compactDualSheaf F)
  let eR := (openRestrictionSheafIdIso (R := K) h).hom.app (rawCompactDualFunctor.obj (op F))
  let a := (compactDualSheafOpenRestrictionIso (𝟙 X) h F).hom
  let e' : (⟨A, show TopCat.Sheaf.IsFlasque A from inferInstance⟩ : FlasqueSheaf K X) ⟶
      ⟨F, show TopCat.Sheaf.IsFlasque F from inferInstance⟩ := ObjectProperty.homMk e
  have hσ := (rawCompactDualOnFlasqueIso (K := K) (X := X)).inv.naturality e'.op
  change compactDualSheafMap e ≫ σA.inv = σ.inv ≫ rawCompactDualFunctor.map e.op at hσ
  have he : R.map σ.inv ≫ eR = eD ≫ σ.inv :=
    (openRestrictionSheafIdIso (R := K) h).hom.naturality σ.inv
  have hd : a ≫ eD ≫ compactDualSheafMap e = 𝟙 _ := compactDualSheafOpenRestrictionIso_id h F
  change (σA.hom ≫ a ≫ R.map σ.inv) ≫ eR ≫ rawCompactDualFunctor.map e.op = 𝟙 _
  simp only [Category.assoc]
  rw [reassoc_of% he, ← hσ]
  have ht := congrArg (fun m => σA.hom ≫ m ≫ σA.inv) hd
  erw [Category.id_comp, σA.hom_inv_id] at ht
  simpa only [Category.assoc] using ht

end

end Submission.Obl.hs304_local_verdier_theory_exists.Geometric
