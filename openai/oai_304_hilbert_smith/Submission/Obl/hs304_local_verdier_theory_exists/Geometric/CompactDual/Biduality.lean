-- Adapted from this LOT tree, o164, session x0609, commit
-- 33954bf9a009ec7e607466f4a4f89aff5526a621,
-- Submission/Obl/hs304_compact_source_duality/CompactDual/Biduality.lean.
-- Shared source pending HS304CompactSections acceptance; retain its original source comments.
import Submission.Obl.hs304_local_verdier_theory_exists.Geometric.CompactDual.Evaluation
import Submission.Lib.HS304CategoricalForms.ReflexiveDuality

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_local_verdier_theory_exists.Geometric

open CategoryTheory Opposite TopologicalSpace

noncomputable section

variable {K : Type} [Field K] {X : TopCat.{0}} [T2Space X] [LocallyCompactSpace X]

local instance bidualityCompactDualFlasque (F : X.Sheaf (ModuleCat.{0} K))
    [TopCat.Sheaf.IsFlasque F] : TopCat.Sheaf.IsFlasque (compactDualSheaf F) :=
  compactDualSheaf_isFlasque F

def compactDualSheafMap {F G : X.Sheaf (ModuleCat.{0} K)}
    [TopCat.Sheaf.IsFlasque F] [TopCat.Sheaf.IsFlasque G] (a : F ⟶ G) :
    compactDualSheaf G ⟶ compactDualSheaf F := ObjectProperty.homMk (compactDualPresheafMap a)

theorem compactBidualValue_naturality {F G : X.Sheaf (ModuleCat.{0} K)}
    [TopCat.Sheaf.IsFlasque F] [TopCat.Sheaf.IsFlasque G] (a : F ⟶ G)
    (U : Opens X) (s : F.obj.obj (op U)) (t : compactSections (compactDualSheaf G) U) :
    compactBidualValue F U s (compactSectionsMap (compactDualSheafMap a) U t) =
      compactBidualValue G U ((a.hom.app (op U)).hom s) t := by
  obtain ⟨C, hC, hCU, htC⟩ := t.property
  have htF : (compactSectionsMap (compactDualSheafMap a) U t).val ∈
      sectionsSupportedIn (compactDualSheaf F) U C :=
    sectionsSupportedIn_map (compactDualSheafMap a) U C htC
  obtain ⟨b, V, hVU, hCV, hb⟩ := exists_compactSection_cutoff F U C hC hCU s
  have hbG : (G.obj.map (homOfLE hVU).op).hom (compactSectionsMap a U b).val =
      (G.obj.map (homOfLE hVU).op).hom ((a.hom.app (op U)).hom s) := by
    have hn (z : F.obj.obj (op U)) :=
      ConcreteCategory.congr_hom (a.hom.naturality (homOfLE hVU).op) z
    calc
      _ = (a.hom.app (op V)).hom ((F.obj.map (homOfLE hVU).op).hom b.val) := (hn b.val).symm
      _ = (a.hom.app (op V)).hom ((F.obj.map (homOfLE hVU).op).hom s) := congrArg _ hb
      _ = _ := hn s
  rw [compactBidualValue_eq F U s _ C hC hCU htF b V hVU hCV hb,
    compactBidualValue_eq G U ((a.hom.app (op U)).hom s) t C hC hCU htC
      (compactSectionsMap a U b) V hVU hCV hbG]
  rfl

theorem compactBidualEvaluation_naturality {F G : X.Sheaf (ModuleCat.{0} K)}
    [TopCat.Sheaf.IsFlasque F] [TopCat.Sheaf.IsFlasque G] (a : F ⟶ G) :
    a ≫ compactBidualEvaluation G =
      compactBidualEvaluation F ≫ compactDualSheafMap (compactDualSheafMap a) := by
  apply ObjectProperty.hom_ext
  apply NatTrans.ext
  funext U
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro s
  apply LinearMap.ext
  intro t
  exact (compactBidualValue_naturality a U.unop s t).symm

theorem compactDual_apply_eq_of_restrict_eq (F : X.Sheaf (ModuleCat.{0} K))
    [TopCat.Sheaf.IsFlasque F] (U V : Opens X) (hVU : V ≤ U)
    (φ ψ : (compactDualSheaf F).obj.obj (op U))
    (hφψ : ((compactDualSheaf F).obj.map (homOfLE hVU).op).hom φ =
      ((compactDualSheaf F).obj.map (homOfLE hVU).op).hom ψ)
    (s : compactSections F U) (C : Set X) (hC : IsCompact C) (hCV : C ⊆ V)
    (hsC : s.val ∈ sectionsSupportedIn F U C) :
    (show Module.Dual K (compactSections F U) from φ) s =
      (show Module.Dual K (compactSections F U) from ψ) s := by
  let r : compactSections F V := ⟨(F.obj.map (homOfLE hVU).op).hom s.val,
    C, hC, hCV, sectionsSupportedIn_restrict F hVU C hsC⟩
  have hr : compactCorestrict F hVU r = s := Subtype.ext
    (compactExtension_unique F hVU r.val _ s.val (extendCompactSection_spec F hVU r)
      ⟨rfl, C, hC, hCV, hsC⟩)
  have h := congrArg (fun z : (compactDualSheaf F).obj.obj (op V) =>
    (show Module.Dual K (compactSections F V) from z) r) hφψ
  change (show Module.Dual K (compactSections F U) from φ) (compactCorestrict F hVU r) =
    (show Module.Dual K (compactSections F U) from ψ) (compactCorestrict F hVU r) at h
  simpa only [hr] using h

theorem compactBidualEvaluation_coherence (F : X.Sheaf (ModuleCat.{0} K))
    [TopCat.Sheaf.IsFlasque F] :
    compactBidualEvaluation (compactDualSheaf F) ≫ compactDualSheafMap (compactBidualEvaluation F) =
      𝟙 (compactDualSheaf F) := by
  apply ObjectProperty.hom_ext
  apply NatTrans.ext
  funext U
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro s
  apply LinearMap.ext
  intro u
  change compactBidualValue (compactDualSheaf F) U.unop s
      (compactSectionsMap (compactBidualEvaluation F) U.unop u) =
    (show Module.Dual K (compactSections F U.unop) from s) u
  obtain ⟨C, hC, hCU, huC⟩ := u.property
  have hηC : (compactSectionsMap (compactBidualEvaluation F) U.unop u).val ∈
      sectionsSupportedIn (compactDualSheaf (compactDualSheaf F)) U.unop C :=
    sectionsSupportedIn_map (compactBidualEvaluation F) U.unop C huC
  obtain ⟨v, V, hVU, hCV, hv⟩ := exists_compactSection_cutoff (compactDualSheaf F) U.unop C hC hCU s
  rw [compactBidualValue_eq (compactDualSheaf F) U.unop s _ C hC hCU hηC v V hVU hCV hv]
  change compactBidualValue F U.unop u.val v = (show Module.Dual K (compactSections F U.unop) from s) u
  rw [compactBidualValue_compact]
  exact compactDual_apply_eq_of_restrict_eq F U.unop V hVU v.val s hv u C hC hCV huC

/-- The compact-dual operation preserves the full category of flabby sheaves. -/
def flasqueCompactDualEndofunctor : (FlasqueSheaf K X)ᵒᵖ ⥤ FlasqueSheaf K X :=
  ObjectProperty.lift (flasqueSheaves K X) flasqueCompactDualFunctor (fun F => by
    letI : TopCat.Sheaf.IsFlasque F.unop.obj := F.unop.property
    exact compactDualSheaf_isFlasque F.unop.obj)

def flasqueCompactBidualEvaluation :
    𝟭 (FlasqueSheaf K X) ⟶ flasqueCompactDualEndofunctor.rightOp ⋙ flasqueCompactDualEndofunctor where
  app F := by
    letI : TopCat.Sheaf.IsFlasque F.obj := F.property
    exact ObjectProperty.homMk (compactBidualEvaluation F.obj)
  naturality := by
    intro F G a
    letI : TopCat.Sheaf.IsFlasque F.obj := F.property
    letI : TopCat.Sheaf.IsFlasque G.obj := G.property
    apply ObjectProperty.hom_ext
    exact compactBidualEvaluation_naturality a.hom

/-- Coherent bidual evaluation, without claiming that every flabby sheaf is reflexive. -/
def flasqueCompactBiduality : Submission.Lib.HS304CategoricalForms.Biduality (FlasqueSheaf K X) where
  functor := flasqueCompactDualEndofunctor
  evaluation := flasqueCompactBidualEvaluation
  coherence F := by
    letI : TopCat.Sheaf.IsFlasque F.obj := F.property
    apply ObjectProperty.hom_ext
    exact compactBidualEvaluation_coherence F.obj

end

end Submission.Obl.hs304_local_verdier_theory_exists.Geometric
