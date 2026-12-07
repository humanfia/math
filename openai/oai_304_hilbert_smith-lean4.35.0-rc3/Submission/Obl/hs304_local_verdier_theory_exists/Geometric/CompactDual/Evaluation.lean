-- Adapted from this LOT tree, o164, session x0609, commit
-- 33954bf9a009ec7e607466f4a4f89aff5526a621,
-- Submission/Obl/hs304_compact_source_duality/CompactDual/Evaluation.lean.
-- Shared source pending HS304CompactSections acceptance; retain its original source comments.
import Submission.Obl.hs304_local_verdier_theory_exists.Geometric.CompactDual.Functor
import Submission.Obl.hs304_local_verdier_theory_exists.Geometric.CompactSections.Cutoff

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_local_verdier_theory_exists.Geometric

open CategoryTheory Opposite TopologicalSpace

noncomputable section

variable {K : Type} [Field K] {X : TopCat.{0}} [T2Space X] [LocallyCompactSpace X]

/-- A compactly supported dual section ignores compact sections vanishing near its support. -/
theorem compactDual_annihilates_zero_near_support (F : X.Sheaf (ModuleCat.{0} K))
    [TopCat.Sheaf.IsFlasque F] (U : Opens X) (t : compactSections (compactDualSheaf F) U)
    (C : Set X) (hC : IsCompact C) (hCU : C ⊆ U)
    (htC : t.val ∈ sectionsSupportedIn (compactDualSheaf F) U C)
    (V : Opens X) (hVU : V ≤ U) (hCV : C ⊆ V) (s : compactSections F U)
    (hsV : (F.obj.map (homOfLE hVU).op).hom s.val = 0) :
    (show Module.Dual K (compactSections F U) from t.val) s = 0 := by
  obtain ⟨B, hB, hBU, hsB⟩ := s.property
  have hsBV : s.val ∈ sectionsSupportedIn F U (B \ V) :=
    sectionsSupportedIn_diff_open F U B hB.isClosed V hVU s.val hsB hsV
  let O : Opens X := U ⊓ ⟨Cᶜ, hC.isClosed.isOpen_compl⟩
  have hOU : O ≤ U := inf_le_left
  have hBVO : B \ (V : Set X) ⊆ O := by
    intro x hx
    exact ⟨hBU hx.1, fun hxC => hx.2 (hCV hxC)⟩
  let r : compactSections F O :=
    ⟨(F.obj.map (homOfLE hOU).op).hom s.val,
      B \ V, hB.diff V.isOpen, hBVO, sectionsSupportedIn_restrict F hOU (B \ V) hsBV⟩
  have hr : compactCorestrict F hOU r = s := Subtype.ext
    (compactExtension_unique F hOU r.val _ s.val (extendCompactSection_spec F hOU r)
      ⟨rfl, B \ V, hB.diff V.isOpen, hBVO, hsBV⟩)
  have htO : (show Module.Dual K (compactSections F U) from t.val).comp
      (compactCorestrict F hOU) = 0 := by
    exact htC O hOU (Set.disjoint_left.mpr (by
      intro x hx hxC
      exact hx.2 hxC))
  rw [← hr]
  exact LinearMap.congr_fun htO r

theorem compactDual_evaluation_independent (F : X.Sheaf (ModuleCat.{0} K))
    [TopCat.Sheaf.IsFlasque F] (U : Opens X) (t : compactSections (compactDualSheaf F) U)
    (C D : Set X) (hC : IsCompact C) (hD : IsCompact D) (hCU : C ⊆ U) (hDU : D ⊆ U)
    (htC : t.val ∈ sectionsSupportedIn (compactDualSheaf F) U C)
    (htD : t.val ∈ sectionsSupportedIn (compactDualSheaf F) U D)
    (V W : Opens X) (hVU : V ≤ U) (hWU : W ≤ U) (hCV : C ⊆ V) (hDW : D ⊆ W)
    (s : F.obj.obj (op U)) (a b : compactSections F U)
    (ha : (F.obj.map (homOfLE hVU).op).hom a.val = (F.obj.map (homOfLE hVU).op).hom s)
    (hb : (F.obj.map (homOfLE hWU).op).hom b.val = (F.obj.map (homOfLE hWU).op).hom s) :
    (show Module.Dual K (compactSections F U) from t.val) a =
      (show Module.Dual K (compactSections F U) from t.val) b := by
  have htCD : t.val ∈ sectionsSupportedIn (compactDualSheaf F) U (C ∩ D) :=
    sectionsSupportedIn_inter_closed (compactDualSheaf F) U C D hC.isClosed hD.isClosed t.val htC htD
  have hCDVW : C ∩ D ⊆ (V ⊓ W : Opens X) := fun x hx => ⟨hCV hx.1, hDW hx.2⟩
  have hVWU : V ⊓ W ≤ U := inf_le_left.trans hVU
  have haz : (F.obj.map (homOfLE hVWU).op).hom (a - b).val = 0 := by
    change F.obj.map (homOfLE hVWU).op (a.val - b.val) = 0
    rw [map_sub]
    have ha' := congrArg (F.obj.map (homOfLE (show V ⊓ W ≤ V from inf_le_left)).op).hom ha
    have hb' := congrArg (F.obj.map (homOfLE (show V ⊓ W ≤ W from inf_le_right)).op).hom hb
    simp only [sectionRestriction_comp] at ha' hb'
    rw [ha', hb', sub_self]
  have h := compactDual_annihilates_zero_near_support F U t (C ∩ D)
    (hC.inter_right hD.isClosed) (fun x hx => hCU hx.1) htCD
    (V ⊓ W) hVWU hCDVW (a - b) haz
  rw [map_sub] at h
  exact sub_eq_zero.mp h

/-- A value obtained by evaluating any compact cutoff near a dual section's support. -/
def IsCompactDualEvaluation (F : X.Sheaf (ModuleCat.{0} K)) [TopCat.Sheaf.IsFlasque F]
    (U : Opens X) (s : F.obj.obj (op U)) (t : compactSections (compactDualSheaf F) U) (z : K) : Prop :=
  ∃ C : Set X, IsCompact C ∧ C ⊆ U ∧
    t.val ∈ sectionsSupportedIn (compactDualSheaf F) U C ∧
    ∃ (a : compactSections F U) (V : Opens X) (hVU : V ≤ U), C ⊆ V ∧
      (F.obj.map (homOfLE hVU).op).hom a.val = (F.obj.map (homOfLE hVU).op).hom s ∧
      (show Module.Dual K (compactSections F U) from t.val) a = z

theorem existsUnique_compactDualEvaluation (F : X.Sheaf (ModuleCat.{0} K))
    [TopCat.Sheaf.IsFlasque F] (U : Opens X) (s : F.obj.obj (op U))
    (t : compactSections (compactDualSheaf F) U) : ∃! z : K, IsCompactDualEvaluation F U s t z := by
  obtain ⟨C, hC, hCU, htC⟩ := t.property
  obtain ⟨a, V, hVU, hCV, ha⟩ := exists_compactSection_cutoff F U C hC hCU s
  refine ⟨(show Module.Dual K (compactSections F U) from t.val) a,
    ⟨C, hC, hCU, htC, a, V, hVU, hCV, ha, rfl⟩, ?_⟩
  rintro z ⟨D, hD, hDU, htD, b, W, hWU, hDW, hb, rfl⟩
  exact compactDual_evaluation_independent F U t D C hD hC hDU hCU htD htC
    W V hWU hVU hDW hCV s b a hb ha

def compactBidualValue (F : X.Sheaf (ModuleCat.{0} K)) [TopCat.Sheaf.IsFlasque F]
    (U : Opens X) (s : F.obj.obj (op U)) (t : compactSections (compactDualSheaf F) U) : K :=
  (existsUnique_compactDualEvaluation F U s t).choose

theorem compactBidualValue_spec (F : X.Sheaf (ModuleCat.{0} K)) [TopCat.Sheaf.IsFlasque F]
    (U : Opens X) (s : F.obj.obj (op U)) (t : compactSections (compactDualSheaf F) U) :
    IsCompactDualEvaluation F U s t (compactBidualValue F U s t) :=
  (existsUnique_compactDualEvaluation F U s t).choose_spec.1

theorem compactBidualValue_eq (F : X.Sheaf (ModuleCat.{0} K)) [TopCat.Sheaf.IsFlasque F]
    (U : Opens X) (s : F.obj.obj (op U)) (t : compactSections (compactDualSheaf F) U)
    (C : Set X) (hC : IsCompact C) (hCU : C ⊆ U)
    (htC : t.val ∈ sectionsSupportedIn (compactDualSheaf F) U C)
    (a : compactSections F U) (V : Opens X) (hVU : V ≤ U) (hCV : C ⊆ V)
    (ha : (F.obj.map (homOfLE hVU).op).hom a.val = (F.obj.map (homOfLE hVU).op).hom s) :
    compactBidualValue F U s t = (show Module.Dual K (compactSections F U) from t.val) a :=
  (existsUnique_compactDualEvaluation F U s t).unique (compactBidualValue_spec F U s t)
    ⟨C, hC, hCU, htC, a, V, hVU, hCV, ha, rfl⟩

/-- For an already compact section the new pairing is literal evaluation. -/
theorem compactBidualValue_compact (F : X.Sheaf (ModuleCat.{0} K)) [TopCat.Sheaf.IsFlasque F]
    (U : Opens X) (s : compactSections F U) (t : compactSections (compactDualSheaf F) U) :
    compactBidualValue F U s.val t = (show Module.Dual K (compactSections F U) from t.val) s := by
  obtain ⟨C, hC, hCU, htC⟩ := t.property
  exact compactBidualValue_eq F U s.val t C hC hCU htC s U le_rfl hCU rfl

theorem compactBidualValue_add_right (F : X.Sheaf (ModuleCat.{0} K)) [TopCat.Sheaf.IsFlasque F]
    (U : Opens X) (s : F.obj.obj (op U)) (t u : compactSections (compactDualSheaf F) U) :
    compactBidualValue F U s (t + u) = compactBidualValue F U s t + compactBidualValue F U s u := by
  obtain ⟨C, hC, hCU, htC⟩ := t.property
  obtain ⟨D, hD, hDU, huD⟩ := u.property
  have ht : t.val ∈ sectionsSupportedIn (compactDualSheaf F) U (C ∪ D) :=
    sectionsSupportedIn_mono _ _ Set.subset_union_left htC
  have hu : u.val ∈ sectionsSupportedIn (compactDualSheaf F) U (C ∪ D) :=
    sectionsSupportedIn_mono _ _ Set.subset_union_right huD
  have htu : (t + u).val ∈ sectionsSupportedIn (compactDualSheaf F) U (C ∪ D) :=
    (sectionsSupportedIn _ _ _).add_mem ht hu
  obtain ⟨a, V, hVU, hCV, ha⟩ := exists_compactSection_cutoff F U (C ∪ D)
    (hC.union hD) (Set.union_subset hCU hDU) s
  rw [compactBidualValue_eq F U s (t + u) (C ∪ D) (hC.union hD) (Set.union_subset hCU hDU) htu a V hVU hCV ha,
    compactBidualValue_eq F U s t (C ∪ D) (hC.union hD) (Set.union_subset hCU hDU) ht a V hVU hCV ha,
    compactBidualValue_eq F U s u (C ∪ D) (hC.union hD) (Set.union_subset hCU hDU) hu a V hVU hCV ha]
  rfl

theorem compactBidualValue_smul_right (F : X.Sheaf (ModuleCat.{0} K)) [TopCat.Sheaf.IsFlasque F]
    (U : Opens X) (s : F.obj.obj (op U)) (r : K) (t : compactSections (compactDualSheaf F) U) :
    compactBidualValue F U s (r • t) = r • compactBidualValue F U s t := by
  obtain ⟨C, hC, hCU, htC⟩ := t.property
  obtain ⟨a, V, hVU, hCV, ha⟩ := exists_compactSection_cutoff F U C hC hCU s
  have hrt : (r • t).val ∈ sectionsSupportedIn (compactDualSheaf F) U C :=
    (sectionsSupportedIn _ _ _).smul_mem r htC
  rw [compactBidualValue_eq F U s (r • t) C hC hCU hrt a V hVU hCV ha,
    compactBidualValue_eq F U s t C hC hCU htC a V hVU hCV ha]
  rfl

theorem compactBidualValue_add_left (F : X.Sheaf (ModuleCat.{0} K)) [TopCat.Sheaf.IsFlasque F]
    (U : Opens X) (s r : F.obj.obj (op U)) (t : compactSections (compactDualSheaf F) U) :
    compactBidualValue F U (s + r) t = compactBidualValue F U s t + compactBidualValue F U r t := by
  obtain ⟨C, hC, hCU, htC⟩ := t.property
  obtain ⟨a, V, hVU, hCV, ha⟩ := exists_compactSection_cutoff F U C hC hCU s
  obtain ⟨b, W, hWU, hCW, hb⟩ := exists_compactSection_cutoff F U C hC hCU r
  have hVWU : V ⊓ W ≤ U := inf_le_left.trans hVU
  have hCVW : C ⊆ (V ⊓ W : Opens X) := fun x hx => ⟨hCV hx, hCW hx⟩
  have hab : (F.obj.map (homOfLE hVWU).op).hom (a + b).val =
      (F.obj.map (homOfLE hVWU).op).hom (s + r) := by
    change (F.obj.map (homOfLE hVWU).op).hom (a.val + b.val) =
      (F.obj.map (homOfLE hVWU).op).hom (s + r)
    rw [map_add, map_add]
    have ha' := congrArg (F.obj.map (homOfLE (show V ⊓ W ≤ V from inf_le_left)).op).hom ha
    have hb' := congrArg (F.obj.map (homOfLE (show V ⊓ W ≤ W from inf_le_right)).op).hom hb
    simp only [sectionRestriction_comp] at ha' hb'
    rw [ha', hb']
  rw [compactBidualValue_eq F U (s + r) t C hC hCU htC (a + b) (V ⊓ W) hVWU hCVW hab,
    compactBidualValue_eq F U s t C hC hCU htC a V hVU hCV ha,
    compactBidualValue_eq F U r t C hC hCU htC b W hWU hCW hb]
  exact map_add _ _ _

theorem compactBidualValue_smul_left (F : X.Sheaf (ModuleCat.{0} K)) [TopCat.Sheaf.IsFlasque F]
    (U : Opens X) (s : F.obj.obj (op U)) (r : K) (t : compactSections (compactDualSheaf F) U) :
    compactBidualValue F U (r • s) t = r • compactBidualValue F U s t := by
  obtain ⟨C, hC, hCU, htC⟩ := t.property
  obtain ⟨a, V, hVU, hCV, ha⟩ := exists_compactSection_cutoff F U C hC hCU s
  have hra : (F.obj.map (homOfLE hVU).op).hom (r • a).val =
      (F.obj.map (homOfLE hVU).op).hom (r • s) := by
    change (F.obj.map (homOfLE hVU).op).hom (r • a.val) =
      (F.obj.map (homOfLE hVU).op).hom (r • s)
    rw [map_smul, map_smul, ha]
  rw [compactBidualValue_eq F U (r • s) t C hC hCU htC (r • a) V hVU hCV hra,
    compactBidualValue_eq F U s t C hC hCU htC a V hVU hCV ha]
  exact map_smul _ _ _

def compactBidualSection (F : X.Sheaf (ModuleCat.{0} K)) [TopCat.Sheaf.IsFlasque F]
    (U : Opens X) (s : F.obj.obj (op U)) : Module.Dual K (compactSections (compactDualSheaf F) U) where
  toFun := compactBidualValue F U s
  map_add' t u := compactBidualValue_add_right F U s t u
  map_smul' r t := compactBidualValue_smul_right F U s r t

def compactBidualSectionLinear (F : X.Sheaf (ModuleCat.{0} K)) [TopCat.Sheaf.IsFlasque F]
    (U : Opens X) : F.obj.obj (op U) →ₗ[K] Module.Dual K (compactSections (compactDualSheaf F) U) where
  toFun := compactBidualSection F U
  map_add' s r := LinearMap.ext (compactBidualValue_add_left F U s r)
  map_smul' r s := LinearMap.ext (compactBidualValue_smul_left F U s r)

theorem compactBidualValue_restrict (F : X.Sheaf (ModuleCat.{0} K)) [TopCat.Sheaf.IsFlasque F]
    {U V : Opens X} (hVU : V ≤ U) (s : F.obj.obj (op U))
    (t : compactSections (compactDualSheaf F) V) :
    compactBidualValue F U s (compactCorestrict (compactDualSheaf F) hVU t) =
      compactBidualValue F V ((F.obj.map (homOfLE hVU).op).hom s) t := by
  obtain ⟨C, hC, hCV, htC⟩ := t.property
  have htCU : (compactCorestrict (compactDualSheaf F) hVU t).val ∈
      sectionsSupportedIn (compactDualSheaf F) U C :=
    compactCorestrict_support (compactDualSheaf F) hVU C hC hCV t htC
  obtain ⟨a, W, hWV, hCW, ha⟩ := exists_compactSection_cutoff F V C hC hCV
    ((F.obj.map (homOfLE hVU).op).hom s)
  let b : compactSections F U := compactCorestrict F hVU a
  have hb : (F.obj.map (homOfLE (hWV.trans hVU)).op).hom b.val =
      (F.obj.map (homOfLE (hWV.trans hVU)).op).hom s := by
    change F.obj.map (homOfLE (hWV.trans hVU)).op b.val = _
    rw [← sectionRestriction_comp F hWV hVU b.val]
    change F.obj.map (homOfLE hWV).op
      ((F.obj.map (homOfLE hVU).op).hom (compactCorestrict F hVU a).val) = _
    rw [compactCorestrict_restrict, ha, sectionRestriction_comp]
  rw [compactBidualValue_eq F U s _ C hC (fun x hx => hVU (hCV hx)) htCU b W
      (hWV.trans hVU) hCW hb,
    compactBidualValue_eq F V ((F.obj.map (homOfLE hVU).op).hom s) t C hC hCV htC a W hWV hCW ha]
  have h := compactCorestrict_restrict (compactDualSheaf F) hVU t
  exact congrArg (fun φ : (compactDualSheaf F).obj.obj (op V) =>
    (show Module.Dual K (compactSections F V) from φ) a) h

/-- The canonical evaluation into the actual double compact-dual sheaf. -/
def compactBidualEvaluation (F : X.Sheaf (ModuleCat.{0} K)) [TopCat.Sheaf.IsFlasque F] :
    letI : TopCat.Sheaf.IsFlasque (compactDualSheaf F) := compactDualSheaf_isFlasque F
    F ⟶ compactDualSheaf (compactDualSheaf F) := by
  letI : TopCat.Sheaf.IsFlasque (compactDualSheaf F) := compactDualSheaf_isFlasque F
  exact ObjectProperty.homMk {
    app U := ModuleCat.ofHom (compactBidualSectionLinear F U.unop)
    naturality := by
      intro U V i
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro s
      apply LinearMap.ext
      intro t
      exact (compactBidualValue_restrict F i.unop.le s t).symm }

end

end Submission.Obl.hs304_local_verdier_theory_exists.Geometric
