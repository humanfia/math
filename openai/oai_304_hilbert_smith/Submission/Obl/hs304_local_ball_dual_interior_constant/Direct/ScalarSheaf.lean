-- Adapted from this LOT tree, obligation o181, session x0840, commit 71d1ec6dda1fe4ad4add4fc5f94e1ed4c35d99a3,
-- Submission/Obl/hs304_local_point_ball_models/ScalarSheaf.lean. Original source credits are retained below.
import Submission.Obl.hs304_verdier_core_stability.ClosedSheaves
import Submission.Lib.HS304SheafCharacters.SheafCharacters
import Submission.Obl.hs304_open_core_image_duality.AmbientSupport.PointStalks

/-!
# Closed support and scalar endomorphisms

This develops the closed-support splitting argument suggested by x0733's
2026-10-26 09:59 post on o204. A nonzero map into a sheaf with scalar
endomorphisms cannot be an isomorphism on a proper closed subset and zero
elsewhere if the target has a nonzero stalk at every point.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Submission.Lib.HS304SheafWitt
open scoped Submission.Lib.HS304SheafCharacters

namespace Submission.Obl.hs304_local_ball_dual_interior_constant.Direct

noncomputable section

local instance scalarSheafLinear (X : TopCat.{0}) : Linear ℝ (RealSheaf X) := realSheafLinear X

abbrev scalarStalk (X : TopCat.{0}) (x : X) : RealSheaf X ⥤ ModuleCat.{0} ℝ :=
  Submission.Lib.HS304SheafCharacters.sheafStalk (K := ℝ) x

private lemma sheaf_hom_eq_zero_of_stalks {X : TopCat.{0}} {A F : RealSheaf X}
    (c : A ⟶ F) (hc : ∀ x, (scalarStalk X x).map c = 0) : c = 0 := by
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext U
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro s
  change c.hom.app U s = 0
  apply TopCat.Presheaf.section_ext F U.unop _ _
  intro x hx
  rw [map_zero]
  have h := congrArg (fun f => f (A.presheaf.germ U.unop x hx s)) (hc x)
  change (TopCat.Presheaf.stalkFunctor (ModuleCat.{0} ℝ) x).map c.hom
    (A.presheaf.germ U.unop x hx s) = 0 at h
  rw [TopCat.Presheaf.stalkFunctor_map_germ_apply] at h
  exact h

/-- The closed-support unit yields a factorization of a map which is
zero on the stalks outside the closed subset. -/
theorem factor_of_zero_stalks_off_closed {X : TopCat.{0}} {S : Set X}
    (hS : IsClosed S) {A F : RealSheaf X} (c : A ⟶ F)
    (hc : ∀ x, x ∉ S → (scalarStalk X x).map c = 0) :
    ∃ k : ((TopCat.Sheaf.pullback (ModuleCat.{0} ℝ) (TopCat.closedIncl hS)).comp
      (TopCat.Sheaf.pushforward (ModuleCat.{0} ℝ) (TopCat.closedIncl hS))).obj A ⟶ F,
      ((TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{0} ℝ)
        (TopCat.closedIncl hS)).unit.app A) ≫ k = c := by
  let adj := TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{0} ℝ)
    (TopCat.closedIncl hS)
  let u := adj.unit.app A
  letI : Epi u := Submission.Obl.hs304_verdier_core_stability.closedUnit_epi hS A
  have hk : kernel.ι u ≫ c = 0 := by
    apply sheaf_hom_eq_zero_of_stalks
    intro x
    rw [Functor.map_comp]
    by_cases hx : x ∈ S
    · haveI : IsIso ((scalarStalk X x).map u) :=
        TopCat.closedIncl_unit_stalk_isIso (C := ModuleCat.{0} ℝ) hS A ⟨x, hx⟩
      have hz : (scalarStalk X x).map (kernel.ι u) = 0 := by
        apply (cancel_mono ((scalarStalk X x).map u)).mp
        rw [zero_comp, ← Functor.map_comp, kernel.condition, Functor.map_zero]
      rw [hz, zero_comp]
    · rw [hc x hx, comp_zero]
  exact ⟨Abelian.epiDesc u c hk, Abelian.comp_epiDesc u c hk⟩

/-- A nonzero map which is invertible after closed restriction is
invertible globally when its target has only scalar endomorphisms and
nonzero stalks everywhere. -/
theorem isIso_of_scalar_target_closed_restriction {X : TopCat.{0}} {S : Set X}
    (hS : IsClosed S) {A F : RealSheaf X} (c : A ⟶ F) (hc : c ≠ 0)
    (hres : IsIso ((TopCat.Sheaf.pullback (ModuleCat.{0} ℝ)
      (TopCat.closedIncl hS)).map c))
    (hoff : ∀ x, x ∉ S → (scalarStalk X x).map c = 0)
    (hF : ∀ x, ¬ IsZero ((scalarStalk X x).obj F))
    (hEnd : ∀ e : F ⟶ F, ∃ r : ℝ, e = r • 𝟙 F) : IsIso c := by
  let P := TopCat.Sheaf.pullback (ModuleCat.{0} ℝ) (TopCat.closedIncl hS)
  let Q := TopCat.Sheaf.pushforward (ModuleCat.{0} ℝ) (TopCat.closedIncl hS)
  let adj := TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{0} ℝ)
    (TopCat.closedIncl hS)
  let uA := adj.unit.app A
  let uF := adj.unit.app F
  letI : IsIso (P.map c) := hres
  obtain ⟨k, hk⟩ := factor_of_zero_stalks_off_closed hS c hoff
  have hn : c ≫ uF = uA ≫ Q.map (P.map c) := adj.unit.naturality c
  let e : F ⟶ F := uF ≫ Q.map (inv (P.map c)) ≫ k
  have he : c ≫ e = c := by
    calc
      c ≫ e = (c ≫ uF) ≫ Q.map (inv (P.map c)) ≫ k := by simp [e, Category.assoc]
      _ = (uA ≫ Q.map (P.map c)) ≫ Q.map (inv (P.map c)) ≫ k := by rw [hn]
      _ = uA ≫ k := by simp [Category.assoc, ← Q.map_comp]
      _ = c := hk
  have he0 : e ≠ 0 := by
    intro hz
    rw [hz, comp_zero] at he
    exact hc he.symm
  obtain ⟨r, hr⟩ := hEnd e
  have hr0 : r ≠ 0 := by
    intro hz
    apply he0
    rw [hr, hz]
    exact zero_smul ℝ (𝟙 F)
  let E : F ≅ F :=
    { hom := r • 𝟙 F
      inv := r⁻¹ • 𝟙 F
      hom_inv_id := by simp [Linear.smul_comp, Linear.comp_smul, smul_smul, hr0]
      inv_hom_id := by simp [Linear.smul_comp, Linear.comp_smul, smul_smul, hr0] }
  haveI : IsIso e := by
    rw [hr]
    exact ⟨⟨E.inv, E.hom_inv_id, E.inv_hom_id⟩⟩
  have hSall (x : X) : x ∈ S := by
    by_contra hx
    have hz : IsZero ((scalarStalk X x).obj (Q.obj (P.obj F))) :=
      Submission.Obl.hs304_verdier_core_stability.closedPush_stalk_zero hS (P.obj F) x hx
    have hez : (scalarStalk X x).map e = 0 := by
      change (scalarStalk X x).map (uF ≫ Q.map (inv (P.map c)) ≫ k) = 0
      rw [Functor.map_comp, hz.eq_of_tgt ((scalarStalk X x).map uF) 0, zero_comp]
    apply hF x
    rw [IsZero.iff_id_eq_zero]
    have hi := congrArg (fun f => f ≫ inv ((scalarStalk X x).map e)) hez
    simpa only [IsIso.hom_inv_id, zero_comp] using hi
  apply (TopCat.Presheaf.isIso_iff_stalkFunctor_map_iso c).mpr
  intro x
  haveI : IsIso ((scalarStalk X x).map uA) :=
    TopCat.closedIncl_unit_stalk_isIso (C := ModuleCat.{0} ℝ) hS A ⟨x, hSall x⟩
  haveI : IsIso ((scalarStalk X x).map uF) :=
    TopCat.closedIncl_unit_stalk_isIso (C := ModuleCat.{0} ℝ) hS F ⟨x, hSall x⟩
  have hn' := congrArg (fun f => (scalarStalk X x).map f) hn
  simp only [Functor.map_comp] at hn'
  have hcx : (scalarStalk X x).map c = (scalarStalk X x).map uA ≫
      (scalarStalk X x).map (Q.map (P.map c)) ≫ inv ((scalarStalk X x).map uF) := by
    apply (cancel_mono ((scalarStalk X x).map uF)).mp
    simpa only [Category.assoc, IsIso.inv_hom_id, Category.comp_id] using hn'
  change IsIso ((scalarStalk X x).map c)
  rw [hcx]
  infer_instance

/-- For a map between line stalks, it suffices to know that its nonzero
stalk locus is closed. Scalar rigidity of the target makes it invertible. -/
theorem isIso_of_scalar_target_zero_or_iso {X : TopCat.{0}} {A F : RealSheaf X}
    (c : A ⟶ F) (hc : c ≠ 0)
    (hclosed : IsClosed {x | (scalarStalk X x).map c ≠ 0})
    (hcases : ∀ x, (scalarStalk X x).map c = 0 ∨ IsIso ((scalarStalk X x).map c))
    (hF : ∀ x, ¬ IsZero ((scalarStalk X x).obj F))
    (hEnd : ∀ e : F ⟶ F, ∃ r : ℝ, e = r • 𝟙 F) : IsIso c := by
  let S : Set X := {x | (scalarStalk X x).map c ≠ 0}
  let i := TopCat.closedIncl hclosed
  let P := TopCat.Sheaf.pullback (ModuleCat.{0} ℝ) i
  have hres : IsIso (P.map c) := by
    apply (TopCat.Presheaf.isIso_iff_stalkFunctor_map_iso (P.map c)).mpr
    intro z
    haveI : IsIso ((scalarStalk X z.val).map c) :=
      (hcases z.val).resolve_left z.property
    let E := Submission.Obl.hs304_open_core_image_duality.AmbientSupport.sheafPullbackStalkNatIso
      (K := ℝ) i z
    apply (NatIso.isIso_map_iff E c).mp
    change IsIso ((scalarStalk X z.val).map c)
    exact (hcases z.val).resolve_left z.property
  exact isIso_of_scalar_target_closed_restriction hclosed c hc hres
    (fun x hx => Classical.not_not.mp hx) hF hEnd

/-- The nonzero-germ locus of a section is closed. -/
def sectionGermSupport {X : TopCat.{0}} (F : RealSheaf X) (s : F.obj.obj (op ⊤)) : Set X :=
  {x | F.presheaf.germ ⊤ x (Set.mem_univ x) s ≠ 0}

theorem sectionGermSupport_isClosed {X : TopCat.{0}} (F : RealSheaf X)
    (s : F.obj.obj (op ⊤)) : IsClosed (sectionGermSupport F s) := by
  apply isOpen_compl_iff.mp
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  have hx0 : F.presheaf.germ ⊤ x (Set.mem_univ x) s = 0 := Classical.not_not.mp hx
  have heq : F.presheaf.germ ⊤ x (Set.mem_univ x) s =
      F.presheaf.germ ⊤ x (Set.mem_univ x) 0 := by rw [map_zero]; exact hx0
  obtain ⟨U, hxU, iU, iU', hU⟩ :=
    F.presheaf.germ_eq x (Set.mem_univ x) (Set.mem_univ x) s 0 heq
  have hs0 : F.presheaf.map iU.op s = 0 := by simpa only [map_zero] using hU
  apply Filter.mem_of_superset (U.isOpen.mem_nhds hxU)
  intro y hy
  change ¬ F.presheaf.germ ⊤ y (Set.mem_univ y) s ≠ 0
  apply not_not.mpr
  rw [← F.presheaf.germ_res_apply iU y hy s, hs0, map_zero]

end

end Submission.Obl.hs304_local_ball_dual_interior_constant.Direct
