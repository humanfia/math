import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.CartierIdeal
import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.OpenSections
import Mathlib.RingTheory.LocalProperties.Basic
namespace Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.SectionIdeal
open AlgebraicGeometry CategoryTheory TopologicalSpace
open Submission.Lib.CurvePicard Submission.Lib.CurvePicardDiagonal
open FrameSections
set_option backward.isDefEq.respectTransparency false
noncomputable section
universe u
variable {X : Scheme.{u}} {U V : X.Opens} {e : Frames X}
def restrict (i : V ≤ U) (t : sections e U) : sections e V :=
  ⟨_,(predicate e).res i.hom t.val t.prop⟩
/-- On an affine subopen, restrictions from an affine open generate all
sections over the new coordinate ring. -/
theorem generated_by_restrictions (i : V ≤ U) (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (P : Submodule Γ(X,V) (sections e V)) (hP : ∀ t : sections e U, restrict i t ∈ P) :
    P = ⊤ := by
  let Q := P.map (sections e V).subtype
  have hQ : Q = sections e V := eq_sections_on_affine e hV Q
    (by rintro _ ⟨s,_,rfl⟩; exact s.prop) (fun y => by
      obtain ⟨a,ha⟩ := exists_section_unit_affine e hU ⟨y.val,i y.prop⟩
      exact ⟨⟨(restrict i a).val, restrict i a,hP a,rfl⟩,ha⟩)
  apply top_unique
  intro t _
  have h : t.val ∈ Q := hQ.symm ▸ t.prop
  obtain ⟨t',ht',ht⟩ := h
  exact (show t' = t from Subtype.ext ht) ▸ ht'
variable (s : sections e⁻¹ ⊤)
private theorem pairing_exists (t : sections e U) : ∃ a : Γ(X,U),
    germs U a = t.val * (restrict le_top s).val :=
  product_regular e t.prop (restrict (le_top (a := U)) s).prop
/-- Evaluation of the dual section on a section of the line. -/
def pairing (U : X.Opens) : sections e U →ₗ[Γ(X,U)] Γ(X,U) where
  toFun t := (pairing_exists s t).choose
  map_add' t u := germs_injective U (by
    rw [(pairing_exists s _).choose_spec,map_add,(pairing_exists s _).choose_spec,(pairing_exists s _).choose_spec]
    exact add_mul ..)
  map_smul' a t := germs_injective U (by
    change germs U _ = germs U (a * _)
    rw [(pairing_exists s _).choose_spec,map_mul,(pairing_exists s _).choose_spec]
    exact mul_assoc ..)
theorem germ_pairing (t : sections e U) (x : U) : germs U (pairing s U t) x =
    t.val x * s.val ⟨x.val,trivial⟩ := congrFun (pairing_exists s t).choose_spec x
theorem restrict_pairing (i : V ≤ U) (t : sections e U) :
    X.presheaf.map i.hom.op (pairing s U t) = pairing s V (restrict i t) := by
  apply germs_injective V
  funext x
  rw [germ_pairing]
  exact (X.presheaf.germ_res_apply i.hom x.val x.prop _).trans (germ_pairing s t ⟨x.val,i x.prop⟩)
def idealAt (U : X.Opens) : Ideal Γ(X,U) := LinearMap.range (pairing s U)
theorem map_idealAt (i : V ≤ U) (hU : IsAffineOpen U) (hV : IsAffineOpen V) :
    (idealAt s U).map (X.presheaf.map i.hom.op).hom = idealAt s V := by
  apply le_antisymm
  · apply Ideal.map_le_iff_le_comap.mpr
    rintro _ ⟨t,rfl⟩
    exact ⟨restrict i t,(restrict_pairing s i t).symm⟩
  · let J := (idealAt s U).map (X.presheaf.map i.hom.op).hom
    let P := Submodule.comap (pairing s V) J
    have hP : P = ⊤ := generated_by_restrictions i hU hV _ (fun t => by
      change pairing s V (restrict i t) ∈ J
      rw [← restrict_pairing]
      exact Ideal.mem_map_of_mem _ (show pairing s U t ∈ idealAt s U from ⟨_,rfl⟩))
    rintro _ ⟨t,rfl⟩
    exact (show t ∈ P from hP.symm ▸ Submodule.mem_top)
/-- The image ideal sheaf of evaluation against the dual section. -/
def ideal : X.IdealSheafData where
  ideal U := idealAt s U
  map_ideal_basicOpen U f := map_idealAt s (X.basicOpen_le f) U.prop (X.affineBasicOpen f).prop
theorem germ_idealAt (hU : IsAffineOpen U) (x : U) :
    (idealAt s U).map (X.presheaf.germ U x.val x.prop).hom = Ideal.span {s.val ⟨x.val,trivial⟩} := by
  apply le_antisymm
  · apply Ideal.map_le_iff_le_comap.mpr
    rintro _ ⟨t,rfl⟩
    apply Ideal.mem_span_singleton.mpr
    exact ⟨t.val x,(germ_pairing s t x).trans (mul_comm _ _)⟩
  · apply (Ideal.span_singleton_le_iff_mem _).mpr
    obtain ⟨t,h⟩ := exists_section_unit_affine e hU x
    have ht : germs U (pairing s U t) x ∈ (idealAt s U).map (X.presheaf.germ U x.val x.prop).hom :=
      Ideal.mem_map_of_mem _ (show pairing s U t ∈ idealAt s U from ⟨_,rfl⟩)
    rwa [germ_pairing, Ideal.unit_mul_mem_iff_mem _ h] at ht
/-- Extension to an affine chart recovers the ideal on that affine open. -/
theorem affine_ideal (I : X.IdealSheafData) (U : X.affineOpens) :
    specIdeal _ (I.comap U.prop.fromSpec) = I.ideal U := by
  let q := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (I.ideal U)))
  have sq : IsPullback q (I.subschemeCover.f U) U.prop.fromSpec I.subschemeι :=
    IsOpenImmersion.isPullback _ _ _ _ (by rw [I.subschemeCover_map_subschemeι,I.glueDataObjι_ι])
      (by rw [U.prop.opensRange_fromSpec,I.opensRange_subschemeCover_map])
  conv_lhs => rw [← I.ker_subschemeι, ker_comap_of_isPullback sq, specIdeal_ker]
  exact Ideal.mk_ker (I := I.ideal U)
private theorem affine_stalk_ext {B : CommRingCat.{u}} {I J : (Spec B).IdealSheafData}
    (h : ∀ x, stalkIdeal I x = stalkIdeal J x) : specIdeal B I = specIdeal B J := by
  apply Ideal.eq_of_localization_maximal
  intro P hP
  let x : PrimeSpectrum B := ⟨P,hP.isPrime⟩
  let φ := (Scheme.ΓSpecIso B).inv ≫ (Spec B).presheaf.germ ⊤ x trivial
  have hφ (K : (Spec B).IdealSheafData) :
      (stalkIdeal K x).map (Spec.stalkIso B x).hom.hom =
        (specIdeal B K).map (algebraMap B (Localization.AtPrime P)) := by
    rw [stalkIdeal,Spec.fromSpecStalk_eq,specIdeal_comap,Ideal.map_map]
    congr 1
    change (φ ≫ (Spec.stalkIso B x).hom).hom = _
    simp [φ, ← Spec.algebraMap_stalkIso_inv, x]
  rw [← hφ I, ← hφ J,h]
/-- Equality of ideal sheaves can be checked in the local rings. -/
theorem stalk_ext {I J : X.IdealSheafData} (h : ∀ x, stalkIdeal I x = stalkIdeal J x) : I = J := by
  apply Scheme.IdealSheafData.ext
  funext U
  rw [← affine_ideal I U, ← affine_ideal J U]
  exact affine_stalk_ext (fun y => by rw [stalkIdeal_comap,stalkIdeal_comap,h])
theorem stalk_span (x : X) : stalkIdeal (ideal s) x = Ideal.span {s.val ⟨x,trivial⟩} := by
  obtain ⟨U,hU,hx,-⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top x)
  rw [stalkIdeal_fromSpec _ hU hx, affine_ideal (ideal s) ⟨U,hU⟩]
  exact germ_idealAt s hU ⟨x,hx⟩
/-- A regular section of the dual gives a Cartier presentation of the
original line. Its chosen stalk generators are the values of the section. -/
def presentation (h : ∀ x : X, IsLeftRegular (s.val ⟨x,trivial⟩)) : CartierIdeal.Presentation X := by
  have localSection (x : X) : ∃ (U : X.Opens) (_ : x ∈ U) (g : Γ(X,U)),
      ∀ y : U, s.val ⟨y.val,trivial⟩ * (e.val x y.val).val = germs U g y := by
    obtain ⟨U,hx,i,g,hg⟩ := s.prop ⟨x,trivial⟩
    refine ⟨U,hx,g,fun y => ?_⟩
    have he := hg y
    simpa only [Pi.mul_apply,unitValues,Subgroup.coe_inv,Pi.inv_apply,inv_inv] using he
  choose U hU g hg using localSection
  exact ⟨fun x => s.val ⟨x,trivial⟩, h, U, hU, g, e.val, fun x y hy => hg x ⟨y,hy⟩⟩
theorem cartier (h : ∀ x : X, IsLeftRegular (s.val ⟨x,trivial⟩)) : CartierIdeal.IsCartier (ideal s) := by
  let E := presentation s h
  refine ⟨fun x => ⟨E.U x,E.mem x,E.sectionAt x,fun y hy => ?_⟩,
    fun x => ⟨_,h x,stalk_span s x⟩⟩
  rw [stalk_span, ← E.equation x y hy, Ideal.span_singleton_mul_right_unit (E.frame x y).isUnit]
  rfl
theorem lineClass (h : ∀ x : X, IsLeftRegular (s.val ⟨x,trivial⟩)) :
    CartierIdeal.lineClass (ideal s) (cartier s h) = QuotientGroup.mk e := by
  let I := ideal s
  let E := CartierIdeal.presentation I (cartier s h)
  have he (x : X) : Ideal.span {E.generator x} = Ideal.span {(presentation s h).generator x} :=
    (CartierIdeal.stalk_span I (cartier s h) x).symm.trans (stalk_span s x)
  exact E.lineClass_eq (presentation s h) he
/-- The canonical dual section of a Cartier presentation takes the value
of its chosen regular generator in each stalk. -/
def canonicalSection (E : CartierIdeal.Presentation X) : sections E.frames⁻¹ ⊤ := by
  refine ⟨fun x => E.generator x.val, fun x => ?_⟩
  refine ⟨E.U x.val,E.mem x.val,le_top,E.sectionAt x.val,fun y => ?_⟩
  change E.generator y.val * ↑(((E.frame x.val y.val)⁻¹)⁻¹) = _
  rw [inv_inv]
  exact E.equation x.val y.val y.prop
theorem ideal_canonical (I : X.IdealSheafData) (hI : CartierIdeal.IsCartier I) :
    ideal (canonicalSection (CartierIdeal.presentation I hI)) = I := by
  apply stalk_ext
  intro x
  rw [stalk_span,CartierIdeal.stalk_span I hI]
  rfl
def pullDual {Y : Scheme.{u}} (f : Y ⟶ X) : sections (pullFrames f e)⁻¹ ⊤ := by
  have he : pullFrames f e⁻¹ = (pullFrames f e)⁻¹ :=
    (LocalEquations.pullEquations f f.continuous (Picard.pullFamilies f) (Picard.regular_pull f)).map_inv _
  refine ⟨pullValues f ⊤ s.val,?_⟩
  rw [← he]
  exact pullValues_mem f _ s.prop
theorem ideal_pull {Y : Scheme.{u}} (f : Y ⟶ X) : (ideal s).comap f = ideal (pullDual s f) := by
  apply stalk_ext
  intro y
  rw [stalkIdeal_comap, stalk_span, stalk_span, Ideal.map_span, Set.image_singleton]
  rfl
end
end Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.SectionIdeal
