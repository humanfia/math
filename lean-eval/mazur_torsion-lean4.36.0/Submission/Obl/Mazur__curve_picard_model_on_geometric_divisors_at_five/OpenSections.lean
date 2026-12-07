import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.AffineSections
namespace Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.FrameSections
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open Submission.Lib.CurvePicard
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
variable {X Y : Scheme.{u}} (f : Y ⟶ X)
abbrev pullFrames (e : Frames X) : Frames Y :=
  LocalEquations.pullEquations f f.continuous (Picard.pullFamilies f) (Picard.regular_pull f) e
def pullValues (U : X.Opens) : Values U →+* Values (f ⁻¹ᵁ U) :=
  RingHom.pi fun y => (f.stalkMap y.val).hom.comp (Pi.evalRingHom (fun z : U => X.presheaf.stalk z.val) ⟨f y.val,y.prop⟩)
theorem pullValues_germs {U : X.Opens} (t : Γ(X,U)) :
    pullValues f U (germs U t) = germs (f ⁻¹ᵁ U) (f.app U t) :=
  funext fun y => f.germ_stalkMap_apply U y.val y.prop t
theorem regular_pullValues {U : X.Opens} {s : Values U} {y : f ⁻¹ᵁ U}
    (h : Regular s ⟨f y.val,y.prop⟩) : Regular (pullValues f U s) y := by
  obtain ⟨V,hx,i,t,ht⟩ := h
  refine ⟨f ⁻¹ᵁ V, hx, fun z hz => i hz, f.app V t, fun z => ?_⟩
  exact (congrArg (f.stalkMap z.val) (ht ⟨f z.val,z.prop⟩)).trans
    (f.germ_stalkMap_apply V z.val z.prop t)
theorem pullValues_mem (e : Frames X) {U : X.Opens} {s : Values U} (h : s ∈ sections e U) :
    pullValues f U s ∈ sections (pullFrames f e) (f ⁻¹ᵁ U) := by
  intro y
  have eq : pullValues f U (s * unitValues U (e.val (f y.val))⁻¹) =
      pullValues f U s * unitValues (f ⁻¹ᵁ U) ((pullFrames f e).val y.val)⁻¹ := by
    rw [map_mul]
    rfl
  rw [← eq]
  exact regular_pullValues f (h ⟨f y.val,y.prop⟩)
def pullSections (e : Frames X) (U : X.Opens) :
    sections e U →ₛₗ[(f.app U).hom] sections (pullFrames f e) (f ⁻¹ᵁ U) where
  toFun s := ⟨pullValues f U s.val, pullValues_mem f e s.prop⟩
  map_add' _ _ := Subtype.ext (map_add ..)
  map_smul' a s := by
    apply Subtype.ext
    change pullValues f U (germs U a * s.val) = germs _ (f.app U a) * _
    rw [map_mul, pullValues_germs]
variable [IsOpenImmersion f] {U : X.Opens}
theorem pullValues_bijective (hU : U ≤ f.opensRange) :
    Function.Bijective (pullValues f U) := by
  let p : (f ⁻¹ᵁ U) → U := fun y => ⟨f y.val,y.prop⟩
  have hp : Function.Bijective p := by
    constructor
    · exact fun a b h => Subtype.ext (f.isOpenEmbedding.injective (congrArg Subtype.val h))
    · rintro ⟨x,hx⟩
      obtain ⟨y,rfl⟩ := hU hx
      exact ⟨⟨y,hx⟩,rfl⟩
  let e := Equiv.ofBijective p hp
  let z := (Equiv.piCongrLeft (fun x : U => X.presheaf.stalk x.val) e).symm.trans
    (Equiv.piCongrRight fun y : f ⁻¹ᵁ U => (asIso (f.stalkMap y.val)).commRingCatIsoToRingEquiv.toEquiv)
  exact z.bijective
theorem regular_of_pullValues {s : Values U} {y : f ⁻¹ᵁ U}
    (hy : Regular (pullValues f U s) y) : Regular s ⟨f y.val,y.prop⟩ := by
  obtain ⟨V,hyV,i,a,ha⟩ := hy
  let j : f ''ᵁ V ≤ U := by rintro _ ⟨w,hw,rfl⟩; exact i hw
  let b := (f.appIso V).inv a
  refine ⟨f ''ᵁ V, ⟨y.val,hyV,rfl⟩,j,b,?_⟩
  rintro ⟨_,⟨w,hw,rfl⟩⟩
  apply (ConcreteCategory.bijective_of_isIso (f.stalkMap w)).1
  change pullValues f U s ⟨w,i hw⟩ = f.stalkMap w (X.presheaf.germ _ _ _ b)
  rw [f.germ_stalkMap_apply, ha ⟨w,hw⟩]
  have hv : V ≤ f ⁻¹ᵁ f ''ᵁ V := (f.preimage_image_eq V).ge
  have eq : f.appLE (f ''ᵁ V) V hv b = a := by
    rw [← f.appIso_hom']
    exact (f.appIso V).inv_hom_id_apply a
  rw [← eq]
  exact Y.presheaf.germ_res_apply (homOfLE hv) w hw _
theorem pullSections_bijective (hU : U ≤ f.opensRange) (e : Frames X) :
    Function.Bijective (pullSections f e U) := by
  refine ⟨fun a b h => Subtype.ext ((pullValues_bijective f hU).1 (congrArg Subtype.val h)),?_⟩
  intro t
  obtain ⟨s,hs⟩ := (pullValues_bijective f hU).2 t.val
  refine ⟨⟨s,?_⟩,Subtype.ext hs⟩
  rintro ⟨x,hx⟩
  obtain ⟨y,rfl⟩ := hU hx
  apply regular_of_pullValues (y := ⟨y,hx⟩) f
  change Regular (pullValues f U (s * unitValues U (e.val (f y))⁻¹)) _
  rw [map_mul,hs]
  exact t.prop ⟨y,hx⟩
/-- Affine open sections contain a generator at every point, including
when the ambient scheme is nonaffine. -/
theorem exists_section_unit_affine (e : Frames X) {U : X.Opens} (hU : IsAffineOpen U) (x : U) :
    ∃ s : sections e U, IsUnit (s.val x) := by
  let p := hU.fromSpec
  obtain ⟨x,hx⟩ := x
  obtain ⟨y,rfl⟩ : x ∈ Set.range p := hU.range_fromSpec.symm ▸ hx
  obtain ⟨s,hs⟩ := exists_section_unit (pullFrames p e) y
  let y' : p ⁻¹ᵁ U := ⟨y,hx⟩
  have h : ∃ t : sections (pullFrames p e) (p ⁻¹ᵁ U), IsUnit (t.val y') := by
    let t := (predicate (pullFrames p e)).res (homOfLE (le_top : p ⁻¹ᵁ U ≤ ⊤)) s.val s.prop
    exact ⟨⟨_,t⟩,hs⟩
  obtain ⟨t,ht⟩ := h
  obtain ⟨v,hv⟩ := (pullSections_bijective p hU.opensRange_fromSpec.ge e).2 t
  refine ⟨v,?_⟩
  have eq : p.stalkMap y (v.val ⟨p y,y'.prop⟩) = t.val y' :=
    congrArg (fun b : sections (pullFrames p e) (p ⁻¹ᵁ U) => b.val y') hv
  rw [← eq] at ht
  exact isUnit_of_map_unit (p.stalkMap y).hom _ ht
theorem sections_mul_inverse_affine (e : Frames X) {U : X.Opens} (hU : IsAffineOpen U) :
    sections e U * sections e⁻¹ U = 1 :=
  product_eq_one_of_generators e hU _ le_rfl (exists_section_unit_affine e hU)
    (exists_section_unit_affine e⁻¹ hU)
theorem invertible_sections_affine (e : Frames X) {U : X.Opens} (hU : IsAffineOpen U) :
    Module.Invertible Γ(X,U) (sections e U) :=
  invertible_of_product e U (sections_mul_inverse_affine e hU)
theorem eq_sections_on_affine (e : Frames X) {U : X.Opens} (hU : IsAffineOpen U)
    (P : Submodule Γ(X,U) (Values U)) (hP : P ≤ sections e U)
    (gen : ∀ x : U, ∃ s : P, IsUnit (s.val x)) : P = sections e U := by
  have h := congrArg (· * sections e U)
    (product_eq_one_of_generators e hU P hP gen (exists_section_unit_affine e⁻¹ hU))
  rwa [mul_assoc, mul_comm (sections e⁻¹ U) _, sections_mul_inverse_affine e hU, mul_one, one_mul] at h
end
end Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.FrameSections
