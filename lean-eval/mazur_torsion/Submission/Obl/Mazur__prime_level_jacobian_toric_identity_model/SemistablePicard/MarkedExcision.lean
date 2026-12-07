import Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.SemistablePicard.FamilyExcision
namespace Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.PicardExcision
open AlgebraicGeometry CategoryTheory
open Submission.Lib.CurvePicard Picard NodalPicard
noncomputable section
universe u
def restrictEquiv {G H : Type*} [Group G] [Group H] (e : G ≃* H)
    (J : Subgroup G) (K : Subgroup H) (h : ∀ x, x ∈ J ↔ e x ∈ K) : J ≃* K where
  toFun x := ⟨e x.val,(h x.val).mp x.prop⟩
  invFun y := ⟨e.symm y.val,(h _).mpr (by rw [e.apply_symm_apply]; exact y.prop)⟩
  left_inv x := Subtype.ext (e.symm_apply_apply _)
  right_inv y := Subtype.ext (e.apply_symm_apply _)
  map_mul' x y := Subtype.ext (e.map_mul _ _)
variable {X Y : Scheme.{u}} {ι : Type*} {B D : ι → Scheme.{u}} (b : ∀ i, B i ⟶ X) (m : ∀ i, D i ⟶ Y)
/-- Change all the marked schemes by isomorphisms. The resulting action on
classes is pullback along the indicated isomorphism of the main curves. -/
def relativeIso (e : Y ≅ X) (v : ∀ i, D i ≅ B i)
    (fac : ∀ i, (v i).hom ≫ b i = m i ≫ e.hom) : relative b ≃* relative m :=
  restrictEquiv (picardIso e.symm) _ _ fun L ↦ by
    have eq (i) : pull (m i) (pull e.hom L) = pull (v i).hom (pull (b i) L) := by
      rw [← pull_comp_apply,← fac,pull_comp_apply]
    rw [mem_relative,mem_relative]
    refine ⟨fun h i ↦ (eq i).trans (by rw [h,map_one]),fun h i ↦ ?_⟩
    apply (picardIso (v i).symm).injective
    exact (eq i).symm.trans ((h i).trans (map_one _).symm)
def markedRestriction (U : X.Opens) (j : Y ⟶ X) [IsOpenImmersion j] (hr : Set.range j = U)
    (a : ∀ i, D i ⟶ B i) [∀ i, IsOpenImmersion (a i)]
    (hb : ∀ i, Set.range (a i) = (b i ⁻¹ᵁ U : Set _))
    (fac : ∀ i, a i ≫ b i = m i ≫ j) : relative (fun i ↦ b i ∣_ U) ≃* relative m := by
  let e := IsOpenImmersion.isoOfRangeEq j U.ι (hr.trans U.range_ι.symm)
  let v (i) := IsOpenImmersion.isoOfRangeEq (a i) (b i ⁻¹ᵁ U).ι ((hb i).trans (b i ⁻¹ᵁ U).range_ι.symm)
  apply relativeIso _ _ e v
  intro i
  apply (cancel_mono U.ι).mp
  rw [Category.assoc,morphismRestrict_ι,← Category.assoc,IsOpenImmersion.isoOfRangeEq_hom_fac,
    Category.assoc,IsOpenImmersion.isoOfRangeEq_hom_fac,fac]
end
end Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.PicardExcision
