import Submission.Lib.HeckeCotangent.CotangentProduct
import Submission.Lib.HeckeCotangent.CotangentRigidity
import Submission.Lib.AbelianHomExtension
namespace Submission.Lib.HeckeCotangent.OriginGerm
open CategoryTheory AlgebraicGeometry MonObj IsLocalRing
open Submission.Lib.PointedAlbanese Submission.Lib.PrimeEisensteinQuotient
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {J : AbelianScheme baseQ}
/-- In characteristic zero, a group endomorphism with zero differential is constant. -/
theorem eq_one_of_diff_eq_zero (f : J.group ⟶ J.group) (hf : diff f = 0) :
    letI := J.commutative
    f = 1 := by
  let := J.commutative
  have := J.proper
  have := J.smooth
  have := J.connected
  have : IsIntegral J.group.X.left := Submission.Lib.AbelianHomExtension.integral_smooth_connected_group ℚ _
  have : IsLocallyNoetherian J.group.X.left := LocallyOfFiniteType.isLocallyNoetherian J.group.X.hom
  let d := (𝟙 J.group) * (𝟙 J.group)
  have hd : diff d = 1 + 1 := by rw [show d = _ from rfl, diff_mul, diff_id]
  have comm : d ≫ f = f ≫ d := by
    apply Grp.hom_ext
    change ((𝟙 J.group.X) * (𝟙 J.group.X)) ≫ f.hom.hom =
      f.hom.hom ≫ ((𝟙 J.group.X) * (𝟙 J.group.X))
    rw [mul_comp, comp_mul, Category.id_comp, Category.comp_id]
  have germ_comm : Function.Commute (pull f) (pull d) := by
    intro x
    exact DFunLike.congr_fun (((pull_comp f d).symm.trans (congrArg pull comm.symm)).trans (pull_comp d f)) x
  have h1 (x : stalk J) (hx : x ∈ I J) : pull d x - 2*x ∈ I J^2 := by
    have h := DFunLike.congr_fun hd ((I J).toCotangent ⟨x, hx⟩)
    change (I J).toCotangent ⟨pull d x, preserves d hx⟩ =
      (I J).toCotangent ⟨x,hx⟩ + (I J).toCotangent ⟨x,hx⟩ at h
    rw [← map_add, Ideal.toCotangent_eq] at h
    rw [two_mul]
    exact h
  have h2 (x : stalk J) (hx : x ∈ I J) : pull f x ∈ I J^2 :=
    ((I J).toCotangent_eq_zero ⟨pull f x, preserves f hx⟩).mp
      (DFunLike.congr_fun hf ((I J).toCotangent ⟨x,hx⟩))
  rw [ideal_eq] at h1 h2
  have kills := eq_zero_on_maximalIdeal_of_commutes_with_doubling (pull d).toRingHom (pull f).toRingHom h1 h2 germ_comm
  have constant : (pull f).toRingHom = (algebraMap ℚ (stalk J)).comp (aug J).toRingHom := by
    apply RingHom.ext
    intro x
    have hx : x - algebraMap ℚ _ (aug J x) ∈ I J := (AugmentedCotangent.center (aug J) x).property
    rw [ideal_eq] at hx
    have e := kills _ hx
    change pull f (x - algebraMap ℚ _ (aug J x)) = 0 at e
    rwa [map_sub, AlgHom.commutes, sub_eq_zero] at e
  have : IsDominant (inclusion J) := by
    constructor
    apply (dense_iff_closure_eq.mpr (genericPoint_spec J.group.X.left)).mono
    apply Set.singleton_subset_iff.mpr
    exact (Scheme.range_fromSpecStalk (X := J.group.X.left) (x := point J)).ge (genericPoint_specializes _)
  apply Grp.hom_ext
  apply Over.OverMorphism.ext
  apply ext_of_isDominant_of_isSeparated J.group.X.hom
    (f.hom.hom.w.trans (1 : J.group ⟶ J.group).hom.hom.w.symm) (inclusion J)
  rw [← spec_pull, constant]
  change Spec.map (CommRingCat.ofHom (aug J).toRingHom ≫ CommRingCat.ofHom (algebraMap ℚ (stalk J))) ≫
    inclusion J = inclusion J ≫ J.group.X.hom ≫ η[J.group.X].left
  rw [Spec.map_comp, Category.assoc, spec_aug, ← Category.assoc]
  exact congrArg (· ≫ η[J.group.X].left) (Spec.map_preimage (inclusion J ≫ J.group.X.hom))
end
end Submission.Lib.HeckeCotangent.OriginGerm
