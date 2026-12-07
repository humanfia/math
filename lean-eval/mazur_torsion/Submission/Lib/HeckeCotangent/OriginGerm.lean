import Submission.Lib.PrimeEisensteinQuotient
import Submission.Lib.HeckeCotangent.AugmentedCotangent
namespace Submission.Lib.HeckeCotangent.OriginGerm
open CategoryTheory AlgebraicGeometry MonObj IsLocalRing
open Submission.Lib.PointedAlbanese Submission.Lib.PrimeEisensteinQuotient
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable (J : AbelianScheme baseQ)
abbrev point := η[J.group.X].left (closedPoint ℚ)
abbrev stalk := J.group.X.left.presheaf.stalk (point J)
abbrev inclusion := J.group.X.left.fromSpecStalk (point J)
scoped instance scalars : Algebra ℚ (stalk J) :=
  (Spec.preimage (inclusion J ≫ J.group.X.hom)).hom.toAlgebra
def aug : stalk J →ₐ[ℚ] ℚ := 
  @RingHom.toRatAlgHom (stalk J) ℚ _ _ (scalars J) _ (Scheme.stalkClosedPointTo η[J.group.X].left).hom
abbrev I := AugmentedCotangent.ideal (aug J)
abbrev V := (I J).Cotangent
theorem ideal_eq : I J = maximalIdeal (stalk J) :=
  ker_eq_maximalIdeal _ (fun q ↦ ⟨algebraMap ℚ _ q, (aug J).commutes q⟩)
scoped instance finite : FiniteDimensional ℚ (V J) := by
  have := J.proper
  have : IsLocallyNoetherian J.group.X.left := LocallyOfFiniteType.isLocallyNoetherian J.group.X.hom
  let F := ResidueField (stalk J)
  have surj : Function.Surjective (algebraMap ℚ F) := by
    intro y
    obtain ⟨z, rfl⟩ := residue_surjective (R := stalk J) y
    refine ⟨aug J z, ?_⟩
    change (residue (stalk J)) (algebraMap ℚ (stalk J) (aug J z)) = _
    apply Ideal.Quotient.eq.mpr
    rw [← ideal_eq]
    change aug J (_ - _) = 0
    simp
  have : FiniteDimensional ℚ F := Module.Finite.of_surjective (Algebra.linearMap ℚ F) surj
  change FiniteDimensional ℚ (Ideal.Cotangent _)
  rw [ideal_eq]
  exact Module.Finite.trans F _
variable {J}
private theorem fixes (f : J.group ⟶ J.group) : f.hom.hom.left (point J) = point J :=
  congrArg (fun g : _ ⟶ J.group.X => g.left (closedPoint ℚ)) (IsMonHom.one_hom f.hom.hom)
/-- Pullback of a germ by a group endomorphism fixing the origin. -/
def pull (f : J.group ⟶ J.group) : stalk J →ₐ[ℚ] stalk J :=
  (J.group.X.left.presheaf.stalkSpecializes (specializes_of_eq (fixes f)) ≫
    f.hom.hom.left.stalkMap (point J)).hom.toRatAlgHom
theorem spec_pull (f : J.group ⟶ J.group) :
    Spec.map (CommRingCat.ofHom (pull f).toRingHom) ≫ inclusion J = inclusion J ≫ f.hom.hom.left := by
  simp [pull, Spec.map_comp, Category.assoc, inclusion]
theorem hom_ext {A : Type} [CommRing A] {r s : stalk J →+* A}
    (h : Spec.map (CommRingCat.ofHom r) ≫ inclusion J =
      Spec.map (CommRingCat.ofHom s) ≫ inclusion J) : r = s :=
  congrArg CommRingCat.Hom.hom (Spec.map_inj.mp ((cancel_mono _).mp h))
theorem spec_aug : Spec.map (CommRingCat.ofHom (aug J).toRingHom) ≫ inclusion J = η[J.group.X].left :=
  Scheme.Spec_stalkClosedPointTo_fromSpecStalk η[J.group.X].left
theorem aug_pull (f : J.group ⟶ J.group) : (aug J).comp (pull f) = aug J := by
  apply AlgHom.toRingHom_injective
  apply hom_ext
  change Spec.map (CommRingCat.ofHom (pull f).toRingHom ≫ CommRingCat.ofHom (aug J).toRingHom) ≫ _ =
    Spec.map (CommRingCat.ofHom (aug J).toRingHom) ≫ inclusion J
  rw [Spec.map_comp, Category.assoc, spec_pull, ← Category.assoc, spec_aug]
  exact congrArg Over.Hom.left (IsMonHom.one_hom f.hom.hom)
theorem pull_id : pull (𝟙 J.group) = AlgHom.id ℚ _ := by
  apply AlgHom.toRingHom_injective
  apply hom_ext
  refine (spec_pull (𝟙 J.group)).trans ?_
  change _ ≫ 𝟙 _ = Spec.map (𝟙 _) ≫ _
  simp
theorem pull_comp (f g : J.group ⟶ J.group) : pull (f ≫ g) = (pull f).comp (pull g) := by
  apply AlgHom.toRingHom_injective
  apply hom_ext
  refine (spec_pull (f ≫ g)).trans ?_
  change _ ≫ f.hom.hom.left ≫ g.hom.hom.left =
    Spec.map (CommRingCat.ofHom (pull g).toRingHom ≫ CommRingCat.ofHom (pull f).toRingHom) ≫ _
  rw [Spec.map_comp, Category.assoc, spec_pull, ← Category.assoc (Spec.map _), spec_pull, Category.assoc]
theorem preserves (f : J.group ⟶ J.group) : I J ≤ (I J).comap (pull f) := by
  intro b hb
  exact (DFunLike.congr_fun (aug_pull f) b).trans hb
/-- The cotangent action is contravariant for compositions. -/
def diff (f : J.group ⟶ J.group) : Module.End ℚ (V J) :=
  Ideal.mapCotangent _ _ (pull f) (preserves f)
@[simp] theorem diff_apply (f : J.group ⟶ J.group) (b : I J) :
    diff f ((I J).toCotangent b) = (I J).toCotangent ⟨pull f b, preserves f b.2⟩ := rfl
theorem diff_id : diff (𝟙 J.group) = 1 := by
  ext v
  obtain ⟨z, rfl⟩ := (I J).toCotangent_surjective v
  simp only [diff_apply, pull_id]
  rfl
theorem diff_comp (f g : J.group ⟶ J.group) : diff (f ≫ g) = diff f * diff g := by
  ext v
  obtain ⟨z, rfl⟩ := (I J).toCotangent_surjective v
  simp only [mul_apply_eq_comp, diff_apply, pull_comp]
  rfl
end
end Submission.Lib.HeckeCotangent.OriginGerm
