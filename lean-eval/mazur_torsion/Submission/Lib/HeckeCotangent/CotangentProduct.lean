import Submission.Lib.HeckeCotangent.OriginGerm
import Submission.Lib.HeckeCuspDisk.JetProduct
namespace Submission.Lib.HeckeCotangent.OriginGerm
open CategoryTheory AlgebraicGeometry MonObj IsLocalRing
open Submission.Lib.PointedAlbanese Submission.Lib.PrimeEisensteinQuotient Submission.Lib.HeckeCuspDisk
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {J : AbelianScheme baseQ}
private abbrev D := dualTest (RingHom.id ℚ)
private def germPoint (s : stalk J →+* DualNumber ℚ) : D ⟶ J.group.X :=
  Over.homMk (Spec.map (CommRingCat.ofHom s) ≫ inclusion J) (by
    rw [Category.assoc]
    change _ ≫ (inclusion J ≫ J.group.X.hom) = Spec.map _
    rw [← Spec.map_preimage (inclusion J ≫ J.group.X.hom), ← Spec.map_comp, Spec.map_inj]
    exact CommRingCat.hom_ext (Subsingleton.elim _ _))
private theorem at_identity (l : V J →ₗ[ℚ] ℚ) :
    directionMap (RingHom.id ℚ) (0 : ℚ →ₗ[ℚ] ℚ) ≫ germPoint (AugmentedCotangent.jet (aug J) l) = 1 := by
  let s := AugmentedCotangent.jet (aug J) l
  let z := (TrivSqZeroExt.map (0 : ℚ →ₗ[ℚ] ℚ)).toRingHom
  let e := TrivSqZeroExt.inlHom ℚ ℚ
  have he : z.comp s = e.comp (aug J).toRingHom := by
    apply RingHom.ext
    intro b
    apply TrivSqZeroExt.ext
    · simp [z,s,e]
    · simp [z,s,e]
  apply Over.OverMorphism.ext
  change Spec.map (CommRingCat.ofHom z) ≫ Spec.map (CommRingCat.ofHom s) ≫ inclusion J =
    Spec.map (CommRingCat.ofHom (e.comp (RingHom.id ℚ))) ≫ η[J.group.X].left
  rw [← Category.assoc, ← Spec.map_comp]
  change Spec.map (CommRingCat.ofHom (z.comp s)) ≫ inclusion J = _
  rw [he]
  change Spec.map (CommRingCat.ofHom (aug J).toRingHom ≫ CommRingCat.ofHom e) ≫ inclusion J = _
  rw [Spec.map_comp, Category.assoc, spec_aug]
  rfl
private theorem spec_jet_comp (s : stalk J →+* DualNumber ℚ) (f : J.group ⟶ J.group) :
    Spec.map (CommRingCat.ofHom (s.comp (pull f).toRingHom)) ≫ inclusion J =
      (germPoint s ≫ f.hom.hom).left := by
  change Spec.map (CommRingCat.ofHom (pull f).toRingHom ≫ CommRingCat.ofHom s) ≫ _ =
    (Spec.map _ ≫ inclusion J) ≫ f.hom.hom.left
  rw [Spec.map_comp, Category.assoc, spec_pull, Category.assoc]
private theorem jet_mul (f g : J.group ⟶ J.group) (l : V J →ₗ[ℚ] ℚ) (b : I J) :
    letI := J.commutative
    l (diff (f*g) ((I J).toCotangent b)) =
      l (diff f ((I J).toCotangent b)) + l (diff g ((I J).toCotangent b)) := by
  let := J.commutative
  let s := AugmentedCotangent.jet (aug J) l
  let h : Fin 2 → (J.group ⟶ J.group) := ![f, g]
  let P (i : Fin 2) := germPoint s ≫ (h i).hom.hom
  have h0 (i : Fin 2) : directionMap (RingHom.id ℚ) (0 : ℚ →ₗ[ℚ] ℚ) ≫ P i = 1 := by
    change _ ≫ germPoint s ≫ _ = _
    rw [← Category.assoc, at_identity, one_comp]
  have hp : ∏ i, P i = germPoint s ≫ (f*g).hom.hom := by
    rw [Fin.prod_univ_two]
    exact (comp_mul (germPoint s) f.hom.hom g.hom.hom).symm
  have res := snd_product (RingHom.id ℚ) J.group.X (point J) P h0
    (fun i ↦ s.comp (pull (h i)).toRingHom) (fun i ↦ spec_jet_comp s (h i))
    (s.comp (pull (f*g)).toRingHom) (by rw [hp]; exact spec_jet_comp s _) b.val
  rw [Fin.sum_univ_two] at res
  have eval (u : J.group ⟶ J.group) :
      (s.comp (pull u).toRingHom b).snd = l (diff u ((I J).toCotangent b)) :=
    AugmentedCotangent.snd_jet (aug J) l ⟨pull u b, preserves u b.2⟩
  exact (eval (f*g)).symm.trans (res.trans (congrArg₂ (· + ·) (eval f) (eval g)))
theorem diff_mul (f g : J.group ⟶ J.group) :
    letI := J.commutative
    diff (f*g) = diff f + diff g := by
  let := J.commutative
  ext v
  obtain ⟨b, rfl⟩ := (I J).toCotangent_surjective v
  by_contra h
  obtain ⟨l, hl⟩ := Module.Projective.exists_dual_ne_zero ℚ (sub_ne_zero.mpr h)
  apply hl
  rw [map_sub, LinearMap.add_apply, map_add, jet_mul, sub_self]
theorem diff_one : letI := J.commutative
    (diff (1 : J.group ⟶ J.group)) = 0 := by
  let := J.commutative
  have h := diff_mul (1 : J.group ⟶ J.group) 1
  rw [_root_.one_mul] at h
  exact (add_eq_left.mp h.symm)
end
end Submission.Lib.HeckeCotangent.OriginGerm
