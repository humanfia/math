-- Adapted from o087/x0188, IsogenyPower and IsogenyGoodModel (25a20dc).
import Submission.Lib.EtaleGroupPower
import Submission.Lib.AbelianRigidity
import Submission.Obl.Mazur__abelian_quotient_good_reduction_at_five.PowerSection
namespace Submission.Obl.Mazur__isogeny_chain_of_geometric_kernel_flag.Isogeny
open AlgebraicGeometry CategoryTheory Limits MonObj GrpObj
open Submission.Lib.PointedAlbanese
open scoped CategoryTheory.Obj
universe u
noncomputable section
variable {K : Type u} [Field K]
variable (A B C : AbelianScheme (Spec (.of K)))
/-- A pointed map from an abelian variety into a finite fiber over the
identity is constant. -/
private theorem trivial_of_finite_fiber (h : B.group.X ⟶ C.group.X) [AlgebraicGeometry.IsFinite h.left]
    (d : A.group.X ⟶ B.group.X)
    (hpoint : (1 : Over.mk (𝟙 (Spec (.of K))) ⟶ A.group.X) ≫ d = 1)
    (hker : d ≫ h = 1) : d = 1 := by
  let o : Over.mk (𝟙 (Spec (.of K))) ⟶ A.group.X := 1
  let c : Over.mk (𝟙 (Spec (.of K))) ⟶ C.group.X := 1
  let p : A.group.X ⟶ Over.mk (𝟙 (Spec (.of K))) := Over.homMk A.group.X.hom
  let t := pullback.lift d.left A.group.X.hom
    (congrArg Over.Hom.left (hker.trans (comp_one p).symm) : d.left ≫ h.left = A.group.X.hom ≫ c.left)
  have := A.proper
  have := Submission.Lib.AbelianRigidity.geometricallyIntegral_abelianScheme A
  have := GeometricallyIntegral.isIntegral_of_subsingleton A.group.X.hom
  have : IsAffine (Over.mk (𝟙 (Spec (.of K)))).left := inferInstanceAs (IsAffine (Spec (.of K)))
  have := isAffine_of_isAffineHom (pullback.snd h.left c.left)
  have H := Submission.Lib.AbelianRigidity.affine_map_eq_of_section K A.group.X.hom o.left o.w t
  have e : d = p ≫ o ≫ d := by
    apply Over.OverMorphism.ext
    have e₀ := congrArg (· ≫ pullback.fst h.left c.left) H
    have ht : t ≫ pullback.fst h.left c.left = d.left := pullback.lift_fst ..
    change d.left = A.group.X.hom ≫ o.left ≫ d.left
    simpa only [Category.assoc, ht] using e₀
  exact e.trans ((congrArg (p ≫ ·) hpoint).trans (comp_one p))
/-- Postcomposition by a finite group homomorphism is injective on
homomorphisms from an abelian variety. -/
theorem cancel_finite_hom (h : B.group ⟶ C.group) [AlgebraicGeometry.IsFinite h.hom.hom.left]
    (f g : A.group.X ⟶ B.group.X) [IsMonHom f] [IsMonHom g]
    (e : f ≫ h.hom.hom = g ≫ h.hom.hom) : f = g := by
  apply div_eq_one.mp
  apply trivial_of_finite_fiber A B C h.hom.hom
  · rw [GrpObj.comp_div, one_comp, one_comp, div_self']
  · rw [GrpObj.div_comp, e, div_self']
/-- A finite surjection of abelian varieties in characteristic zero has a
homomorphism back whose two composites are multiplication by the same
positive integer. -/
theorem two_sided_power_section [CharZero K] (q : A.group ⟶ B.group)
    [Surjective q.hom.hom.left] [AlgebraicGeometry.IsFinite q.hom.hom.left] :
    ∃ m : ℕ, 0 < m ∧ ∃ s : B.group ⟶ A.group,
      s.hom.hom ≫ q.hom.hom = (𝟙 B.group.X : B.group.X ⟶ B.group.X)^m ∧
      q.hom.hom ≫ s.hom.hom = (𝟙 A.group.X : A.group.X ⟶ A.group.X)^m := by
  have := A.commutative
  obtain ⟨m, hm, s, hs⟩ := Mazur__abelian_quotient_good_reduction_at_five.positive_power_section A B q
  have : IsMonHom ((𝟙 A.group.X : A.group.X ⟶ A.group.X)^m) :=
    Submission.Lib.AbelianRigidity.isMonHom_of_pointed_abelianScheme _ (by
      rw [comp_pow, Category.comp_id, MonObj.one_eq_one A.group.X, one_pow])
  refine ⟨m, hm, s, hs, cancel_finite_hom A A B q _ _ ?_⟩
  rw [Category.assoc, hs, comp_pow, pow_comp, Category.comp_id, Category.id_comp]
section
variable [CharZero K] (h : A.group ⟶ B.group) [AlgebraicGeometry.IsFinite h.hom.hom.left] [Surjective h.hom.hom.left]
/-- A finite isogeny in characteristic zero is étale. Both composites
with a return isogeny are étale power maps. -/
theorem etale_isogeny : Etale h.hom.hom.left := by
  have := A.smooth
  have := B.smooth
  have := A.commutative
  have := B.commutative
  obtain ⟨n, hn, s, hs, ht⟩ := two_sided_power_section A B h
  have etA := Submission.Lib.EtaleGroupPower.etale_power_of_invertible A.group.X n
    (Nat.cast_ne_zero.mpr hn.ne' : (n : K) ≠ 0)
  have etB := Submission.Lib.EtaleGroupPower.etale_power_of_invertible B.group.X n
    (Nat.cast_ne_zero.mpr hn.ne' : (n : K) ≠ 0)
  have : Etale (h.hom.hom.left ≫ s.hom.hom.left) := by
    change Etale (h.hom.hom ≫ s.hom.hom).left
    rwa [ht]
  have : Etale (s.hom.hom.left ≫ h.hom.hom.left) := by
    change Etale (s.hom.hom ≫ h.hom.hom).left
    rwa [hs]
  have : FormallyUnramified s.hom.hom.left := FormallyUnramified.of_comp s.hom.hom.left h.hom.hom.left
  have : LocallyOfFiniteType (s.hom.hom.left ≫ A.group.X.hom) := s.hom.hom.w.symm ▸ inferInstance
  have := locallyOfFiniteType_of_comp s.hom.hom.left A.group.X.hom
  exact Etale.of_comp h.hom.hom.left s.hom.hom.left
end
end
end Submission.Obl.Mazur__isogeny_chain_of_geometric_kernel_flag.Isogeny
