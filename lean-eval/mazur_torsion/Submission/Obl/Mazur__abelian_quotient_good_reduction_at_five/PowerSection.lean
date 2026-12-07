import Submission.Obl.Mazur__abelian_prime_torsion_simple_quotient.Extension
import Submission.Lib.AbelianQuotientPoints.TraceLift
import Submission.Lib.AbelianRigidity
namespace Submission.Obl.Mazur__abelian_quotient_good_reduction_at_five
open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj
open Submission.Lib.PointedAlbanese
open scoped CategoryTheory.Obj
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
/-- Taking the trace of a lift of the generic point gives a rational lift of a
positive power map. Weil extension and rigidity turn it into a homomorphism. -/
theorem positive_power_section {K : Type u} [Field K] [CharZero K]
    (A B : AbelianScheme (Spec (.of K))) (q : A.group ⟶ B.group)
    [Surjective q.hom.hom.left] :
    ∃ (n : ℕ), 0 < n ∧ ∃ s : B.group ⟶ A.group,
      s.hom.hom ≫ q.hom.hom = (𝟙 B.group.X : B.group.X ⟶ B.group.X)^n := by
  have := A.proper
  have := B.proper
  have := A.commutative
  have := B.commutative
  have := B.smooth
  have := Submission.Lib.AbelianRigidity.geometricallyIntegral_abelianScheme B
  have := GeometricallyIntegral.isIntegral_of_subsingleton B.group.X.hom
  have : LocallyOfFiniteType (q.hom.hom.left ≫ B.group.X.hom) := q.hom.hom.w.symm ▸ inferInstance
  have := locallyOfFiniteType_of_comp q.hom.hom.left B.group.X.hom
  let b := B.group.X.left.fromSpecStalk (genericPoint B.group.X.left)
  let t := b ≫ B.group.X.hom
  let β : Over.mk t ⟶ B.group.X := Over.homMk b
  have : CharZero B.group.X.left.functionField :=
    (RingHom.charZero_iff (Spec.preimage t).hom.injective).mp inferInstance
  obtain ⟨n, hn, a, ha⟩ := Submission.Lib.AbelianQuotientPoints.exists_pow_lift q.hom.hom t β
  let m := (𝟙 B.group.X : B.group.X ⟶ B.group.X)^n
  have hβ : β ^ n = β ≫ m := by simp [m, comp_pow]
  have over_q : a.left ≫ q.hom.hom.left = b ≫ m.left := congrArg Over.Hom.left (ha.trans hβ)
  let p := Scheme.PartialMap.ofFromSpecStalk m.left q.hom.hom.left a.left over_q
  have hp : p.hom ≫ q.hom.hom.left = p.domain.ι ≫ m.left :=
    Scheme.PartialMap.ofFromSpecStalk_comp _ _ _ _
  have : p.IsOver B.group.X.hom A.group.X.hom := ⟨by
    rw [← q.hom.hom.w, ← Category.assoc, hp, Category.assoc, m.w]⟩
  obtain ⟨f, hf⟩ := Submission.Obl.Mazur__abelian_prime_torsion_simple_quotient.extend_to_proper_group
    B.group.X A.group.X p
  have image : f ≫ q.hom.hom = m := by
    apply Over.OverMorphism.ext
    have := Opens.isDominant_ι p.dense_domain
    apply ext_of_isDominant_of_isSeparated B.group.X.hom ((f ≫ q.hom.hom).w.trans m.w.symm) p.domain.ι
    simpa only [Over.comp_left, ← Category.assoc, hf] using hp
  let c := toUnit B.group.X ≫ η[B.group.X] ≫ f
  let s := f / c
  have pointed : η[B.group.X] ≫ s = η[A.group.X] := by
    change η[B.group.X] ≫ (f / (toUnit _ ≫ η[B.group.X] ≫ f)) = η[A.group.X]
    rw [GrpObj.comp_div, comp_toUnit_assoc, toUnit_unit, Category.id_comp, div_self', one_eq_one]
  have hs := Submission.Lib.AbelianRigidity.isMonHom_of_pointed_abelianScheme s pointed
  refine ⟨n, hn, Grp.homMk' ⟨s⟩, ?_⟩
  change (f / c) ≫ q.hom.hom = m
  have zero : c ≫ q.hom.hom = 1 := by
    change (toUnit _ ≫ η[B.group.X] ≫ f) ≫ _ = _
    rw [Category.assoc, Category.assoc, image]
    simp only [m, comp_pow, Category.comp_id, one_eq_one, one_pow, comp_one]
  rw [GrpObj.div_comp, image, zero, div_one]
end
end Submission.Obl.Mazur__abelian_quotient_good_reduction_at_five
