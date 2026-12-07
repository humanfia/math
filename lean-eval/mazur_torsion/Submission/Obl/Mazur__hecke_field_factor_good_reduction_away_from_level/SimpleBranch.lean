import Submission.Obl.Mazur__x0_section_reducing_to_infinity.Normalization
namespace Submission.Obl.Mazur__hecke_field_factor_good_reduction_away_from_level
open Algebra Polynomial
open scoped nonZeroDivisors
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {A K F : Type*} [CommRing A] [IsDomain A] [IsIntegrallyClosed A]
variable [Field K] [Algebra A K] [IsFractionRing A K]
variable [Field F] [Algebra A F] [Algebra K F] [IsScalarTower A K F]
variable [FiniteDimensional K F] [Algebra.IsSeparable K F]
/-- Inverting the derivative identifies the full normalization with the standard
étale algebra for the minimal polynomial. A simple root of any monic relation
at the chosen point suffices. -/
theorem smoothAt_normal_primitive [Algebra.FinitePresentation A (integralClosure A F)]
    (z : integralClosure A F) (hgen : Algebra.adjoin K {z.val} = ⊤)
    (P : Ideal (integralClosure A F)) [P.IsPrime] (f : A[X])
    (hf : aeval z f = 0) (hu : aeval z f.derivative ∉ P) : Algebra.IsSmoothAt A P := by
  let B := integralClosure A F
  let Q := minpoly A z.val
  let d := aeval z Q.derivative
  let L := Localization.Away d
  have : Module.IsTorsionFree A F := Module.isTorsionFree_iff_algebraMap_injective.mpr (by
    rw [IsScalarTower.algebraMap_eq A K F]
    exact (algebraMap K F).injective.comp (IsFractionRing.injective A K))
  have hq : aeval z Q = 0 := Subtype.ext <|
    (aeval_algHom_apply B.val z Q).symm.trans (minpoly.aeval A z.val)
  have hzf : aeval z.val f = 0 := (aeval_algHom_apply B.val z f).trans
    ((congrArg B.val hf).trans B.val.map_zero)
  obtain ⟨H,hH⟩ := minpoly.isIntegrallyClosed_dvd z.property hzf
  have hd : d ∉ P := by
    intro h
    apply hu
    rw [hH,derivative_mul,map_add,map_mul,map_mul,hq,zero_mul,add_zero]
    exact P.mul_mem_right _ h
  let H : StandardEtalePair A := ⟨Q,minpoly.monic z.property,Q.derivative,1,0,1,by simp⟩
  let T := AdjoinRoot Q
  let δ := AdjoinRoot.mk Q Q.derivative
  let e := minpoly.equivAdjoin z.property
  have hle : Algebra.adjoin A {z.val} ≤ B := Algebra.adjoin_le (Set.singleton_subset_iff.mpr z.property)
  let i : T →ₐ[A] B := (Subalgebra.inclusion hle).comp e.toAlgHom
  have hi (g : A[X]) : i (AdjoinRoot.mk Q g) = aeval z g := by
    apply Subtype.ext
    change ((AdjoinRoot.Minpoly.toAdjoin A z.val (AdjoinRoot.mk Q g)).val) = _
    simp only [Q, AdjoinRoot.Minpoly.coe_toAdjoin, AdjoinRoot.liftAlgHom_mk]
    let z₀ : Algebra.adjoin A {z.val} := ⟨_, Algebra.self_mem_adjoin_singleton A _⟩
    change (aeval z₀ g).val = (aeval z g).val
    exact (aeval_algHom_apply (Algebra.adjoin A {z.val}).val z₀ g).symm.trans (aeval_algHom_apply B.val z g)
  have hδ : i δ = d := hi _
  let v : T →ₐ[A] L := (IsScalarTower.toAlgHom A B L).comp i
  let := v.toRingHom.toAlgebra
  have : IsScalarTower A T L := IsScalarTower.of_algebraMap_eq fun x ↦ (v.commutes x).symm
  have hv : algebraMap T L δ = algebraMap B L d := congrArg (algebraMap B L) hδ
  have : IsLocalization.Away δ L := by
    apply IsLocalization.Away.mk
    · rw [hv]; exact IsLocalization.Away.algebraMap_isUnit d
    · intro x
      obtain ⟨n,b,hb⟩ := IsLocalization.Away.surj d x
      have hb' := Submission.Obl.Mazur__x0_section_reducing_to_infinity.derivative_mul_mem_adjoin
        hgen z.property b.property
      have hmul : (d * b).val ∈ Algebra.adjoin A {z.val} := by
        change (B.val (aeval z Q.derivative)) * b.val ∈ _
        rw [← aeval_algHom_apply]
        exact hb'
      use n+1, e.symm ⟨_,hmul⟩
      rw [hv,pow_succ,← mul_assoc,hb,← map_mul,mul_comm b]
      exact congrArg (algebraMap B L) (Subtype.ext
        (congrArg Subtype.val (e.apply_symm_apply ⟨_,hmul⟩)).symm)
    · intro a b h
      have hinj := IsLocalization.injective L (Submonoid.powers_le.mpr
        (mem_nonZeroDivisors_iff_ne_zero.mpr (show d ≠ 0 from fun e ↦ hd (e ▸ P.zero_mem))))
      obtain rfl := e.injective (Subalgebra.inclusion_injective hle (hinj h))
      exact ⟨0,rfl⟩
  have hL : Algebra.Etale A L := Algebra.Etale.of_equiv <| H.equivAwayAdjoinRoot.trans
    ((IsLocalization.algEquiv (.powers δ) (Localization.Away δ) L).restrictScalars A)
  exact Algebra.basicOpen_subset_smoothLocus_iff.mpr (inferInstanceAs (Algebra.FormallySmooth A L))
    (show (⟨P, inferInstance⟩ : PrimeSpectrum B) ∈ PrimeSpectrum.basicOpen d from hd)
end
end Submission.Obl.Mazur__hecke_field_factor_good_reduction_away_from_level
