import Mathlib.RingTheory.PowerSeries.WeierstrassPreparation
import Mathlib.RingTheory.IntegralClosure.GoingDown
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.AdicCompletion.Completeness
namespace Submission.Obl.Mazur__hecke_field_factor_rational_point_height.WeierstrassPrime
open Polynomial IsLocalRing
open scoped PowerSeries Polynomial
noncomputable section
variable {A : Type*} [CommRing A] [IsDomain A] [IsLocalRing A]
omit [IsDomain A] in
private theorem factor_degree_zero {p q : A[X]} (hp : p.IsDistinguishedAt (maximalIdeal A))
    (hq : q.Monic) (hqp : q ∣ p) (h : IsUnit (q : A⟦X⟧)) : q.natDegree = 0 := by
  by_contra hn
  have hm := Polynomial.coeff_mem_radical_span_coeff_of_dvd p q hp.monic hq hqp 0 (Ne.symm hn)
  have hle : Ideal.span {p.coeff i | i < p.natDegree} ≤ maximalIdeal A :=
    Ideal.span_le.mpr fun _ ⟨i,hi,he⟩ ↦ he ▸ hp.mem hi
  have h' : q.coeff 0 ∈ maximalIdeal A := ((inferInstance : (maximalIdeal A).IsPrime).isRadical.radical_le_iff.mpr hle) hm
  have hu : IsUnit (q.coeff 0) := PowerSeries.isUnit_iff_constantCoeff.mp h
  exact h' hu
theorem prime_of_regular [UniqueFactorizationMonoid A] [IsAdicComplete (maximalIdeal A) A]
    {f : A⟦X⟧} (hf : Irreducible f) (hreg : f.map (residue A) ≠ 0) : Prime f := by
  obtain ⟨p,u,H⟩ := PowerSeries.exists_isWeierstrassFactorization hreg
  have hp : Irreducible p := by
    apply H.isDistinguishedAt.monic.irreducible_iff_natDegree.mpr
    constructor
    · rintro hp
      exact hf.not_isUnit (by simpa only [H.eq_mul,hp,Polynomial.coe_one,one_mul] using H.isUnit)
    · intro a b ha hb h
      have hab : f = (a : A⟦X⟧) * ((b : A⟦X⟧) * u) := by
        rw [H.eq_mul,← h,Polynomial.coe_mul,mul_assoc]
      obtain h₁ | h₂ := hf.isUnit_or_isUnit hab
      · exact Or.inl (factor_degree_zero H.isDistinguishedAt ha (Dvd.intro b h) h₁)
      · exact Or.inr (factor_degree_zero H.isDistinguishedAt hb (h ▸ dvd_mul_left _ _) (isUnit_of_mul_isUnit_left h₂))
  have : (Ideal.span {p}).IsPrime := Ideal.isPrime_span_singleton_of_prime hp.prime
  have : IsDomain (A⟦X⟧ ⧸ Ideal.span {f}) := H.algEquivQuotient.symm.toRingEquiv.isDomain
  exact (Ideal.span_singleton_prime hf.ne_zero).mp ((Ideal.Quotient.isDomain_iff_prime _).mp this)
end
end Submission.Obl.Mazur__hecke_field_factor_rational_point_height.WeierstrassPrime
