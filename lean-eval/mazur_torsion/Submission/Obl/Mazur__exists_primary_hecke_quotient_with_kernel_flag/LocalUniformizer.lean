import Mathlib.NumberTheory.NumberField.Discriminant.Different
import Mathlib.RingTheory.DedekindDomain.FiniteAdeleRing
namespace Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.LocalUniformizer
open NumberField IsDedekindDomain IsLocalRing
noncomputable section
variable (E : Type*) [Field E] [NumberField E]
abbrev localInteger (Q : HeightOneSpectrum (𝓞 E)) := Q.valuationSubringAtPrime E
abbrev below (Q : HeightOneSpectrum (𝓞 E)) := (Q.asIdeal.under ℤ).absNorm
/-- The only exceptional rational primes for the uniformizer calculation
are among the prime divisors of the absolute field discriminant. -/
theorem maximal_eq (Q : HeightOneSpectrum (𝓞 E)) (hgood : below E Q ∉ (discr E).natAbs.primeFactors) :
    maximalIdeal (localInteger E Q) = Ideal.span {(below E Q : localInteger E Q)} := by
  let P := Q.asIdeal.under ℤ
  let r := below E Q
  have hr : r.Prime := Nat.absNorm_under_prime Q.asIdeal
  have hd : ¬ (r:ℤ) ∣ discr E := fun h ↦ hgood (Nat.mem_primeFactors.mpr
    ⟨hr,Int.natAbs_dvd_natAbs.mpr h,Int.natAbs_ne_zero.mpr (discr_ne_zero E)⟩)
  have hs : Ideal.span {(r:ℤ)} = P := Int.ideal_span_absNorm_eq_self _
  have hlo : Q.asIdeal.LiesOver (Ideal.span {(r:ℤ)}) := hs ▸ Q.asIdeal.over_under
  have hrZ : Prime (r : ℤ) := Int.prime_iff_natAbs_prime.mpr hr
  have : Algebra.IsUnramifiedAt ℤ Q.asIdeal :=
    (not_dvd_discr_iff_forall_liesOver E (𝓞 E) hrZ).mp hd
      Q.asIdeal (inferInstanceAs Q.asIdeal.IsMaximal) hlo
  let L := Localization.AtPrime Q.asIdeal
  let R := localInteger E Q
  let := Localization.AtPrime.algebraOfLiesOver P Q.asIdeal
  have hL : maximalIdeal L = Ideal.span {(r:L)} := by
    rw [← Algebra.IsUnramifiedAt.map_eq ℤ P Q.asIdeal,← hs,Ideal.map_span,Set.image_singleton,map_natCast]
  let e := IsLocalization.algEquiv Q.asIdeal.primeCompl L R
  have h := congrArg (Ideal.map e.toRingEquiv.toRingHom) hL
  rw [map_maximalIdeal_of_surjective e.toRingEquiv.toRingHom e.surjective, Ideal.map_span, Set.image_singleton, map_natCast] at h
  exact h
end
end Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.LocalUniformizer
