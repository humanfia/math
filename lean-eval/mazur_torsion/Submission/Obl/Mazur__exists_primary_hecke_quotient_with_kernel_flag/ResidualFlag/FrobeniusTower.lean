import Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.ResidualFlag.FrobeniusDetection
namespace Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.ResidualFlag
open NumberField IsDedekindDomain
noncomputable section
variable (E : Type*) [Field E] [NumberField E] [IsGalois ℚ E]
variable (F : IntermediateField ℚ E) [Normal ℚ F]
omit [IsGalois ℚ E] in
theorem restrict_frob (Q : PrimeIdeal E) (g : Gal(E/ℚ)) (h : IsArithFrobAt ℤ g Q.asIdeal) :
    IsArithFrobAt ℤ (AlgEquiv.restrictNormalHom F g) (Q.asIdeal.under (𝓞 F)) := by
  intro x
  apply (Ideal.mem_under (𝓞 F) Q.asIdeal).mpr
  rw [map_sub,map_pow,Ideal.under_under]
  have e : algebraMap (𝓞 F) (𝓞 E) (MulSemiringAction.toAlgHom ℤ (𝓞 F) (AlgEquiv.restrictNormalHom F g) x) =
      MulSemiringAction.toAlgHom ℤ (𝓞 E) g (algebraMap (𝓞 F) (𝓞 E) x) :=
    RingOfIntegers.ext (g.restrictNormal_commutes F x.val)
  rw [e]
  exact h _
/-- At primes outside the discriminant, two arithmetic Frobenii in the same
number field at the same prime ideal are equal as field automorphisms. -/
theorem frob_unique_of_good (K : Type*) [Field K] [NumberField K] (P : PrimeIdeal K)
    (hbad : (rationalPrime K P).val ∉ (discr K).natAbs.primeFactors)
    {g h : Gal(K/ℚ)} (hg : IsArithFrobAt ℤ g P.asIdeal) (hh : IsArithFrobAt ℤ h P.asIdeal) :
    g = h := by
  let r := (rationalPrime K P).val
  have hp := (rationalPrime K P).property
  have hprim : Prime (r : ℤ) := Int.prime_iff_natAbs_prime.mpr hp
  have hd : ¬(r : ℤ) ∣ discr K := fun hd ↦ hbad (Nat.mem_primeFactors.mpr
    ⟨hp,Int.natAbs_dvd_natAbs.mpr hd,Int.natAbs_ne_zero.mpr (discr_ne_zero K)⟩)
  have hm : (r : 𝓞 K) ∈ P.asIdeal := by
    simpa only [map_natCast, r, rationalPrime] using (Ideal.mem_under ℤ P.asIdeal).mp (P.asIdeal.under ℤ).absNorm_mem
  let : Algebra.IsUnramifiedAt ℤ P.asIdeal := (not_dvd_discr_iff_forall_mem K (𝓞 K) hprim).mp hd
    P.asIdeal P.isPrime (by simpa using hm)
  have e := hg.eq_of_isUnramifiedAt hh P.asIdeal.primeCompl_le_nonZeroDivisors
  have ee : g.toRingHom = h.toRingHom := IsFractionRing.ringHom_ext (A := 𝓞 K) fun x ↦
    congrArg Subtype.val (DFunLike.congr_fun e x)
  exact AlgEquiv.ext fun x ↦ DFunLike.congr_fun ee x
/-- A good Frobenius on a normal subfield lifts at a prime above it without
changing the rational prime. -/
theorem lift_frob (P : PrimeIdeal F) (g : Gal(F/ℚ))
    (hgood : (rationalPrime F P).val ∉ (discr F).natAbs.primeFactors)
    (hg : IsArithFrobAt ℤ g P.asIdeal) :
    ∃ (Q : PrimeIdeal E) (τ : Gal(E/ℚ)), Q.under (𝓞 F) = P ∧
      rationalPrime E Q = rationalPrime F P ∧ AlgEquiv.restrictNormalHom F τ = g ∧ IsArithFrobAt ℤ τ Q.asIdeal := by
  obtain ⟨I,hm,hl⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 E) P.asIdeal
  let Q : PrimeIdeal E := ⟨I,hm.isPrime,Ideal.IsMaximal.ne_bot_of_isIntegral_int _⟩
  let τ := arithFrobAt ℤ Gal(E/ℚ) I
  have ht : IsArithFrobAt ℤ τ Q.asIdeal := IsArithFrobAt.arithFrobAt ℤ Gal(E/ℚ) I
  have hq : Q.under (𝓞 F) = P := HeightOneSpectrum.ext_iff.mpr hl.over.symm
  refine ⟨Q,τ,hq,Subtype.ext ?_,frob_unique_of_good F P hgood ?_ hg,ht⟩
  · change (I.under ℤ).absNorm = (P.asIdeal.under ℤ).absNorm
    rw [hl.over,Ideal.under_under]
  · rw [← hq]
    exact restrict_frob E F Q τ ht
end
end Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.ResidualFlag
