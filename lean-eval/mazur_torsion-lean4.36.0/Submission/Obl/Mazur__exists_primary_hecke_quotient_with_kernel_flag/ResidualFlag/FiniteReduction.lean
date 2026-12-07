-- Adapted from: here:o035
import Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.ResidualFlag.DegreeOnePrimes
import Mathlib.RingTheory.DedekindDomain.FiniteAdeleRing
namespace Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.ResidualFlag
open NumberField IsDedekindDomain IsLocalRing
noncomputable section
variable (E : Type*) [Field E] [NumberField E]
/-- The actual valuation ring of the number field at the given prime. -/
abbrev localInteger (P : PrimeIdeal E) := HeightOneSpectrum.valuationSubringAtPrime E P
/-- On the localization of the integers, reduction intertwines arithmetic
Frobenius with the power map of the underlying rational prime. -/
theorem local_frobenius_reduction (P : PrimeIdeal E) (g : Gal(E/ℚ))
    (hg : IsArithFrobAt ℤ g P.asIdeal) (x y : localInteger E P) (hy : (y : E) = g (x : E)) :
    residue (localInteger E P) y = (residue (localInteger E P) x) ^ (rationalPrime E P).val := by
  let R := localInteger E P
  let r := (rationalPrime E P).val
  let π := (residue R).comp (algebraMap (𝓞 E) R)
  have hp (a : 𝓞 E) : π a = 0 ↔ a ∈ P.asIdeal := by
    change residue R (algebraMap (𝓞 E) R a) = 0 ↔ _
    rw [residue_eq_zero_iff]
    exact IsLocalization.AtPrime.to_map_mem_maximal_iff R P.asIdeal a
  have hF (a : 𝓞 E) : π (g • a) = (π a)^r := by
    rw [← sub_eq_zero,← map_pow,← map_sub,hp]
    have e : r = Nat.card (ℤ ⧸ P.asIdeal.under ℤ) := Ideal.absNorm_eq_natCard _
    rw [e]
    exact hg a
  obtain ⟨⟨a,b⟩,hx⟩ := IsLocalization.surj P.asIdeal.primeCompl x
  have hx' : (x : E) * (b.val : E) = (a : E) := congrArg Subtype.val hx
  have hy' : y * algebraMap (𝓞 E) R (g • b.val) = algebraMap (𝓞 E) R (g • a) := by
    apply Subtype.ext
    change (y : E) * g b.val.val = g a.val
    rw [hy,← map_mul,hx']
  have hxr : residue R x * π b.val = π a := by
    simpa -congrConsts only [π,RingHom.comp_apply,map_mul] using congrArg (residue R) hx
  have hyr : residue R y * π (g • b.val) = π (g • a) := by
    simpa -congrConsts only [π,RingHom.comp_apply,map_mul] using congrArg (residue R) hy'
  rw [hF,hF,← hxr,mul_pow] at hyr
  exact mul_right_cancel₀ (pow_ne_zero r (fun e ↦ b.property ((hp b.val).mp e))) hyr
end
end Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.ResidualFlag
