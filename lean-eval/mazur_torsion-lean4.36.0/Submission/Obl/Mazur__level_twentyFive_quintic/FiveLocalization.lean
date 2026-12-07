import Submission.Obl.Mazur__level_twentyFive_quintic.EllipticModel
namespace Submission.Obl.Mazur__level_twentyFive_quintic.Cyclo
open Ideal
noncomputable section
local instance fiveLocalizationPrimeFive : Fact (Nat.Prime 5) := ⟨by decide⟩
abbrev fiveIdeal : Ideal O := RingHom.ker red
scoped instance localFivePrime : fiveIdeal.IsPrime := RingHom.ker_isPrime red
abbrev LocalFive := Localization.AtPrime fiveIdeal
def intoLocal : O →+* LocalFive := algebraMap O LocalFive
def intoK : LocalFive →+* K :=
  IsLocalization.lift (M := fiveIdeal.primeCompl) (g := algebraMap O K) fun d =>
    isUnit_iff_ne_zero.mpr <| fun h =>
      d.2 (show (d:O) ∈ fiveIdeal by
        rw [show (d:O) = 0 from Subtype.ext h]
        exact Ideal.zero_mem _)
theorem intoK_inj : Function.Injective intoK := by
  rw [intoK,IsLocalization.lift_injective_iff]
  intro x y
  rw [(IsLocalization.injective LocalFive fiveIdeal.primeCompl_le_nonZeroDivisors).eq_iff]
  exact Subtype.coe_injective.eq_iff.symm
@[simp] theorem intoK_local (a : O) : intoK (intoLocal a) = (a:K) :=
  IsLocalization.lift_eq ..
def localRed : LocalFive →+* ZMod 5 :=
  IsLocalization.lift (M := fiveIdeal.primeCompl) (g := red) fun d => isUnit_iff_ne_zero.mpr (show red (d:O) ≠ 0 from d.2)
@[simp] theorem localRed_local (a : O) : localRed (intoLocal a)=red a := IsLocalization.lift_eq ..
theorem local_five_mem : (5:LocalFive) ∈ IsLocalRing.maximalIdeal LocalFive := by
  rw [← map_ofNat intoLocal 5]
  apply (IsLocalization.AtPrime.to_map_mem_maximal_iff LocalFive fiveIdeal _).mpr
  change red 5=0
  rw [map_ofNat]
  decide
theorem local_one_add (a : LocalFive) : IsUnit (1+5*a) := by
  have hn : -(5*a) ∈ IsLocalRing.maximalIdeal LocalFive :=
    (IsLocalRing.maximalIdeal LocalFive).neg_mem <| Ideal.mul_mem_right _ _ local_five_mem
  simpa using IsLocalRing.isUnit_one_sub_self_of_mem_nonunits _ hn
theorem local_int_unit (n : ℤ) (hn : ¬5 ∣ n) : IsUnit (n:LocalFive) := by
  rw [← map_intCast intoLocal n]
  apply (IsLocalization.AtPrime.isUnit_to_map_iff LocalFive fiveIdeal _).mpr
  change red (n:O) ≠ 0
  rw [map_intCast]
  exact fun h => hn ((ZMod.intCast_zmod_eq_zero_iff_dvd n 5).mp h)
theorem local_nat_unit (n : ℕ) (hn : ¬5 ∣ n) : IsUnit (n:LocalFive) := by
  have h : ¬(5:ℤ) ∣ (n:ℤ) := by exact_mod_cast hn
  simpa using local_int_unit _ h
def lambdaLocal := intoLocal lam
theorem lambda_nonunit : ¬IsUnit lambdaLocal := fun h => by
  have := (h.map localRed).ne_zero
  simpa [lambdaLocal,lam,red_t] using this
theorem lambda_nonzero : lambdaLocal ≠ 0 := fun h => by
  apply lam_ne
  apply Subtype.ext
  change (lam:K) = (0:K)
  simpa only [lambdaLocal,intoK_local,map_zero,ZeroMemClass.coe_zero] using congrArg intoK h
theorem five_ramification : lambdaLocal^4 ∣ (5:LocalFive) := by
  have e : (5:O)=(1-t)^4*((1+t)*(1+t+t^2)*(1+t+t^2+t^3)) := by
    linear_combination (4-3*t-t^3+2*t^5-t^6)*rel
  refine ⟨intoLocal ((1+t)*(1+t+t^2)*(1+t+t^2+t^3)),?_⟩
  simpa only [lambdaLocal,lam,map_sub,map_one,map_pow,map_mul,map_ofNat] using congrArg intoLocal e
theorem rational_avoids_direction (z : ℚ) (v : LocalFive) :
    (z:K) ≠ intoK (1-lambdaLocal^3+5*v) := by
  intro h
  have hq : (z.num:LocalFive) = (z.den:LocalFive)*(1-lambdaLocal^3+5*v) := by
    apply intoK_inj
    rw [map_intCast,map_mul,map_natCast,← h]
    exact_mod_cast (show (z.num:ℚ)=(z.den:ℚ)*z by
      have he := (div_eq_iff (show (z.den:ℚ)≠0 by exact_mod_cast z.den_nz)).mp (Rat.num_div_den z)
      simpa [mul_comm] using he)
  have hr := congrArg localRed hq
  have hlr : localRed lambdaLocal=0 := by simp [lambdaLocal,lam,red_t]
  simp only [map_intCast,map_natCast,map_mul,map_add,map_sub,map_one,map_pow,map_ofNat,hlr] at hr
  rw [show (5:ZMod 5)=0 by decide] at hr
  simp at hr
  have hdiff : (5:ℤ) ∣ z.num - (z.den:ℤ) := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp (by
    push_cast
    exact sub_eq_zero.mpr hr)
  have hd : ¬5 ∣ z.den := by
    intro hd
    have hdi : (5:ℤ) ∣ (z.den:ℤ) := by exact_mod_cast hd
    have hnum := (dvd_sub_left hdi).mp hdiff
    exact (show ¬ IsUnit (5:ℤ) by decide) (z.isCoprime_num_den.isUnit_of_dvd' hnum hdi)
  obtain ⟨j,hj⟩ := hdiff
  obtain ⟨w,hw⟩ := five_ramification
  obtain ⟨c,hc⟩ := (show (z.den:LocalFive) ∣ 1 from (local_nat_unit _ hd).dvd)
  have hJ : (z.num:LocalFive)-(z.den:LocalFive)=5*(j:LocalFive) := by
    simpa only [Int.cast_sub,Int.cast_natCast,Int.cast_mul,Int.cast_ofNat] using congrArg (fun (j:ℤ) => (j:LocalFive)) hj
  have he : (z.den:LocalFive)*lambdaLocal^3 = 5*((z.den:LocalFive)*v-j) := by
    linear_combination hq-hJ
  have H : lambdaLocal^3*1=lambdaLocal^3*(lambdaLocal*(w*((z.den:LocalFive)*v-j)*c)) := by
    rw [hw] at he
    linear_combination c*he+lambdaLocal^3*hc
  exact lambda_nonunit (IsUnit.of_mul_eq_one _ (mul_left_cancel₀ (pow_ne_zero _ lambda_nonzero) H).symm)
end
end Submission.Obl.Mazur__level_twentyFive_quintic.Cyclo
