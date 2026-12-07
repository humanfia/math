/-
Copyright (c) 2026 The FLT Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib
import LeanPool.Odlyzko.DedekindZeta.Coefficients
import LeanPool.Odlyzko.DedekindZeta.FiniteFiberSeries
import LeanPool.Odlyzko.DedekindZeta.IdealPrimeFactorization
import LeanPool.Odlyzko.DedekindZeta.PrimeIdealFactor
/-! Ideal series for the Dedekind zeta function. Adapted from LeanPool.Odlyzko,
  whose modules are unavailable in the pinned build. -/
noncomputable section
open Filter Ideal Set Topology
namespace Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.ResidualFlag
open NumberField NumberField.Odlyzko
variable (K : Type*) [Field K] [NumberField K]
private theorem count_eq (n : ℕ) : idealNormCount K n = Nat.card {I : Ideal (𝓞 K) // absNorm I = n} := rfl
theorem tendsto_sum_idealNormCount_div :
    Tendsto
      (fun n : ℕ ↦ (∑ k ∈ Finset.Icc 1 n, (idealNormCount K k : ℝ)) / n)
      atTop (𝓝 (NumberField.dedekindZeta_residue K)) := by
  rw [NumberField.dedekindZeta_residue_def]
  refine ((Ideal.tendsto_norm_le_div_atTop₀ K).comp
    tendsto_natCast_atTop_atTop).congr fun n ↦ ?_
  simp -congrConsts only [Function.comp_apply, Nat.cast_le, ← Nat.cast_sum]
  congr 1
  simp -congrConsts only [count_eq]
  norm_cast
  rw [← add_left_inj 1, ← Ideal.card_norm_le_eq_card_norm_le_add_one,
    show Finset.Icc 1 n = Finset.Ioc 0 n from Finset.Icc_succ_left_eq_Ioc _ _,
    show 1 = Nat.card {I : Ideal (𝓞 K) // absNorm I = 0} by
      simp -congrConsts [Ideal.absNorm_eq_zero_iff],
    Finset.sum_Ioc_add_eq_sum_Icc n.zero_le,
    ← Finset.card_preimage_eq_sum_card_image_eq
      (fun k _ ↦ Ring.HasFiniteQuotients.finite_absNorm_eq k)]
  simp -congrConsts [Set.coe_eq_subtype]
theorem lSeriesSummable_idealNormCount {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n ↦ (idealNormCount K n : ℂ)) s := by
  refine LSeriesSummable_of_sum_norm_bigO_and_nonneg ?_
    (fun n ↦ Nat.cast_nonneg _) zero_le_one hs
  exact Asymptotics.isBigO_atTop_natCast_rpow_of_tendsto_div_rpow
    (by simpa -congrConsts using tendsto_sum_idealNormCount_div K)
theorem hasSum_dedekindZeta {s : ℂ} (hs : 1 < s.re) :
    HasSum (LSeries.term (fun n ↦ (idealNormCount K n : ℂ)) s)
      (NumberField.dedekindZeta K s) := by
  rw [dedekindZeta_eq_LSeries_idealNormCount]
  exact (lSeriesSummable_idealNormCount K hs).LSeriesHasSum
end Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.ResidualFlag
noncomputable section
open Ideal IsDedekindDomain
namespace Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.ResidualFlag
open NumberField NumberField.Odlyzko
variable (K : Type*) [Field K] [NumberField K]
theorem summable_ideal_absNorm_rpow {σ : ℝ} (hσ : 1 < σ) :
    Summable (fun I : Ideal (𝓞 K) ↦ (absNorm I : ℝ) ^ (-σ)) := by
  let e := Equiv.sigmaFiberEquiv (absNorm : Ideal (𝓞 K) → ℕ)
  rw [← e.summable_iff]
  apply (summable_sigma_of_nonneg (fun x ↦
    Real.rpow_nonneg (Nat.cast_nonneg (absNorm (e x))) _)).2
  constructor
  · intro n
    let : Fintype {I : Ideal (𝓞 K) // absNorm I = n} :=
      (Ring.HasFiniteQuotients.finite_absNorm_eq n).fintype
    exact Summable.of_finite
  · have hseries :=
      (lSeriesSummable_idealNormCount K (s := (σ : ℂ)) (by simpa -congrConsts using hσ)).norm
    convert hseries using 1
    ext n
    simp -congrConsts only [e, Equiv.sigmaFiberEquiv_apply, LSeries.norm_term_eq]
    by_cases hn : n = 0 <;> simp -congrConsts only [hn, ↓reduceIte]
    · subst n
      have hzero :
          (fun y : {I : Ideal (𝓞 K) // absNorm I = 0} ↦
            (absNorm (y : Ideal (𝓞 K)) : ℝ) ^ (-σ)) = 0 := by
        funext y
        rw [y.2]
        simp -congrConsts [ne_of_gt (zero_lt_one.trans hσ)]
      rw [hzero]
      change (∑' _ : {I : Ideal (𝓞 K) // absNorm I = 0}, (0 : ℝ)) = 0
      simp -congrConsts
    · have hconst :
          (fun y : {I : Ideal (𝓞 K) // absNorm I = n} ↦
            (absNorm (y : Ideal (𝓞 K)) : ℝ) ^ (-σ)) =
            fun _ ↦ (n : ℝ) ^ (-σ) := by funext y; rw [y.property]
      rw [hconst, tsum_const]
      simp -congrConsts only [count_eq, nsmul_eq_mul, norm_natCast]
      rw [Real.rpow_neg (Nat.cast_nonneg n)]
      simp -congrConsts [div_eq_mul_inv]
theorem summable_primeIdealNorm_rpow {σ : ℝ} (hσ : 1 < σ) :
    Summable
      (fun P : HeightOneSpectrum (𝓞 K) ↦ (primeIdealNorm K P : ℝ) ^ (-σ)) := by
  change Summable
    ((fun I : Ideal (𝓞 K) ↦ (absNorm I : ℝ) ^ (-σ)) ∘
      HeightOneSpectrum.asIdeal)
  exact (summable_ideal_absNorm_rpow K hσ).comp_injective
    HeightOneSpectrum.asIdeal_injective
lemma norm_inverseNormPower_primeIdeal_lt_half
    (P : HeightOneSpectrum (𝓞 K)) {s : ℂ} (hs : 1 < s.re) :
    ‖inverseNormPower (primeIdealNorm K P) s‖ < 1 / 2 := by
  let q := P.asIdeal.absNorm
  change ‖inverseNormPower q s‖ < 1 / 2
  have hq : 1 < q := one_lt_primeIdealNorm K P
  rw [norm_inverseNormPower q (Nat.zero_lt_of_lt hq) s, Real.rpow_neg]
  · have hpow : (q : ℝ) < (q : ℝ) ^ s.re :=
      Real.self_lt_rpow_of_one_lt (by simp_all -congrConsts) hs
    have hinv : ((q : ℝ) ^ s.re)⁻¹ < (q : ℝ)⁻¹ :=
      (inv_lt_inv₀ (by positivity) (by positivity)).mpr hpow
    apply hinv.trans_le
    rw [one_div]
    apply inv_anti₀ (by norm_num : (0 : ℝ) < 2)
    exact_mod_cast (show 2 ≤ q from hq)
  · simp -congrConsts
end Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.ResidualFlag
noncomputable section
section
open Complex Nat
namespace Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.ResidualFlag
open NumberField NumberField.Odlyzko
variable (K : Type*) [Field K] [NumberField K]
/-- A dedekind zeta summand used in the Odlyzko-bound argument. -/
noncomputable def dedekindZetaSummand (s : ℂ) (n : ℕ) : ℂ :=
  LSeries.term (fun m ↦ (idealNormCount K m : ℂ)) s n
@[simp] lemma dedekindZetaSummand_zero (s : ℂ) :
    dedekindZetaSummand K s 0 = 0 := by
  simp -congrConsts [dedekindZetaSummand]
end Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.ResidualFlag
end
section
open Ideal IsDedekindDomain
namespace Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.ResidualFlag
open NumberField NumberField.Odlyzko
variable (K : Type*) [Field K] [NumberField K]
/-- An ideal inverse norm power used in the Odlyzko-bound argument. -/
noncomputable def idealInverseNormPower (s : ℂ) (I : Ideal (𝓞 K)) : ℂ :=
  if I = 0 then 0 else ((absNorm I : ℂ) ^ (-s))
lemma idealInverseNormPower_zero (s : ℂ) :
    idealInverseNormPower K s 0 = 0 := by
  simp -congrConsts [idealInverseNormPower]
lemma idealInverseNormPower_of_ne_zero (s : ℂ) {I : Ideal (𝓞 K)}
    (hI : I ≠ 0) :
    idealInverseNormPower K s I = ((absNorm I : ℂ) ^ (-s)) := by
  unfold idealInverseNormPower
  simp_all -congrConsts
theorem summable_norm_idealInverseNormPower {s : ℂ} (hs : 1 < s.re) :
    Summable (fun I : Ideal (𝓞 K) ↦ ‖idealInverseNormPower K s I‖) := by
  apply (summable_ideal_absNorm_rpow K hs).congr
  intro I
  by_cases hI : I = 0
  · subst I
    simp -congrConsts [idealInverseNormPower, ne_of_gt (zero_lt_one.trans hs)]
  · rw [idealInverseNormPower_of_ne_zero K s hI,
      show ((absNorm I : ℂ) ^ (-s)) =
        inverseNormPower (absNorm I) s by rfl,
      norm_inverseNormPower]
    exact Nat.pos_of_ne_zero (by
      simpa -congrConsts [Ideal.absNorm_eq_zero_iff] using hI)
theorem summable_idealInverseNormPower {s : ℂ} (hs : 1 < s.re) :
    Summable (idealInverseNormPower K s) :=
  (summable_norm_idealInverseNormPower K hs).of_norm
lemma hasSum_idealInverseNormPower_fiber (s : ℂ) (n : ℕ) :
    HasSum
      (fun I : {I : Ideal (𝓞 K) // absNorm I = n} ↦
        idealInverseNormPower K s I)
      (dedekindZetaSummand K s n) := by
  let : Fintype {I : Ideal (𝓞 K) // absNorm I = n} :=
    (Ring.HasFiniteQuotients.finite_absNorm_eq n).fintype
  have hf := hasSum_fintype
    (fun I : {I : Ideal (𝓞 K) // absNorm I = n} ↦
      idealInverseNormPower K s I)
  convert hf using 1
  by_cases hn : n = 0
  · subst n
    rw [dedekindZetaSummand_zero]
    symm
    apply Finset.sum_eq_zero
    intro I _
    rw [show (I : Ideal (𝓞 K)) = 0 from
      Ideal.absNorm_eq_zero_iff.mp I.2,
      idealInverseNormPower_zero]
  · simp -congrConsts only [dedekindZetaSummand, LSeries.term_of_ne_zero hn,
      count_eq]
    have hconst :
        (fun I : {I : Ideal (𝓞 K) // absNorm I = n} ↦
          idealInverseNormPower K s I) =
        fun _ ↦ inverseNormPower n s := by
      funext I
      rw [idealInverseNormPower_of_ne_zero K s]
      · rw [I.2]
        rfl
      · grind
    rw [hconst, Finset.sum_const, nsmul_eq_mul, inverseNormPower,
      Complex.cpow_neg, div_eq_mul_inv]
    simp -congrConsts
private lemma summable_idealInverseNormPower_fiber (s : ℂ) (n : ℕ) :
    Summable
      (fun I : {I : Ideal (𝓞 K) // absNorm I = n} ↦
        idealInverseNormPower K s I) := by
  let : Fintype {I : Ideal (𝓞 K) // absNorm I = n} :=
    (Ring.HasFiniteQuotients.finite_absNorm_eq n).fintype
  exact Summable.of_finite
theorem hasSum_idealInverseNormPower {s : ℂ} (hs : 1 < s.re) :
    HasSum (idealInverseNormPower K s) (NumberField.dedekindZeta K s) := by
  let e := Equiv.sigmaFiberEquiv (absNorm : Ideal (𝓞 K) → ℕ)
  apply e.hasSum_iff.mp
  have hsum :
      Summable (fun x : Σ n, {I : Ideal (𝓞 K) // absNorm I = n} ↦
        idealInverseNormPower K s x.2) :=
    (summable_idealInverseNormPower K hs).comp_injective e.injective
  have heq :
      (∑' x : Σ n, {I : Ideal (𝓞 K) // absNorm I = n},
        idealInverseNormPower K s x.2) =
        NumberField.dedekindZeta K s := by
    calc
      _ = ∑' n, ∑' I : {I : Ideal (𝓞 K) // absNorm I = n},
          idealInverseNormPower K s I :=
        tsum_sigma_of_summable
          (fun x : Σ n, {I : Ideal (𝓞 K) // absNorm I = n} ↦
            idealInverseNormPower K s x.2)
          (summable_idealInverseNormPower_fiber K s)
          hsum
      _ = ∑' n, dedekindZetaSummand K s n := by
        apply tsum_congr
        intro n
        exact (hasSum_idealInverseNormPower_fiber K s n).tsum_eq
      _ = NumberField.dedekindZeta K s :=
        (hasSum_dedekindZeta K hs).tsum_eq
  exact heq ▸ hsum.hasSum
theorem hasSum_nonzeroIdeal_inverseNormPower {s : ℂ} (hs : 1 < s.re) :
    HasSum
      (fun I : NonzeroIdeal K ↦
        ((absNorm (I : Ideal (𝓞 K)) : ℂ) ^ (-s)))
      (NumberField.dedekindZeta K s) := by
  have h := hasSum_idealInverseNormPower K hs
  let f := fun I : NonzeroIdeal K ↦
    ((absNorm (I : Ideal (𝓞 K)) : ℂ) ^ (-s))
  have hext :
      idealInverseNormPower K s =
        Function.extend (Subtype.val : NonzeroIdeal K → Ideal (𝓞 K)) f 0 := by
    funext I
    by_cases hI : I = 0
    · subst I
      rw [idealInverseNormPower_zero]
      simp -congrConsts
    · rw [idealInverseNormPower_of_ne_zero K s hI]
      let J : NonzeroIdeal K := ⟨I, hI⟩
      simpa -congrConsts [f, J] using
        (Subtype.val_injective.extend_apply f 0 J).symm
  rw [hext] at h
  exact (hasSum_extend_zero Subtype.val_injective).1 h
end Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.ResidualFlag
end
