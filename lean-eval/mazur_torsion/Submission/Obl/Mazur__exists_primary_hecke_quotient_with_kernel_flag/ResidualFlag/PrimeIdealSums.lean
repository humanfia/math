import Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.ResidualFlag.PrimeEulerProduct
namespace Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.ResidualFlag
open Filter NumberField NumberField.Odlyzko IsDedekindDomain
open scoped Topology
noncomputable section
variable (K : Type*) [Field K] [NumberField K]
abbrev PrimeIdeal := HeightOneSpectrum (𝓞 K)
def weight (P : PrimeIdeal K) (s : ℝ) : ℝ := (P.asIdeal.absNorm : ℝ) ^ (-s)
def primeSum (s : ℝ) : ℝ := ∑' P, weight K P s
lemma weight_nonneg (P : PrimeIdeal K) (s : ℝ) : 0 ≤ weight K P s :=
  Real.rpow_nonneg (Nat.cast_nonneg _) _
lemma summable_weight {s : ℝ} (hs : 1 < s) : Summable (fun P ↦ weight K P s) :=
  summable_primeIdealNorm_rpow K hs
private lemma weight_lt_half (P : PrimeIdeal K) {s : ℝ} (hs : 1 < s) :
    weight K P s < 1 / 2 := by
  have H := norm_inverseNormPower_primeIdeal_lt_half K P (s := (s : ℂ)) hs
  rwa [norm_inverseNormPower _ (Nat.zero_lt_of_lt (one_lt_primeIdealNorm K P))] at H
private lemma log_factor_bounds {u : ℝ} (hu : u < 1/2) :
    u ≤ Real.log (1-u)⁻¹ ∧ Real.log (1-u)⁻¹ ≤ u + 2*u^2 := by
  have h : 0 < 1 - u := by linarith
  constructor
  · rw [Real.log_inv]
    linarith [Real.log_le_sub_one_of_pos h]
  · apply (Real.log_le_sub_one_of_pos (inv_pos.mpr h)).trans
    rw [sub_le_iff_le_add, inv_le_iff_one_le_mul₀ h]
    nlinarith [mul_nonneg (sq_nonneg u) (show 0 ≤ 1-2*u by linarith)]
private lemma weight_sq_le (P : PrimeIdeal K) {s : ℝ} (hs : 1 < s) :
    (weight K P s)^2 ≤ weight K P 2 := by
  change ((P.asIdeal.absNorm : ℝ)^(-s))^2 ≤ (P.asIdeal.absNorm : ℝ)^(-(2:ℝ))
  rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (Nat.cast_nonneg _)]
  exact Real.rpow_le_rpow_of_exponent_le
    (Nat.one_le_cast.mpr (one_lt_primeIdealNorm K P).le) (by norm_num; linarith)
private lemma norm_factor (P : PrimeIdeal K) {s : ℝ} (hs : 1 < s) :
    ‖primeIdealFactor K P s‖ = (1 - weight K P s)⁻¹ := by
  have h : inverseNormPower (primeIdealNorm K P) s = (weight K P s : ℂ) := by
    simp -congrConsts [inverseNormPower, weight, primeIdealNorm, Complex.ofReal_cpow (Nat.cast_nonneg _)]
  have hw : 0 < 1 - weight K P s := by linarith [weight_lt_half K P hs]
  change ‖localFactor (primeIdealNorm K P) s‖ = _
  rw [localFactor, h, norm_inv, ← Complex.ofReal_one, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hw]
/-- Removing prime powers of degree at least two from the logarithm of the
Euler product costs a uniformly bounded amount for all real s greater than one. -/
theorem log_zeta_bounds {s : ℝ} (hs : 1 < s) :
    primeSum K s ≤ Real.log ‖dedekindZeta K s‖ ∧
    Real.log ‖dedekindZeta K s‖ ≤ primeSum K s + 2 * primeSum K 2 := by
  let f (P : PrimeIdeal K) := Real.log (1 - weight K P s)⁻¹
  have HL (P) := log_factor_bounds (weight_lt_half K P hs)
  have H (P) : f P ≤ weight K P s + 2 * weight K P 2 := by
    calc f P ≤ _ := (HL P).2
         _ ≤ _ := by gcongr; exact weight_sq_le K P hs
  have hsum := (summable_weight K hs).add ((summable_weight K (s := 2) (by norm_num)).mul_left 2)
  have hf : Summable f := hsum.of_nonneg_of_le (fun P ↦ (weight_nonneg K P s).trans (HL P).1) H
  have hp := (dedekindZeta_primeIdeal_eulerProduct_hasProd K (s := (s : ℂ)) hs).norm
  have he := Real.hasProd_of_hasSum_log
    (fun P ↦ inv_pos.mpr (show 0 < 1 - weight K P s by linarith [weight_lt_half K P hs])) hf.hasSum
  have heq := he.unique (hp.congr_fun fun P ↦ (norm_factor K P hs).symm)
  rw [← heq, Real.log_exp]
  refine ⟨(summable_weight K hs).tsum_le_tsum (fun P ↦ (HL P).1) hf, ?_⟩
  simpa -congrConsts only [primeSum, Summable.tsum_add (summable_weight K hs)
    ((summable_weight K (s := 2) (by norm_num)).mul_left 2), tsum_mul_left] using hf.tsum_le_tsum H hsum
/-- The difference between the prime sum and log(1/(s−1)) stays bounded as
s decreases to one. In particular the leading coefficient is independent of K. -/
theorem primeSum_log_bounded :
    ∃ C : ℝ, ∀ᶠ s in 𝓝[>] (1 : ℝ), |primeSum K s + Real.log (s-1)| ≤ C := by
  have hlim := (tendsto_sub_one_mul_dedekindZeta_nhdsGT K).norm
  have hr := dedekindZeta_residue_pos K
  have hlog := hlim.log (norm_ne_zero_iff.mpr (Complex.ofReal_ne_zero.mpr hr.ne'))
  obtain ⟨C,hC⟩ : ∃ C : ℝ, ∀ᶠ s : ℝ in 𝓝[>] (1:ℝ),
      |Real.log ‖(↑s - 1 : ℂ) * dedekindZeta K s‖| < C :=
    ⟨_, hlog.abs.eventually_lt_const (lt_add_one _)⟩
  refine ⟨C + 2*primeSum K 2, ?_⟩
  have hpos := hlim.eventually_const_lt (norm_pos_iff.mpr (Complex.ofReal_ne_zero.mpr hr.ne'))
  filter_upwards [hC, hpos, self_mem_nhdsWithin] with s hs hp hs1
  change 1 < s at hs1
  have ht : 0 < s-1 := sub_pos.mpr hs1
  have H := log_zeta_bounds K hs1
  have Hz : dedekindZeta K s ≠ 0 := by
    intro e
    simp -congrConsts [e] at hp
  rw [norm_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos ht, Real.log_mul ht.ne' (norm_ne_zero_iff.mpr Hz)] at hs
  have hn : 0 ≤ primeSum K 2 := tsum_nonneg fun P ↦ weight_nonneg K P 2
  exact abs_le.mpr ⟨by linarith [(abs_lt.mp hs).1], by linarith [(abs_lt.mp hs).2]⟩
theorem logPole_atTop : Tendsto (fun s : ℝ ↦ -Real.log (s-1)) (𝓝[>] 1) atTop := by
  have h : Tendsto (fun s : ℝ ↦ s-1) (𝓝[>] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · have H : Tendsto (fun s : ℝ ↦ s) (𝓝[>] 1) (𝓝 1) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
      simpa -congrConsts using H.sub_const 1
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact sub_pos.mpr (show 1 < s from hs)
  refine tendsto_atTop.mpr fun b ↦ ?_
  filter_upwards [(tendsto_atBot.mp (Real.tendsto_log_nhdsGT_zero.comp h)) (-b)] with s hs
  change Real.log (s-1) ≤ -b at hs
  linarith
/-- Two disjoint norm-preserving copies of almost all primes of one number
field cannot occur among the primes of another number field. -/
theorem twice_primeSum_sub_atTop (L : Type*) [Field L] [NumberField L] :
    Tendsto (fun s ↦ 2 * primeSum K s - primeSum L s) (𝓝[>] (1:ℝ)) atTop := by
  obtain ⟨C,hC⟩ := primeSum_log_bounded K
  obtain ⟨D,hD⟩ := primeSum_log_bounded L
  apply tendsto_atTop.mpr
  intro b
  filter_upwards [hC,hD,(tendsto_atTop.mp logPole_atTop) (b+2*C+D)] with s hc hd hb
  linarith [(abs_le.mp hc).1,(abs_le.mp hd).2]
end
end Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.ResidualFlag
