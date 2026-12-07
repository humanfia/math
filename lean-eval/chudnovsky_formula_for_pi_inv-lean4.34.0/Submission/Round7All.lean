import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.SqrtDeriv
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
import Mathlib.NumberTheory.ModularForms.Derivative
import Mathlib.NumberTheory.ModularForms.LevelOne.DimensionFormula
import Mathlib.NumberTheory.ModularForms.LevelOne.GradedRing
import Mathlib.RingTheory.PowerSeries.Derivative

set_option warningAsError true

open UpperHalfPlane hiding I
open Real Complex Filter Function MatrixGroups OnePoint
open ModularForm EisensteinSeries
open scoped Manifold ModularForm MatrixGroups Topology

noncomputable section

local notation "𝕢" => Function.Periodic.qParam
local notation "D" => Derivative.normalizedDerivOfComplex

lemma normalizedDeriv_eq_q_mul_deriv_cuspFunction {k : ℤ}
    (f : ModularForm 𝒮ℒ k) (z : ℍ) :
    D f z = 𝕢 (1 : ℝ) (z : ℂ) * deriv (cuspFunction 1 f) (𝕢 (1 : ℝ) (z : ℂ)) := by
  have hper : Periodic (f ∘ ofComplex) 1 :=
    SlashInvariantFormClass.periodic_comp_ofComplex f one_mem_strictPeriods_SL
  have hqfun : 𝕢 (1 : ℝ) = fun w : ℂ ↦ cexp (2 * π * I * w) := by
    ext w
    simp [Function.Periodic.qParam]
  have hq : HasDerivAt (𝕢 (1 : ℝ))
      (𝕢 (1 : ℝ) (z : ℂ) * (2 * π * I)) (z : ℂ) := by
    rw [hqfun]
    simpa [Function.comp_def, mul_assoc] using
      (Complex.hasDerivAt_exp (2 * π * I * (z : ℂ))).comp (z : ℂ)
        ((hasDerivAt_id (z : ℂ)).const_mul (2 * π * I))
  have hC : HasDerivAt (cuspFunction 1 f)
      (deriv (cuspFunction 1 f) (𝕢 (1 : ℝ) (z : ℂ))) (𝕢 (1 : ℝ) (z : ℂ)) := by
    simpa only [Nat.cast_one] using
      (ModularFormClass.differentiableAt_cuspFunction f one_pos
        one_mem_strictPeriods_SL (z.norm_qParam_lt_one 1)).hasDerivAt
  have heq : (cuspFunction 1 f ∘ 𝕢 (1 : ℝ)) =ᶠ[𝓝 (z : ℂ)] f ∘ ofComplex := by
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds z.im_pos] with w hw
    simpa [Function.comp_apply, ofComplex_apply_of_im_pos hw] using
      UpperHalfPlane.eq_cuspFunction (f := (f : ℍ → ℂ)) ⟨w, hw⟩ one_ne_zero hper
  have hd : deriv (f ∘ ofComplex) (z : ℂ) =
      deriv (cuspFunction 1 f) (𝕢 (1 : ℝ) (z : ℂ)) *
        (𝕢 (1 : ℝ) (z : ℂ) * (2 * π * I)) := by
    simpa using ((hC.comp (z : ℂ) hq).congr_of_eventuallyEq heq.symm).deriv
  rw [Derivative.normalizedDerivOfComplex, hd]
  field_simp [two_pi_I_ne_zero]

lemma normalizedDeriv_tendsto_zero {k : ℤ} (f : ModularForm 𝒮ℒ k) :
    Tendsto (D f) atImInfty (𝓝 0) := by
  have hq : Tendsto (fun z : ℍ ↦ 𝕢 (1 : ℝ) (z : ℂ)) atImInfty (𝓝 0) :=
    qParam_tendsto_atImInfty one_pos
  have hana : AnalyticAt ℂ (cuspFunction 1 f) 0 :=
    ModularFormClass.analyticAt_cuspFunction_zero f one_pos one_mem_strictPeriods_SL
  have hd : Tendsto (fun z : ℍ ↦ deriv (cuspFunction 1 f) (𝕢 (1 : ℝ) (z : ℂ)))
      atImInfty (𝓝 (deriv (cuspFunction 1 f) 0)) :=
    hana.deriv.continuousAt.tendsto.comp hq
  convert hq.mul hd using 1
  · ext z
    exact normalizedDeriv_eq_q_mul_deriv_cuspFunction f z
  · simp

lemma normalizedDeriv_isBoundedAtImInfty {k : ℤ} (f : ModularForm 𝒮ℒ k) :
    IsBoundedAtImInfty (D f) := (normalizedDeriv_tendsto_zero f).isBigO_one ℝ

lemma serreDerivative_isBoundedAtImInfty {k : ℤ} (f : ModularForm 𝒮ℒ k) :
    IsBoundedAtImInfty (Derivative.serreDerivative (k : ℂ) f) := by
  have hD := normalizedDeriv_isBoundedAtImInfty f
  have hconst : IsBoundedAtImInfty (fun _ : ℍ ↦ (k : ℂ) * 12⁻¹) :=
    Filter.const_boundedAtFilter _ _
  have hterm : IsBoundedAtImInfty
      (fun z : ℍ ↦ ((k : ℂ) * 12⁻¹ * E2 z) * f z) :=
    (hconst.mul isBoundedAtImInfty_E2).mul (ModularFormClass.bdd_at_infty f)
  rw [isBoundedAtImInfty_iff] at hD hterm
  rw [isBoundedAtImInfty_iff]
  obtain ⟨MD, AD, hD⟩ := hD
  obtain ⟨MT, AT, hT⟩ := hterm
  refine ⟨MD + MT, max AD AT, fun z hz ↦ ?_⟩
  calc
    ‖Derivative.serreDerivative (k : ℂ) f z‖
        ≤ ‖D f z‖ + ‖(k : ℂ) * 12⁻¹ * E2 z * f z‖ := norm_sub_le _ _
    _ ≤ MD + MT := add_le_add (hD z (le_trans (le_max_left ..) hz))
      (hT z (le_trans (le_max_right ..) hz))

noncomputable def serreDerivativeModularForm (k : ℤ) (f : ModularForm 𝒮ℒ k) :
    ModularForm 𝒮ℒ (k + 2) where
  toFun := Derivative.serreDerivative (k : ℂ) f
  slash_action_eq' A hA := by
    obtain ⟨γ, rfl⟩ := hA
    exact Derivative.serreDerivative_slash_invariant f.holo'
      (f.slash_action_eq' _ ⟨γ, rfl⟩)
  holo' := Derivative.serreDerivative_mdifferentiable (k : ℂ) f.holo'
  bdd_at_cusps' hc := by
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
    rw [OnePoint.isBoundedAt_iff_forall_SL2Z hc]
    intro γ _
    have hslash : Derivative.serreDerivative (k : ℂ) (f : ℍ → ℂ) ∣[k + 2] γ =
        Derivative.serreDerivative (k : ℂ) (f : ℍ → ℂ) :=
      Derivative.serreDerivative_slash_invariant f.holo'
        (f.slash_action_eq' _ ⟨γ, rfl⟩)
    exact hslash.symm ▸ serreDerivative_isBoundedAtImInfty f

lemma modularForm_tendsto_qExpansion_coeff_zero {k : ℤ} (f : ModularForm 𝒮ℒ k) :
    Tendsto (f : ℍ → ℂ) atImInfty (𝓝 ((qExpansion 1 f).coeff 0)) := by
  have hq : Tendsto (fun z : ℍ ↦ 𝕢 (1 : ℝ) (z : ℂ)) atImInfty (𝓝 0) :=
    qParam_tendsto_atImInfty one_pos
  have hana : AnalyticAt ℂ (cuspFunction 1 f) 0 :=
    ModularFormClass.analyticAt_cuspFunction_zero f one_pos one_mem_strictPeriods_SL
  have ht := hana.continuousAt.tendsto.comp hq
  have hzero : cuspFunction 1 f 0 = (qExpansion 1 f).coeff 0 := by
    simp [qExpansion_coeff]
  rw [← hzero]
  convert ht using 1
  ext z
  exact (SlashInvariantFormClass.eq_cuspFunction f z one_mem_strictPeriods_SL one_ne_zero).symm

lemma E4_tendsto_one : Tendsto (E₄ : ℍ → ℂ) atImInfty (𝓝 1) := by
  simpa [E_qExpansion_coeff_zero (by norm_num : 3 ≤ 4) ⟨2, rfl⟩] using
    modularForm_tendsto_qExpansion_coeff_zero E₄

lemma E6_tendsto_one : Tendsto (E₆ : ℍ → ℂ) atImInfty (𝓝 1) := by
  simpa [E_qExpansion_coeff_zero (by norm_num : 3 ≤ 6) ⟨3, rfl⟩] using
    modularForm_tendsto_qExpansion_coeff_zero E₆

private lemma E2_periodic_comp_ofComplex : Periodic (E2 ∘ ofComplex) 1 := by
  intro w
  rcases lt_or_ge 0 w.im with hw | hw
  · have hw1 : 0 < (w + 1).im := by simpa using hw
    simp only [Function.comp_apply, ofComplex_apply_of_im_pos hw1,
      ofComplex_apply_of_im_pos hw]
    rw [E2_eq_tsum_cexp, E2_eq_tsum_cexp]
    congr 2
    apply tsum_congr
    intro n
    congr 2
    rw [show 2 * π * I * (w + 1) = 2 * π * I * w + 2 * π * I by ring,
      Complex.exp_periodic]
  · have hw1 : (w + 1).im ≤ 0 := by simpa using hw
    simp [ofComplex_apply_of_im_nonpos hw1, ofComplex_apply_of_im_nonpos hw]

lemma E2_tendsto_one : Tendsto E2 atImInfty (𝓝 1) := by
  let c : ℕ → ℂ := fun m ↦ if m = 0 then 1 else -24 * ArithmeticFunction.sigma 1 m
  have hf : ∀ τ : ℍ, HasSum (fun m : ℕ ↦ c m • 𝕢 (1 : ℝ) (τ : ℂ) ^ m) (E2 τ) := by
    intro τ
    simpa only [c, Function.Periodic.qParam, Complex.ofReal_one, div_one] using
      hasSum_qExpansion_E2 (z := τ)
  have hana : AnalyticAt ℂ (cuspFunction 1 E2) 0 :=
    analyticAt_cuspFunction_zero one_pos E2_periodic_comp_ofComplex E2_mdifferentiable
      isBoundedAtImInfty_E2
  have hzero : cuspFunction 1 E2 0 = 1 := by
    have h := (hasFPowerSeriesOnBall_cuspFunction one_pos hana hf).coeff_zero (fun _ ↦ 1)
    simpa [FormalMultilinearSeries.ofScalars, c] using h.symm
  rw [← hzero]
  have hq : Tendsto (fun z : ℍ ↦ 𝕢 (1 : ℝ) (z : ℂ)) atImInfty (𝓝 0) :=
    qParam_tendsto_atImInfty one_pos
  convert hana.continuousAt.tendsto.comp hq using 1
  ext z
  exact (UpperHalfPlane.eq_cuspFunction z one_ne_zero E2_periodic_comp_ofComplex).symm

lemma serreDerivative_tendsto_neg_div_twelve {k : ℤ} (f : ModularForm 𝒮ℒ k)
    (hf : Tendsto (f : ℍ → ℂ) atImInfty (𝓝 1)) :
    Tendsto (Derivative.serreDerivative (k : ℂ) f) atImInfty (𝓝 (-(k : ℂ) / 12)) := by
  have hterm : Tendsto (fun z : ℍ ↦ (k : ℂ) * 12⁻¹ * E2 z * f z) atImInfty
      (𝓝 ((k : ℂ) * 12⁻¹ * 1 * 1)) :=
    (tendsto_const_nhds.mul E2_tendsto_one).mul hf
  have ht := (normalizedDeriv_tendsto_zero f).sub hterm
  change Tendsto (fun z : ℍ ↦ D f z - (k : ℂ) * 12⁻¹ * E2 z * f z)
    atImInfty (𝓝 (-(k : ℂ) / 12))
  have hvalue : (0 : ℂ) - (k : ℂ) * 12⁻¹ * 1 * 1 = -(k : ℂ) / 12 := by ring
  rw [← hvalue]
  exact ht

lemma scalar_eq_of_tendsto {f g : ℍ → ℂ} {c L : ℂ} (hfun : ∀ z, f z = c * g z)
    (hf : Tendsto f atImInfty (𝓝 L)) (hg : Tendsto g atImInfty (𝓝 1)) : c = L := by
  have hcg : Tendsto (fun z ↦ c * g z) atImInfty (𝓝 c) := by
    simpa using tendsto_const_nhds.mul hg
  have heq : f =ᶠ[atImInfty] fun z ↦ c * g z := Filter.Eventually.of_forall hfun
  exact tendsto_nhds_unique hcg (hf.congr' heq)

lemma serreDerivative_E4 :
    Derivative.serreDerivative (4 : ℂ) (E₄ : ℍ → ℂ) =
      fun z ↦ -(1 / 3 : ℂ) * E₆ z := by
  let S : ModularForm 𝒮ℒ 6 := serreDerivativeModularForm 4 E₄
  have hfin : Module.finrank ℂ (ModularForm 𝒮ℒ 6) = 1 :=
    Module.rank_eq_one_iff_finrank_eq_one.mp ModularForm.levelOne_weight_six_rank_one
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' E₆
    (E_ne_zero (by norm_num : 3 ≤ 6) ⟨3, rfl⟩)).mp hfin S
  have hfun : ∀ z : ℍ, Derivative.serreDerivative (4 : ℂ) E₄ z = c * E₆ z := by
    intro z
    have hz := congrFun (congrArg DFunLike.coe hc) z
    dsimp [S, serreDerivativeModularForm] at hz
    exact hz.symm
  have hlim : Tendsto (Derivative.serreDerivative (4 : ℂ) (E₄ : ℍ → ℂ))
      atImInfty (𝓝 (-(1 / 3 : ℂ))) := by
    have h := serreDerivative_tendsto_neg_div_twelve E₄ E4_tendsto_one
    norm_num at h
    convert h using 1
    ext z
    simp only [Derivative.serreDerivative]
    ring
  have hcval : c = -(1 / 3 : ℂ) :=
    scalar_eq_of_tendsto hfun hlim E6_tendsto_one
  ext z
  rw [hfun z, hcval]

lemma serreDerivative_E6 :
    Derivative.serreDerivative (6 : ℂ) (E₆ : ℍ → ℂ) =
      fun z ↦ -(1 / 2 : ℂ) * (E₄ z * E₄ z) := by
  let E4sq : ModularForm 𝒮ℒ 8 := E₄.mul E₄
  let S : ModularForm 𝒮ℒ 8 := serreDerivativeModularForm 6 E₆
  have hE4 : E₄ ≠ 0 := E_ne_zero (by norm_num : 3 ≤ 4) ⟨2, rfl⟩
  have hE4sq : E4sq ≠ 0 := by
    intro hs
    apply hE4
    ext z
    change E₄ z = 0
    have hz := congrFun (congrArg DFunLike.coe hs) z
    dsimp [E4sq] at hz
    exact mul_self_eq_zero.mp hz
  have hrank : Module.rank ℂ (ModularForm 𝒮ℒ 8) = 1 := by
    simpa [Nat.ModEq] using ModularForm.dimension_level_one 8 ⟨4, rfl⟩
  have hfin : Module.finrank ℂ (ModularForm 𝒮ℒ 8) = 1 :=
    Module.rank_eq_one_iff_finrank_eq_one.mp hrank
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' E4sq hE4sq).mp hfin S
  have hfun : ∀ z : ℍ, Derivative.serreDerivative (6 : ℂ) E₆ z =
      c * (E₄ z * E₄ z) := by
    intro z
    have hz := congrFun (congrArg DFunLike.coe hc) z
    dsimp [S, E4sq, serreDerivativeModularForm] at hz
    exact hz.symm
  have hlim : Tendsto (Derivative.serreDerivative (6 : ℂ) (E₆ : ℍ → ℂ))
      atImInfty (𝓝 (-(1 / 2 : ℂ))) := by
    have h := serreDerivative_tendsto_neg_div_twelve E₆ E6_tendsto_one
    norm_num at h
    convert h using 1
    ext z
    simp only [Derivative.serreDerivative]
    ring
  have hsq_lim : Tendsto (fun z : ℍ ↦ E₄ z * E₄ z) atImInfty (𝓝 1) := by
    simpa using E4_tendsto_one.mul E4_tendsto_one
  have hcval : c = -(1 / 2 : ℂ) := scalar_eq_of_tendsto hfun hlim hsq_lim
  ext z
  rw [hfun z, hcval]

lemma ramanujan_E4 : D (E₄ : ℍ → ℂ) =
    fun z ↦ (E2 z * E₄ z - E₆ z) / 3 := by
  ext z
  calc
    D (E₄ : ℍ → ℂ) z = Derivative.serreDerivative (4 : ℂ) E₄ z +
        (4 : ℂ) * 12⁻¹ * E2 z * E₄ z := by
          simp [Derivative.serreDerivative]
    _ = (E2 z * E₄ z - E₆ z) / 3 := by
          rw [congrFun serreDerivative_E4 z]
          ring

lemma ramanujan_E6 : D (E₆ : ℍ → ℂ) =
    fun z ↦ (E2 z * E₆ z - E₄ z ^ 2) / 2 := by
  ext z
  calc
    D (E₆ : ℍ → ℂ) z = Derivative.serreDerivative (6 : ℂ) E₆ z +
        (6 : ℂ) * 12⁻¹ * E2 z * E₆ z := by
          simp [Derivative.serreDerivative]
    _ = (E2 z * E₆ z - E₄ z ^ 2) / 2 := by
          rw [congrFun serreDerivative_E6 z]
          ring

lemma E4_eq_one_add_sigma_tsum (z : ℍ) :
    E₄ z = 1 + 240 * ∑' n : ℕ, (ArithmeticFunction.sigma 3 (n + 1) : ℂ) *
      Function.Periodic.qParam (1 : ℝ) (z : ℂ) ^ (n + 1) := by
  rw [EisensteinSeries.q_expansion_bernoulli (by norm_num : 3 ≤ 4) ⟨2, rfl⟩]
  norm_num [show bernoulli 4 = -1 / 30 by decide +kernel]
  simpa [Function.Periodic.qParam, zpow_natCast] using
    (tsum_pnat_eq_tsum_succ (f := fun n : ℕ ↦
      (ArithmeticFunction.sigma 3 n : ℂ) * cexp (2 * π * I * z) ^ n))

lemma E6_eq_one_sub_sigma_tsum (z : ℍ) :
    E₆ z = 1 - 504 * ∑' n : ℕ, (ArithmeticFunction.sigma 5 (n + 1) : ℂ) *
      Function.Periodic.qParam (1 : ℝ) (z : ℂ) ^ (n + 1) := by
  rw [EisensteinSeries.q_expansion_bernoulli (by norm_num : 3 ≤ 6) ⟨3, rfl⟩]
  norm_num [show bernoulli 6 = 1 / 42 by decide +kernel]
  simpa [Function.Periodic.qParam, zpow_natCast] using
    (tsum_pnat_eq_tsum_succ (f := fun n : ℕ ↦
      (ArithmeticFunction.sigma 5 n : ℂ) * cexp (2 * π * I * z) ^ n))

lemma qParam_norm_lt_one_div_2560 {z : ℍ} (hz : 5 / 4 < z.im) :
    ‖Function.Periodic.qParam (1 : ℝ) (z : ℂ)‖ < 1 / 2560 := by
  rw [Function.Periodic.norm_qParam]
  norm_num only [div_one]
  have hlog : Real.log (2560 : ℝ) < 2 * π * z.im := by
    have hlog2560 : Real.log (2560 : ℝ) = 9 * Real.log 2 + Real.log 5 := by
      rw [show (2560 : ℝ) = 2 ^ 9 * 5 by norm_num, Real.log_mul (by positivity) (by positivity),
        Real.log_pow]
      norm_num
    rw [hlog2560]
    nlinarith [Real.log_two_lt_d9, Real.log_five_lt_d9, Real.pi_gt_d4]
  have hexp : Real.exp (-2 * π * z.im) < Real.exp (-Real.log (2560 : ℝ)) := by
    exact Real.exp_lt_exp.mpr (by linarith)
  calc
    Real.exp (-2 * π * z.im) < Real.exp (-Real.log (2560 : ℝ)) := hexp
    _ = 1 / 2560 := by rw [Real.exp_neg, Real.exp_log (by positivity)]; norm_num

lemma nat_succ_le_two_pow (n : ℕ) : n + 1 ≤ 2 ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
      calc
        n + 1 + 1 ≤ 2 * (n + 1) := by omega
        _ ≤ 2 * 2 ^ n := Nat.mul_le_mul_left 2 ih
        _ = 2 ^ (n + 1) := by ring

lemma pow_add_mul_geometric_term_le (k s n : ℕ) (hs : 1 ≤ s) {r : ℝ}
    (hr0 : 0 ≤ r) :
    (n + s : ℝ) ^ k * r ^ (n + s) ≤
      ((s : ℝ) ^ k * r ^ s) * (((2 : ℝ) ^ k * r) ^ n) := by
  have hn : n + s ≤ s * (2 ^ n) := by
    calc
      n + s ≤ s * n + s := Nat.add_le_add_right (Nat.le_mul_of_pos_left n hs) s
      _ = s * (n + 1) := by simp [Nat.mul_add]
      _ ≤ s * 2 ^ n := Nat.mul_le_mul_left s (nat_succ_le_two_pow n)
  have hnR : (n + s : ℝ) ≤ (s : ℝ) * (2 : ℝ) ^ n := by
    exact_mod_cast hn
  have hpow : (n + s : ℝ) ^ k ≤ ((s : ℝ) * (2 : ℝ) ^ n) ^ k :=
    pow_le_pow_left₀ (by positivity) hnR k
  calc
    (n + s : ℝ) ^ k * r ^ (n + s)
        ≤ ((s : ℝ) * (2 : ℝ) ^ n) ^ k * r ^ (n + s) :=
      mul_le_mul_of_nonneg_right hpow (pow_nonneg hr0 _)
    _ = ((s : ℝ) ^ k * r ^ s) * (((2 : ℝ) ^ k * r) ^ n) := by
      rw [mul_pow, pow_add, mul_pow]
      rw [show (((2 : ℝ) ^ n) ^ k) = (((2 : ℝ) ^ k) ^ n) by
        rw [← pow_mul, ← pow_mul, Nat.mul_comm n k]]
      ring

lemma hasSum_mul_geometric {a t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    HasSum (fun n : ℕ ↦ a * t ^ n) (a / (1 - t)) := by
  have ht : ‖t‖ < 1 := by
    simpa [Real.norm_eq_abs, abs_of_nonneg ht0] using ht1
  simpa [div_eq_mul_inv] using (hasSum_geometric_of_norm_lt_one ht).mul_left a

lemma tsum_pow_add_mul_geometric_le (k s : ℕ) (hs : 1 ≤ s) {r : ℝ}
    (hr0 : 0 ≤ r) (_hr1 : r < 1) (hratio : (2 : ℝ) ^ k * r < 1) :
    ∑' n : ℕ, (n + s : ℝ) ^ k * r ^ (n + s) ≤
      (s : ℝ) ^ k * r ^ s / (1 - (2 : ℝ) ^ k * r) := by
  let a := (s : ℝ) ^ k * r ^ s
  let t := (2 : ℝ) ^ k * r
  have ht0 : 0 ≤ t := mul_nonneg (by positivity) hr0
  have hrightSum : HasSum (fun n : ℕ ↦ a * t ^ n) (a / (1 - t)) :=
    hasSum_mul_geometric ht0 hratio
  have hterm : ∀ n : ℕ,
      (n + s : ℝ) ^ k * r ^ (n + s) ≤ a * t ^ n := by
    intro n
    simpa [a, t] using pow_add_mul_geometric_term_le k s n hs hr0
  have hleft0 : ∀ n : ℕ, 0 ≤ (n + s : ℝ) ^ k * r ^ (n + s) := by
    intro n
    positivity
  have hleft : Summable (fun n : ℕ ↦ (n + s : ℝ) ^ k * r ^ (n + s)) :=
    hrightSum.summable.of_nonneg_of_le hleft0 hterm
  calc
    ∑' n : ℕ, (n + s : ℝ) ^ k * r ^ (n + s) ≤ ∑' n : ℕ, a * t ^ n :=
      hleft.tsum_le_tsum hterm hrightSum.summable
    _ = a / (1 - t) := hrightSum.tsum_eq
    _ = (s : ℝ) ^ k * r ^ s / (1 - (2 : ℝ) ^ k * r) := rfl

lemma norm_sigma_mul_q_pow_le (k m : ℕ) (hk : 1 ≤ k) (q : ℂ) :
    ‖(ArithmeticFunction.sigma (k - 1) m : ℂ) * q ^ m‖ ≤
      (m : ℝ) ^ k * ‖q‖ ^ m := by
  have hsigma : ArithmeticFunction.sigma (k - 1) m ≤ m ^ k := by
    calc
      ArithmeticFunction.sigma (k - 1) m ≤ m ^ ((k - 1) + 1) :=
        ArithmeticFunction.sigma_le_pow_succ (k - 1) m
      _ = m ^ k := by congr 1; omega
  simp only [norm_mul, Complex.norm_natCast, norm_pow]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hsigma) (pow_nonneg (norm_nonneg q) m)

lemma summable_sigma_mul_qParam_pow_shift (k s : ℕ) (hk : 1 ≤ k) (z : ℍ) :
    Summable (fun n : ℕ ↦
      (ArithmeticFunction.sigma (k - 1) (n + s) : ℂ) *
        Function.Periodic.qParam (1 : ℝ) (z : ℂ) ^ (n + s)) := by
  simpa [Function.Periodic.qParam] using
    (summable_nat_add_iff s).mpr (EisensteinSeries.summable_sigma_mul_cexp_pow hk z)

lemma summable_pow_norm_qParam_shift (k s : ℕ) (z : ℍ) :
    Summable (fun n : ℕ ↦ (n + s : ℝ) ^ k *
      ‖Function.Periodic.qParam (1 : ℝ) (z : ℂ)‖ ^ (n + s)) := by
  let r : ℝ := ‖Function.Periodic.qParam (1 : ℝ) (z : ℂ)‖
  have hr0 : 0 ≤ r := norm_nonneg _
  have hr : r < 1 := by
    simpa only [r, Function.Periodic.qParam, Complex.ofReal_one, div_one] using
      UpperHalfPlane.norm_exp_two_pi_I_lt_one z
  have hrNorm : ‖r‖ < 1 := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg hr0] using hr
  have hbase : Summable (fun n : ℕ ↦ (n : ℝ) ^ k * r ^ n) :=
    @summable_pow_mul_geometric_of_norm_lt_one ℝ inferInstance inferInstance k r hrNorm
  have hshift := (summable_nat_add_iff s).mpr hbase
  simpa only [r, Nat.cast_add] using hshift

lemma norm_sigma_tsum_le_pow_tsum (k s : ℕ) (hk : 1 ≤ k) (z : ℍ) :
    ‖∑' n : ℕ, (ArithmeticFunction.sigma (k - 1) (n + s) : ℂ) *
        Function.Periodic.qParam (1 : ℝ) (z : ℂ) ^ (n + s)‖ ≤
      ∑' n : ℕ, (n + s : ℝ) ^ k *
        ‖Function.Periodic.qParam (1 : ℝ) (z : ℂ)‖ ^ (n + s) := by
  have hsigma := summable_sigma_mul_qParam_pow_shift k s hk z
  have hpow := summable_pow_norm_qParam_shift k s z
  calc
    ‖∑' n : ℕ, (ArithmeticFunction.sigma (k - 1) (n + s) : ℂ) *
        Function.Periodic.qParam (1 : ℝ) (z : ℂ) ^ (n + s)‖
        ≤ ∑' n : ℕ, ‖(ArithmeticFunction.sigma (k - 1) (n + s) : ℂ) *
          Function.Periodic.qParam (1 : ℝ) (z : ℂ) ^ (n + s)‖ :=
      norm_tsum_le_tsum_norm hsigma.norm
    _ ≤ ∑' n : ℕ, (n + s : ℝ) ^ k *
        ‖Function.Periodic.qParam (1 : ℝ) (z : ℂ)‖ ^ (n + s) := by
      refine hsigma.norm.tsum_le_tsum (fun n ↦ ?_) hpow
      simpa only [Nat.cast_add] using norm_sigma_mul_q_pow_le k (n + s) hk
        (Function.Periodic.qParam (1 : ℝ) (z : ℂ))

lemma E4_eq_quadratic_add_tail (z : ℍ) :
    E₄ z = 1 + 240 * (Function.Periodic.qParam (1 : ℝ) (z : ℂ) +
        9 * Function.Periodic.qParam (1 : ℝ) (z : ℂ) ^ 2) +
      240 * ∑' n : ℕ, (ArithmeticFunction.sigma 3 (n + 3) : ℂ) *
        Function.Periodic.qParam (1 : ℝ) (z : ℂ) ^ (n + 3) := by
  have hsigma1 : ArithmeticFunction.sigma 3 1 = 1 := by decide +kernel
  have hsigma2 : ArithmeticFunction.sigma 3 2 = 9 := by decide +kernel
  rw [E4_eq_one_add_sigma_tsum]
  have hs := (summable_nat_add_iff 1).mpr
    (EisensteinSeries.summable_sigma_mul_cexp_pow (by norm_num : 1 ≤ 4) z)
  simp only [Function.Periodic.qParam, Complex.ofReal_one, div_one] at hs ⊢
  rw [← hs.sum_add_tsum_nat_add 2]
  norm_num [Finset.sum_range_succ, hsigma1, hsigma2]
  ring

lemma E6_eq_quadratic_sub_tail (z : ℍ) :
    E₆ z = 1 - 504 * (Function.Periodic.qParam (1 : ℝ) (z : ℂ) +
        33 * Function.Periodic.qParam (1 : ℝ) (z : ℂ) ^ 2) -
      504 * ∑' n : ℕ, (ArithmeticFunction.sigma 5 (n + 3) : ℂ) *
        Function.Periodic.qParam (1 : ℝ) (z : ℂ) ^ (n + 3) := by
  have hsigma1 : ArithmeticFunction.sigma 5 1 = 1 := by decide +kernel
  have hsigma2 : ArithmeticFunction.sigma 5 2 = 33 := by decide +kernel
  rw [E6_eq_one_sub_sigma_tsum]
  have hs := (summable_nat_add_iff 1).mpr
    (EisensteinSeries.summable_sigma_mul_cexp_pow (by norm_num : 1 ≤ 6) z)
  simp only [Function.Periodic.qParam, Complex.ofReal_one, div_one] at hs ⊢
  rw [← hs.sum_add_tsum_nat_add 2]
  norm_num [Finset.sum_range_succ, hsigma1, hsigma2]
  ring

lemma norm_E4_sub_one_lt_one_tenth {z : ℍ} (hz : 5 / 4 < z.im) :
    ‖E₄ z - 1‖ < 1 / 10 := by
  let q := Function.Periodic.qParam (1 : ℝ) (z : ℂ)
  let r := ‖q‖
  have hr0 : 0 ≤ r := norm_nonneg _
  have hr : r < 1 / 2560 := by simpa [q, r] using qParam_norm_lt_one_div_2560 hz
  have hr1 : r < 1 := lt_trans hr (by norm_num)
  have hratio : (2 : ℝ) ^ 4 * r < 1 := by norm_num; nlinarith
  have hsigma := norm_sigma_tsum_le_pow_tsum 4 1 (by norm_num) z
  have hgeom := tsum_pow_add_mul_geometric_le 4 1 (by norm_num) hr0 hr1 hratio
  have hden : 0 < 1 - (2 : ℝ) ^ 4 * r := by nlinarith
  have hfrac : r / (1 - (2 : ℝ) ^ 4 * r) < 1 / 2544 := by
    rw [div_lt_iff₀ hden]
    norm_num at hr ⊢
    nlinarith
  rw [E4_eq_one_add_sigma_tsum]
  simp only [add_sub_cancel_left, norm_mul, Complex.norm_ofNat]
  change 240 * ‖∑' n : ℕ, (ArithmeticFunction.sigma 3 (n + 1) : ℂ) * q ^ (n + 1)‖ < 1 / 10
  have hseries :
      ‖∑' n : ℕ, (ArithmeticFunction.sigma 3 (n + 1) : ℂ) * q ^ (n + 1)‖ <
        1 / 2544 := (hsigma.trans hgeom).trans_lt (by simpa using hfrac)
  norm_num at hseries ⊢
  nlinarith

lemma norm_E6_sub_one_lt_one_fourth {z : ℍ} (hz : 5 / 4 < z.im) :
    ‖E₆ z - 1‖ < 1 / 4 := by
  let q := Function.Periodic.qParam (1 : ℝ) (z : ℂ)
  let r := ‖q‖
  have hr0 : 0 ≤ r := norm_nonneg _
  have hr : r < 1 / 2560 := by simpa [q, r] using qParam_norm_lt_one_div_2560 hz
  have hr1 : r < 1 := lt_trans hr (by norm_num)
  have hratio : (2 : ℝ) ^ 6 * r < 1 := by norm_num; nlinarith
  have hsigma := norm_sigma_tsum_le_pow_tsum 6 1 (by norm_num) z
  have hgeom := tsum_pow_add_mul_geometric_le 6 1 (by norm_num) hr0 hr1 hratio
  have hden : 0 < 1 - (2 : ℝ) ^ 6 * r := by nlinarith
  have hfrac : r / (1 - (2 : ℝ) ^ 6 * r) < 1 / 2496 := by
    rw [div_lt_iff₀ hden]
    norm_num at hr ⊢
    nlinarith
  rw [E6_eq_one_sub_sigma_tsum]
  simp only [sub_sub_cancel_left, norm_neg, norm_mul, Complex.norm_ofNat]
  change 504 * ‖∑' n : ℕ, (ArithmeticFunction.sigma 5 (n + 1) : ℂ) * q ^ (n + 1)‖ < 1 / 4
  have hseries :
      ‖∑' n : ℕ, (ArithmeticFunction.sigma 5 (n + 1) : ℂ) * q ^ (n + 1)‖ <
        1 / 2496 := (hsigma.trans hgeom).trans_lt (by simpa using hfrac)
  norm_num at hseries ⊢
  nlinarith

lemma norm_E4_tail_lt {z : ℍ} (hz : 5 / 4 < z.im) :
    ‖240 * ∑' n : ℕ, (ArithmeticFunction.sigma 3 (n + 3) : ℂ) *
      Function.Periodic.qParam (1 : ℝ) (z : ℂ) ^ (n + 3)‖ < 1 / 800000 := by
  let q := Function.Periodic.qParam (1 : ℝ) (z : ℂ)
  let r := ‖q‖
  have hr0 : 0 ≤ r := norm_nonneg _
  have hr : r < 1 / 2560 := by simpa [q, r] using qParam_norm_lt_one_div_2560 hz
  have hr1 : r < 1 := lt_trans hr (by norm_num)
  have hratio : (2 : ℝ) ^ 4 * r < 1 := by norm_num; nlinarith
  have hsigma := norm_sigma_tsum_le_pow_tsum 4 3 (by norm_num) z
  have hgeom := tsum_pow_add_mul_geometric_le 4 3 (by norm_num) hr0 hr1 hratio
  have hden : 0 < 1 - (2 : ℝ) ^ 4 * r := by nlinarith
  have hr3 : r ^ 3 < (1 / 2560 : ℝ) ^ 3 := by gcongr
  have hfrac : (3 : ℝ) ^ 4 * r ^ 3 / (1 - (2 : ℝ) ^ 4 * r) < 1 / 192000000 := by
    rw [div_lt_iff₀ hden]
    norm_num at hr hr3 ⊢
    nlinarith
  simp only [norm_mul, Complex.norm_ofNat]
  change 240 * ‖∑' n : ℕ, (ArithmeticFunction.sigma 3 (n + 3) : ℂ) * q ^ (n + 3)‖ <
    1 / 800000
  have hseries :
      ‖∑' n : ℕ, (ArithmeticFunction.sigma 3 (n + 3) : ℂ) * q ^ (n + 3)‖ <
        1 / 192000000 := (hsigma.trans hgeom).trans_lt hfrac
  norm_num at hseries ⊢
  nlinarith

lemma norm_E6_tail_lt {z : ℍ} (hz : 5 / 4 < z.im) :
    ‖504 * ∑' n : ℕ, (ArithmeticFunction.sigma 5 (n + 3) : ℂ) *
      Function.Periodic.qParam (1 : ℝ) (z : ℂ) ^ (n + 3)‖ < 1 / 40000 := by
  let q := Function.Periodic.qParam (1 : ℝ) (z : ℂ)
  let r := ‖q‖
  have hr0 : 0 ≤ r := norm_nonneg _
  have hr : r < 1 / 2560 := by simpa [q, r] using qParam_norm_lt_one_div_2560 hz
  have hr1 : r < 1 := lt_trans hr (by norm_num)
  have hratio : (2 : ℝ) ^ 6 * r < 1 := by norm_num; nlinarith
  have hsigma := norm_sigma_tsum_le_pow_tsum 6 3 (by norm_num) z
  have hgeom := tsum_pow_add_mul_geometric_le 6 3 (by norm_num) hr0 hr1 hratio
  have hden : 0 < 1 - (2 : ℝ) ^ 6 * r := by nlinarith
  have hr3 : r ^ 3 < (1 / 2560 : ℝ) ^ 3 := by gcongr
  have hfrac : (3 : ℝ) ^ 6 * r ^ 3 / (1 - (2 : ℝ) ^ 6 * r) < 1 / 20160000 := by
    rw [div_lt_iff₀ hden]
    norm_num at hr hr3 ⊢
    nlinarith
  simp only [norm_mul, Complex.norm_ofNat]
  change 504 * ‖∑' n : ℕ, (ArithmeticFunction.sigma 5 (n + 3) : ℂ) * q ^ (n + 3)‖ <
    1 / 40000
  have hseries :
      ‖∑' n : ℕ, (ArithmeticFunction.sigma 5 (n + 3) : ℂ) * q ^ (n + 3)‖ <
        1 / 20160000 := (hsigma.trans hgeom).trans_lt hfrac
  norm_num at hseries ⊢
  nlinarith

private def E4quadratic (q : ℂ) : ℂ := 1 + 240 * (q + 9 * q ^ 2)

private def E6quadratic (q : ℂ) : ℂ := 1 - 504 * (q + 33 * q ^ 2)

lemma norm_E4_lt_eleven_tenths {z : ℍ} (hz : 5 / 4 < z.im) : ‖E₄ z‖ < 11 / 10 := by
  have h := norm_E4_sub_one_lt_one_tenth hz
  calc
    ‖E₄ z‖ = ‖(E₄ z - 1) + 1‖ := by congr 1; ring
    _ ≤ ‖E₄ z - 1‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
    _ < 11 / 10 := by norm_num at h ⊢; nlinarith

lemma norm_E6_lt_five_fourths {z : ℍ} (hz : 5 / 4 < z.im) : ‖E₆ z‖ < 5 / 4 := by
  have h := norm_E6_sub_one_lt_one_fourth hz
  calc
    ‖E₆ z‖ = ‖(E₆ z - 1) + 1‖ := by congr 1; ring
    _ ≤ ‖E₆ z - 1‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
    _ < 5 / 4 := by norm_num at h ⊢; nlinarith

lemma norm_E4quadratic_lt {z : ℍ} (hz : 5 / 4 < z.im) :
    ‖E4quadratic (Function.Periodic.qParam (1 : ℝ) (z : ℂ))‖ < 11 / 10 := by
  let q := Function.Periodic.qParam (1 : ℝ) (z : ℂ)
  let r := ‖q‖
  have hr0 : 0 ≤ r := norm_nonneg _
  have hr : r < 1 / 2560 := by simpa [q, r] using qParam_norm_lt_one_div_2560 hz
  have hr2 : r ^ 2 < (1 / 2560 : ℝ) ^ 2 := by gcongr
  calc
    ‖E4quadratic q‖ = ‖1 + 240 * (q + 9 * q ^ 2)‖ := rfl
    _ ≤ ‖(1 : ℂ)‖ + ‖240 * (q + 9 * q ^ 2)‖ := norm_add_le _ _
    _ ≤ 1 + 240 * (r + 9 * r ^ 2) := by
      simp only [norm_one, norm_mul, Complex.norm_ofNat]
      gcongr
      calc
        ‖q + 9 * q ^ 2‖ ≤ ‖q‖ + ‖9 * q ^ 2‖ := norm_add_le _ _
        _ = r + 9 * r ^ 2 := by simp [r, norm_pow]
    _ < 11 / 10 := by norm_num at hr hr2 ⊢; nlinarith

lemma norm_E6quadratic_lt {z : ℍ} (hz : 5 / 4 < z.im) :
    ‖E6quadratic (Function.Periodic.qParam (1 : ℝ) (z : ℂ))‖ < 6 / 5 := by
  let q := Function.Periodic.qParam (1 : ℝ) (z : ℂ)
  let r := ‖q‖
  have hr0 : 0 ≤ r := norm_nonneg _
  have hr : r < 1 / 2560 := by simpa [q, r] using qParam_norm_lt_one_div_2560 hz
  have hr2 : r ^ 2 < (1 / 2560 : ℝ) ^ 2 := by gcongr
  calc
    ‖E6quadratic q‖ = ‖1 - 504 * (q + 33 * q ^ 2)‖ := rfl
    _ ≤ ‖(1 : ℂ)‖ + ‖504 * (q + 33 * q ^ 2)‖ := norm_sub_le _ _
    _ ≤ 1 + 504 * (r + 33 * r ^ 2) := by
      simp only [norm_one, norm_mul, Complex.norm_ofNat]
      gcongr
      calc
        ‖q + 33 * q ^ 2‖ ≤ ‖q‖ + ‖33 * q ^ 2‖ := norm_add_le _ _
        _ = r + 33 * r ^ 2 := by simp [r, norm_pow]
    _ < 6 / 5 := by norm_num at hr hr2 ⊢; nlinarith

lemma norm_E4_sub_quadratic_lt {z : ℍ} (hz : 5 / 4 < z.im) :
    ‖E₄ z - E4quadratic (Function.Periodic.qParam (1 : ℝ) (z : ℂ))‖ < 1 / 800000 := by
  let q := Function.Periodic.qParam (1 : ℝ) (z : ℂ)
  let T := ∑' n : ℕ, (ArithmeticFunction.sigma 3 (n + 3) : ℂ) * q ^ (n + 3)
  rw [E4_eq_quadratic_add_tail]
  change ‖(1 + 240 * (q + 9 * q ^ 2) + 240 * T) - E4quadratic q‖ < _
  rw [show (1 + 240 * (q + 9 * q ^ 2) + 240 * T) - E4quadratic q = 240 * T by
    simp only [E4quadratic]
    ring]
  simpa only [q, T] using norm_E4_tail_lt hz

lemma norm_E6_sub_quadratic_lt {z : ℍ} (hz : 5 / 4 < z.im) :
    ‖E₆ z - E6quadratic (Function.Periodic.qParam (1 : ℝ) (z : ℂ))‖ < 1 / 40000 := by
  let q := Function.Periodic.qParam (1 : ℝ) (z : ℂ)
  let T := ∑' n : ℕ, (ArithmeticFunction.sigma 5 (n + 3) : ℂ) * q ^ (n + 3)
  rw [E6_eq_quadratic_sub_tail]
  change ‖(1 - 504 * (q + 33 * q ^ 2) - 504 * T) - E6quadratic q‖ < _
  rw [show (1 - 504 * (q + 33 * q ^ 2) - 504 * T) - E6quadratic q = -(504 * T) by
    simp only [E6quadratic]
    ring, norm_neg]
  simpa only [q, T] using norm_E6_tail_lt hz

lemma norm_cube_sub_cube_le (u v : ℂ) :
    ‖u ^ 3 - v ^ 3‖ ≤ ‖u - v‖ * (‖u‖ ^ 2 + ‖u‖ * ‖v‖ + ‖v‖ ^ 2) := by
  rw [show u ^ 3 - v ^ 3 = (u - v) * (u ^ 2 + u * v + v ^ 2) by ring, norm_mul]
  gcongr
  calc
    ‖u ^ 2 + u * v + v ^ 2‖ ≤ ‖u ^ 2 + u * v‖ + ‖v ^ 2‖ := norm_add_le _ _
    _ ≤ (‖u ^ 2‖ + ‖u * v‖) + ‖v ^ 2‖ := add_le_add_left (norm_add_le _ _) _
    _ = ‖u‖ ^ 2 + ‖u‖ * ‖v‖ + ‖v‖ ^ 2 := by rw [norm_pow, norm_mul, norm_pow]

lemma norm_sq_sub_sq_le (u v : ℂ) : ‖u ^ 2 - v ^ 2‖ ≤ ‖u - v‖ * (‖u‖ + ‖v‖) := by
  rw [show u ^ 2 - v ^ 2 = (u - v) * (u + v) by ring, norm_mul]
  gcongr
  exact norm_add_le _ _

lemma norm_E4_cube_sub_quadratic_cube_lt {z : ℍ} (hz : 5 / 4 < z.im) :
    ‖E₄ z ^ 3 - E4quadratic (Function.Periodic.qParam (1 : ℝ) (z : ℂ)) ^ 3‖ <
      1 / 200000 := by
  let X := E4quadratic (Function.Periodic.qParam (1 : ℝ) (z : ℂ))
  have hE := norm_E4_lt_eleven_tenths hz
  have hX : ‖X‖ < 11 / 10 := by simpa [X] using norm_E4quadratic_lt hz
  have hd : ‖E₄ z - X‖ < 1 / 800000 := by simpa [X] using norm_E4_sub_quadratic_lt hz
  have hE2 : ‖E₄ z‖ ^ 2 < (11 / 10 : ℝ) ^ 2 := by gcongr
  have hX2 : ‖X‖ ^ 2 < (11 / 10 : ℝ) ^ 2 := by gcongr
  have hEX : ‖E₄ z‖ * ‖X‖ < (11 / 10 : ℝ) * (11 / 10) := by
    exact mul_lt_mul_of_nonneg hE hX (norm_nonneg _) (norm_nonneg _)
  have hfactor : ‖E₄ z‖ ^ 2 + ‖E₄ z‖ * ‖X‖ + ‖X‖ ^ 2 < 363 / 100 := by
    norm_num at hE2 hX2 hEX ⊢
    nlinarith
  have hproduct : ‖E₄ z - X‖ *
      (‖E₄ z‖ ^ 2 + ‖E₄ z‖ * ‖X‖ + ‖X‖ ^ 2) < 1 / 200000 := by
    have hm := mul_lt_mul_of_nonneg hd hfactor (norm_nonneg (E₄ z - X)) (by positivity)
    norm_num at hm ⊢
    nlinarith
  exact (norm_cube_sub_cube_le (E₄ z) X).trans_lt hproduct

lemma norm_E6_sq_sub_quadratic_sq_lt {z : ℍ} (hz : 5 / 4 < z.im) :
    ‖E₆ z ^ 2 - E6quadratic (Function.Periodic.qParam (1 : ℝ) (z : ℂ)) ^ 2‖ <
      1 / 16000 := by
  let Y := E6quadratic (Function.Periodic.qParam (1 : ℝ) (z : ℂ))
  have hE := norm_E6_lt_five_fourths hz
  have hY : ‖Y‖ < 6 / 5 := by simpa [Y] using norm_E6quadratic_lt hz
  have hd : ‖E₆ z - Y‖ < 1 / 40000 := by simpa [Y] using norm_E6_sub_quadratic_lt hz
  have hfactor : ‖E₆ z‖ + ‖Y‖ < 49 / 20 := by
    norm_num at hE hY ⊢
    nlinarith
  have hproduct : ‖E₆ z - Y‖ * (‖E₆ z‖ + ‖Y‖) < 1 / 16000 := by
    have hm := mul_lt_mul_of_nonneg hd hfactor (norm_nonneg (E₆ z - Y)) (by positivity)
    norm_num at hm ⊢
    nlinarith
  exact (norm_sq_sub_sq_le (E₆ z) Y).trans_lt hproduct

lemma quadratic_discriminant_identity (q : ℂ) :
    E4quadratic q ^ 3 - E6quadratic q ^ 2 =
      1728 * q * (1 - 24 * q + 98 * q ^ 2 + 64017 * q ^ 3 +
        1944000 * q ^ 4 + 5832000 * q ^ 5) := by
  simp only [E4quadratic, E6quadratic]
  ring

lemma norm_discriminant_polynomial_le (q : ℂ) :
    ‖1 - 24 * q + 98 * q ^ 2 + 64017 * q ^ 3 + 1944000 * q ^ 4 + 5832000 * q ^ 5‖ ≤
      1 + 24 * ‖q‖ + 98 * ‖q‖ ^ 2 + 64017 * ‖q‖ ^ 3 +
        1944000 * ‖q‖ ^ 4 + 5832000 * ‖q‖ ^ 5 := by
  have h1 : ‖1 - 24 * q‖ ≤ ‖(1 : ℂ)‖ + ‖24 * q‖ := norm_sub_le _ _
  have h2 : ‖1 - 24 * q + 98 * q ^ 2‖ ≤
      (‖(1 : ℂ)‖ + ‖24 * q‖) + ‖98 * q ^ 2‖ :=
    (norm_add_le _ _).trans (add_le_add_left h1 _)
  have h3 : ‖1 - 24 * q + 98 * q ^ 2 + 64017 * q ^ 3‖ ≤
      ((‖(1 : ℂ)‖ + ‖24 * q‖) + ‖98 * q ^ 2‖) + ‖64017 * q ^ 3‖ :=
    (norm_add_le _ _).trans (add_le_add_left h2 _)
  have h4 : ‖1 - 24 * q + 98 * q ^ 2 + 64017 * q ^ 3 + 1944000 * q ^ 4‖ ≤
      (((‖(1 : ℂ)‖ + ‖24 * q‖) + ‖98 * q ^ 2‖) + ‖64017 * q ^ 3‖) +
        ‖1944000 * q ^ 4‖ := (norm_add_le _ _).trans (add_le_add_left h3 _)
  have h5 : ‖1 - 24 * q + 98 * q ^ 2 + 64017 * q ^ 3 + 1944000 * q ^ 4 +
      5832000 * q ^ 5‖ ≤
      ((((‖(1 : ℂ)‖ + ‖24 * q‖) + ‖98 * q ^ 2‖) + ‖64017 * q ^ 3‖) +
        ‖1944000 * q ^ 4‖) + ‖5832000 * q ^ 5‖ :=
    (norm_add_le _ _).trans (add_le_add_left h4 _)
  simpa [norm_mul, norm_pow] using h5

lemma norm_quadratic_discriminant_lt {z : ℍ} (hz : 5 / 4 < z.im) :
    ‖E4quadratic (Function.Periodic.qParam (1 : ℝ) (z : ℂ)) ^ 3 -
      E6quadratic (Function.Periodic.qParam (1 : ℝ) (z : ℂ)) ^ 2‖ < 69 / 100 := by
  let q := Function.Periodic.qParam (1 : ℝ) (z : ℂ)
  let r := ‖q‖
  have hr : r < 1 / 2560 := by simpa [q, r] using qParam_norm_lt_one_div_2560 hz
  have hr0 : 0 ≤ r := norm_nonneg _
  have hr2 : r ^ 2 < (1 / 2560 : ℝ) ^ 2 := by gcongr
  have hr3 : r ^ 3 < (1 / 2560 : ℝ) ^ 3 := by gcongr
  have hr4 : r ^ 4 < (1 / 2560 : ℝ) ^ 4 := by gcongr
  have hr5 : r ^ 5 < (1 / 2560 : ℝ) ^ 5 := by gcongr
  have hP0 := norm_discriminant_polynomial_le q
  have hP :
      ‖1 - 24 * q + 98 * q ^ 2 + 64017 * q ^ 3 + 1944000 * q ^ 4 + 5832000 * q ^ 5‖ <
        101 / 100 := by
    change _ ≤ 1 + 24 * r + 98 * r ^ 2 + 64017 * r ^ 3 + 1944000 * r ^ 4 +
      5832000 * r ^ 5 at hP0
    norm_num at hr hr2 hr3 hr4 hr5 hP0 ⊢
    nlinarith
  rw [quadratic_discriminant_identity]
  simp only [norm_mul, Complex.norm_ofNat]
  change 1728 * r * ‖1 - 24 * q + 98 * q ^ 2 + 64017 * q ^ 3 + 1944000 * q ^ 4 +
    5832000 * q ^ 5‖ < 69 / 100
  have hm := mul_lt_mul_of_nonneg hr hP hr0 (norm_nonneg _)
  norm_num at hm ⊢
  nlinarith

lemma norm_E4_cube_sub_E6_sq_lt {z : ℍ} (hz : 5 / 4 < z.im) :
    ‖E₄ z ^ 3 - E₆ z ^ 2‖ < 7 / 10 := by
  let q := Function.Periodic.qParam (1 : ℝ) (z : ℂ)
  let X := E4quadratic q
  let Y := E6quadratic q
  have h0 : ‖X ^ 3 - Y ^ 2‖ < 69 / 100 := by
    simpa [q, X, Y] using norm_quadratic_discriminant_lt hz
  have h4 : ‖E₄ z ^ 3 - X ^ 3‖ < 1 / 200000 := by
    simpa [q, X] using norm_E4_cube_sub_quadratic_cube_lt hz
  have h6 : ‖E₆ z ^ 2 - Y ^ 2‖ < 1 / 16000 := by
    simpa [q, Y] using norm_E6_sq_sub_quadratic_sq_lt hz
  calc
    ‖E₄ z ^ 3 - E₆ z ^ 2‖ =
        ‖(X ^ 3 - Y ^ 2) + (E₄ z ^ 3 - X ^ 3) - (E₆ z ^ 2 - Y ^ 2)‖ := by
      congr 1
      ring
    _ ≤ ‖X ^ 3 - Y ^ 2‖ + ‖E₄ z ^ 3 - X ^ 3‖ + ‖E₆ z ^ 2 - Y ^ 2‖ := by
      exact (norm_sub_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
    _ < 7 / 10 := by norm_num at h0 h4 h6 ⊢; nlinarith

lemma E4_ne_zero_on_high_half_plane {z : ℍ} (hz : 5 / 4 < z.im) : E₄ z ≠ 0 := by
  intro hzero
  have h := norm_E4_sub_one_lt_one_tenth hz
  rw [hzero] at h
  norm_num at h

lemma E6_ne_zero_on_high_half_plane {z : ℍ} (hz : 5 / 4 < z.im) : E₆ z ≠ 0 := by
  intro hzero
  have h := norm_E6_sub_one_lt_one_fourth hz
  rw [hzero] at h
  norm_num at h

lemma E4_cube_sub_E6_sq_ne_zero (z : ℍ) : E₄ z ^ 3 - E₆ z ^ 2 ≠ 0 := by
  have hΔ := ModularForm.discriminant_ne_zero z
  rw [ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq] at hΔ
  exact div_ne_zero_iff.mp hΔ |>.1

lemma seven_tenths_lt_norm_E4_cube {z : ℍ} (hz : 5 / 4 < z.im) :
    7 / 10 < ‖E₄ z ^ 3‖ := by
  have hdev := norm_E4_sub_one_lt_one_tenth hz
  have hrev := norm_sub_norm_le (1 : ℂ) (E₄ z)
  rw [norm_sub_rev] at hrev
  have hnorm : 9 / 10 < ‖E₄ z‖ := by
    norm_num at hdev hrev ⊢
    nlinarith
  rw [norm_pow]
  have hcub : (9 / 10 : ℝ) ^ 3 < ‖E₄ z‖ ^ 3 := by gcongr
  norm_num at hcub ⊢
  nlinarith

def modularJ (z : ℍ) : ℂ := E₄ z ^ 3 / (E₄ z ^ 3 - E₆ z ^ 2)

lemma modularJ_ne_zero_on_high_half_plane {z : ℍ} (hz : 5 / 4 < z.im) : modularJ z ≠ 0 := by
  exact div_ne_zero (pow_ne_zero 3 (E4_ne_zero_on_high_half_plane hz))
    (E4_cube_sub_E6_sq_ne_zero z)

lemma modularJ_sub_one_ne_zero_on_high_half_plane {z : ℍ} (hz : 5 / 4 < z.im) :
    modularJ z - 1 ≠ 0 := by
  have hP := E4_cube_sub_E6_sq_ne_zero z
  have hE6 := E6_ne_zero_on_high_half_plane hz
  have heq : modularJ z - 1 = E₆ z ^ 2 / (E₄ z ^ 3 - E₆ z ^ 2) := by
    rw [modularJ]
    field_simp [hP]
    ring
  rw [heq]
  exact div_ne_zero (pow_ne_zero 2 hE6) hP

lemma norm_inv_modularJ_lt_one {z : ℍ} (hz : 5 / 4 < z.im) : ‖(modularJ z)⁻¹‖ < 1 := by
  have hnum := norm_E4_cube_sub_E6_sq_lt hz
  have hden := seven_tenths_lt_norm_E4_cube hz
  have hE4 := E4_ne_zero_on_high_half_plane hz
  rw [modularJ, inv_div, norm_div]
  exact (div_lt_one (norm_pos_iff.mpr (pow_ne_zero 3 hE4))).mpr (hnum.trans hden)

lemma normalizedDerivOfComplex_div (F G : ℍ → ℂ) (hF : MDiff F) (hG : MDiff G)
    (hG0 : ∀ z, G z ≠ 0) :
    D (F / G) = fun z ↦ (D F z * G z - F z * D G z) / G z ^ 2 := by
  ext z
  have hFz := UpperHalfPlane.mdifferentiableAt_iff.mp (hF z)
  have hGz := UpperHalfPlane.mdifferentiableAt_iff.mp (hG z)
  simp only [Derivative.normalizedDerivOfComplex]
  rw [show (F / G) ∘ ofComplex = (F ∘ ofComplex) / (G ∘ ofComplex) from rfl,
    deriv_div hFz hGz (by simpa [Function.comp_apply, ofComplex_apply] using hG0 z)]
  simp only [Function.comp_apply, ofComplex_apply]
  field_simp [hG0 z]

lemma normalizedDeriv_E4_cube :
    D ((E₄ : ℍ → ℂ) ^ 3) =
      fun z ↦ E₄ z ^ 2 * (E2 z * E₄ z - E₆ z) := by
  rw [Derivative.normalizedDerivOfComplex_pow (E₄ : ℍ → ℂ) 3 E₄.holo']
  ext z
  simp only [Pi.mul_apply, Pi.pow_apply]
  rw [congrFun ramanujan_E4 z]
  norm_num
  ring

lemma normalizedDeriv_E4_cube_sub_E6_sq :
    D ((E₄ : ℍ → ℂ) ^ 3 - (E₆ : ℍ → ℂ) ^ 2) =
      fun z ↦ E2 z * (E₄ z ^ 3 - E₆ z ^ 2) := by
  have h4 : MDiff (E₄ : ℍ → ℂ) := E₄.holo'
  have h6 : MDiff (E₆ : ℍ → ℂ) := E₆.holo'
  rw [Derivative.normalizedDerivOfComplex_sub ((E₄ : ℍ → ℂ) ^ 3)
      ((E₆ : ℍ → ℂ) ^ 2) (h4.pow 3) (h6.pow 2),
    Derivative.normalizedDerivOfComplex_pow (E₄ : ℍ → ℂ) 3 E₄.holo',
    Derivative.normalizedDerivOfComplex_pow (E₆ : ℍ → ℂ) 2 E₆.holo']
  ext z
  simp only [Pi.sub_apply, Pi.mul_apply, Pi.pow_apply]
  rw [congrFun ramanujan_E4 z, congrFun ramanujan_E6 z]
  norm_num
  ring

lemma normalized_logDeriv_E4_cube_sub_E6_sq (z : ℍ) :
    D ((E₄ : ℍ → ℂ) ^ 3 - (E₆ : ℍ → ℂ) ^ 2) z /
      (E₄ z ^ 3 - E₆ z ^ 2) = E2 z := by
  rw [congrFun normalizedDeriv_E4_cube_sub_E6_sq z]
  exact mul_div_cancel_right₀ _ (E4_cube_sub_E6_sq_ne_zero z)

lemma normalizedDeriv_discriminant :
    D (ModularForm.discriminant : ℍ → ℂ) =
      fun z ↦ E2 z * ModularForm.discriminant z := by
  let P : ℍ → ℂ := (E₄ : ℍ → ℂ) ^ 3 - (E₆ : ℍ → ℂ) ^ 2
  have hP : MDiff P := (E₄.holo'.pow 3).sub (E₆.holo'.pow 2)
  have hfun : (ModularForm.discriminant : ℍ → ℂ) = (1728 : ℂ)⁻¹ • P := by
    ext z
    rw [ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq]
    simp only [P, Pi.sub_apply, Pi.pow_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hDP : D P = fun z ↦ E2 z * (E₄ z ^ 3 - E₆ z ^ 2) := by
    simpa only [P] using normalizedDeriv_E4_cube_sub_E6_sq
  rw [hfun, Derivative.normalizedDerivOfComplex_smul (1728 : ℂ)⁻¹ P hP, hDP]
  ext z
  simp only [P, Pi.sub_apply, Pi.pow_apply, Pi.smul_apply, smul_eq_mul]
  ring

lemma normalized_logDeriv_discriminant (z : ℍ) :
    D (ModularForm.discriminant : ℍ → ℂ) z / ModularForm.discriminant z = E2 z := by
  rw [congrFun normalizedDeriv_discriminant z]
  exact mul_div_cancel_right₀ _ (ModularForm.discriminant_ne_zero z)

lemma normalizedDeriv_modularJ {z : ℍ} (hz : 5 / 4 < z.im) :
    D modularJ z = -modularJ z * E₆ z / E₄ z := by
  let A : ℍ → ℂ := (E₄ : ℍ → ℂ) ^ 3
  let P : ℍ → ℂ := (E₄ : ℍ → ℂ) ^ 3 - (E₆ : ℍ → ℂ) ^ 2
  have hA : MDiff A := E₄.holo'.pow 3
  have hP : MDiff P := (E₄.holo'.pow 3).sub (E₆.holo'.pow 2)
  have hP0 : ∀ w, P w ≠ 0 := E4_cube_sub_E6_sq_ne_zero
  have hquot := congrFun (normalizedDerivOfComplex_div A P hA hP hP0) z
  have hDA := congrFun normalizedDeriv_E4_cube z
  have hDP := congrFun normalizedDeriv_E4_cube_sub_E6_sq z
  have hE4 := E4_ne_zero_on_high_half_plane hz
  change D (A / P) z = -((A / P) z) * E₆ z / E₄ z
  rw [hquot, hDA, hDP]
  dsimp only [A, P]
  simp only [Pi.div_apply, Pi.pow_apply, Pi.sub_apply]
  field_simp [hP0 z, hE4]
  ring

end

set_option warningAsError true

open UpperHalfPlane Real Complex Filter Function MatrixGroups OnePoint
open ModularForm EisensteinSeries
open scoped Manifold ModularForm MatrixGroups Topology

noncomputable section

def e4Q : ℂ → ℂ := cuspFunction 1 (E₄ : ℍ → ℂ)

def e6Q : ℂ → ℂ := cuspFunction 1 (E₆ : ℍ → ℂ)

def zQ : ℂ → ℂ := (e4Q ^ 3 - e6Q ^ 2) / e4Q ^ 3

lemma analyticOnNhd_e4Q : AnalyticOnNhd ℂ e4Q (Metric.ball 0 1) := by
  refine DifferentiableOn.analyticOnNhd ?_ Metric.isOpen_ball
  intro q hq
  exact (ModularFormClass.differentiableAt_cuspFunction E₄ one_pos
    one_mem_strictPeriods_SL
    (by simpa [e4Q, mem_ball_zero_iff] using hq)).differentiableWithinAt

lemma analyticOnNhd_e6Q : AnalyticOnNhd ℂ e6Q (Metric.ball 0 1) := by
  refine DifferentiableOn.analyticOnNhd ?_ Metric.isOpen_ball
  intro q hq
  exact (ModularFormClass.differentiableAt_cuspFunction E₆ one_pos
    one_mem_strictPeriods_SL
    (by simpa [e6Q, mem_ball_zero_iff] using hq)).differentiableWithinAt

lemma analyticAt_e4Q : AnalyticAt ℂ e4Q 0 := by
  simpa only [e4Q] using
    (ModularFormClass.analyticAt_cuspFunction_zero E₄ one_pos one_mem_strictPeriods_SL)

lemma analyticAt_e6Q : AnalyticAt ℂ e6Q 0 := by
  simpa only [e6Q] using
    (ModularFormClass.analyticAt_cuspFunction_zero E₆ one_pos one_mem_strictPeriods_SL)

lemma e4Q_zero : e4Q 0 = 1 := by
  have h := EisensteinSeries.E_qExpansion_coeff_zero (k := 4) (by norm_num)
    (by decide +kernel)
  rw [UpperHalfPlane.qExpansion_coeff] at h
  norm_num [e4Q] at h ⊢
  exact h

lemma e6Q_zero : e6Q 0 = 1 := by
  have h := EisensteinSeries.E_qExpansion_coeff_zero (k := 6) (by norm_num)
    (by decide +kernel)
  rw [UpperHalfPlane.qExpansion_coeff] at h
  norm_num [e6Q] at h ⊢
  exact h

lemma deriv_e4Q_zero : deriv e4Q 0 = 240 := by
  have h := ModularForm.E₄_qExpansion_coeff_one
  rw [UpperHalfPlane.qExpansion_coeff] at h
  norm_num [e4Q] at h ⊢
  exact h

lemma deriv_e6Q_zero : deriv e6Q 0 = -504 := by
  have h := ModularForm.E₆_qExpansion_coeff_one
  rw [UpperHalfPlane.qExpansion_coeff] at h
  norm_num [e6Q] at h ⊢
  exact h

lemma e4Q_qParam (τ : ℍ) :
    e4Q (Function.Periodic.qParam (1 : ℝ) (τ : ℂ)) = E₄ τ := by
  simpa only [e4Q] using
    (SlashInvariantFormClass.eq_cuspFunction E₄ τ one_mem_strictPeriods_SL one_ne_zero)

lemma e6Q_qParam (τ : ℍ) :
    e6Q (Function.Periodic.qParam (1 : ℝ) (τ : ℂ)) = E₆ τ := by
  simpa only [e6Q] using
    (SlashInvariantFormClass.eq_cuspFunction E₆ τ one_mem_strictPeriods_SL one_ne_zero)

lemma e4Q_ne_zero_eventually : ∀ᶠ q in nhds (0 : ℂ), e4Q q ≠ 0 := by
  exact analyticAt_e4Q.continuousAt.eventually_ne (by rw [e4Q_zero]; norm_num)

lemma exists_e4Q_nonzero_ball :
    ∃ ε > 0, ∀ {q : ℂ}, ‖q‖ < ε → e4Q q ≠ 0 := by
  rcases Metric.eventually_nhds_iff.mp e4Q_ne_zero_eventually with ⟨ε, hε, h⟩
  refine ⟨ε, hε, fun {q} hq ↦ h ?_⟩
  simpa only [dist_zero_right] using hq

lemma analyticAt_zQ : AnalyticAt ℂ zQ 0 := by
  have hden : (e4Q ^ 3) 0 ≠ 0 := by simp [Pi.pow_apply, e4Q_zero]
  simpa only [zQ] using
    ((analyticAt_e4Q.pow 3).sub (analyticAt_e6Q.pow 2)).div
      (analyticAt_e4Q.pow 3) hden

lemma exists_zQ_analytic_ball :
    ∃ ε > 0, AnalyticOnNhd ℂ zQ (Metric.ball 0 ε) :=
  analyticAt_zQ.exists_ball_analyticOnNhd

lemma zQ_zero : zQ 0 = 0 := by
  simp [zQ, Pi.div_apply, Pi.sub_apply, Pi.pow_apply, e4Q_zero, e6Q_zero]

lemma zQ_qParam (τ : ℍ) :
    zQ (Function.Periodic.qParam (1 : ℝ) (τ : ℂ)) =
      (E₄ τ ^ 3 - E₆ τ ^ 2) / E₄ τ ^ 3 := by
  simp [zQ, Pi.div_apply, Pi.sub_apply, Pi.pow_apply, e4Q_qParam, e6Q_qParam]

lemma zQ_qParam_eq_inv_J (τ : ℍ) :
    zQ (Function.Periodic.qParam (1 : ℝ) (τ : ℂ)) =
      (E₄ τ ^ 3 / (E₄ τ ^ 3 - E₆ τ ^ 2))⁻¹ := by
  rw [zQ_qParam]
  exact (inv_div _ _).symm

lemma hasDerivAt_e4Q_zero : HasDerivAt e4Q 240 0 := by
  simpa only [deriv_e4Q_zero] using analyticAt_e4Q.differentiableAt.hasDerivAt

lemma hasDerivAt_e6Q_zero : HasDerivAt e6Q (-504) 0 := by
  simpa only [deriv_e6Q_zero] using analyticAt_e6Q.differentiableAt.hasDerivAt

lemma hasDerivAt_zQ_zero : HasDerivAt zQ 1728 0 := by
  have hden : (e4Q ^ 3) 0 ≠ 0 := by simp [Pi.pow_apply, e4Q_zero]
  have hz := (((hasDerivAt_e4Q_zero.pow 3).sub (hasDerivAt_e6Q_zero.pow 2)).div
    (hasDerivAt_e4Q_zero.pow 3) hden)
  simp [Pi.sub_apply, Pi.pow_apply, e4Q_zero, e6Q_zero] at hz
  norm_num at hz ⊢
  exact hz

lemma deriv_zQ_zero : deriv zQ 0 = 1728 := hasDerivAt_zQ_zero.deriv

lemma deriv_zQ_zero_ne : deriv zQ 0 ≠ 0 := by
  rw [deriv_zQ_zero]
  norm_num

def zQLocalInverse : ℂ → ℂ :=
  analyticAt_zQ.hasStrictDerivAt.localInverse zQ (deriv zQ 0) 0 deriv_zQ_zero_ne

def zQOpenLocal : OpenPartialHomeomorph ℂ ℂ :=
  (analyticAt_zQ.hasStrictDerivAt.hasStrictFDerivAt_equiv deriv_zQ_zero_ne)
    |>.toOpenPartialHomeomorph zQ

lemma zQLocalInverse_eq_zQOpenLocal_symm : zQLocalInverse = zQOpenLocal.symm := rfl

lemma zQOpenLocal_source_open : IsOpen zQOpenLocal.source := zQOpenLocal.open_source

lemma zQOpenLocal_target_open : IsOpen zQOpenLocal.target := zQOpenLocal.open_target

lemma zero_mem_zQOpenLocal_source : (0 : ℂ) ∈ zQOpenLocal.source := by
  simpa only [zQOpenLocal] using
    (analyticAt_zQ.hasStrictDerivAt.hasStrictFDerivAt_equiv deriv_zQ_zero_ne)
      |>.mem_toOpenPartialHomeomorph_source

lemma zero_mem_zQOpenLocal_target : (0 : ℂ) ∈ zQOpenLocal.target := by
  have h :=
    (analyticAt_zQ.hasStrictDerivAt.hasStrictFDerivAt_equiv deriv_zQ_zero_ne)
      |>.image_mem_toOpenPartialHomeomorph_target
  simpa only [zQOpenLocal, zQ_zero] using h

lemma zQOpenLocal_left_inv {q : ℂ} (hq : q ∈ zQOpenLocal.source) :
    zQLocalInverse (zQ q) = q := by
  rw [zQLocalInverse_eq_zQOpenLocal_symm]
  exact zQOpenLocal.left_inv hq

lemma zQOpenLocal_right_inv {w : ℂ} (hw : w ∈ zQOpenLocal.target) :
    zQ (zQLocalInverse w) = w := by
  rw [zQLocalInverse_eq_zQOpenLocal_symm]
  exact zQOpenLocal.right_inv hw

lemma analyticAt_zQLocalInverse : AnalyticAt ℂ zQLocalInverse 0 := by
  simpa only [zQLocalInverse, zQ_zero] using
    analyticAt_zQ.analyticAt_localInverse deriv_zQ_zero_ne

lemma hasStrictDerivAt_zQLocalInverse :
    HasStrictDerivAt zQLocalInverse (1728 : ℂ)⁻¹ 0 := by
  simpa only [zQLocalInverse, zQ_zero, deriv_zQ_zero] using
    analyticAt_zQ.hasStrictDerivAt.to_localInverse deriv_zQ_zero_ne

lemma deriv_zQLocalInverse_zero : deriv zQLocalInverse 0 = (1728 : ℂ)⁻¹ :=
  hasStrictDerivAt_zQLocalInverse.hasDerivAt.deriv

lemma zQLocalInverse_eventually_left :
    ∀ᶠ q in nhds (0 : ℂ), zQLocalInverse (zQ q) = q := by
  simpa only [zQLocalInverse] using
    analyticAt_zQ.hasStrictDerivAt.eventually_left_inverse deriv_zQ_zero_ne

lemma zQLocalInverse_eventually_right :
    ∀ᶠ w in nhds (0 : ℂ), zQ (zQLocalInverse w) = w := by
  simpa only [zQLocalInverse, zQ_zero] using
    analyticAt_zQ.hasStrictDerivAt.eventually_right_inverse deriv_zQ_zero_ne

lemma zQLocalInverse_zero : zQLocalInverse 0 = 0 := by
  simpa only [zQ_zero] using zQLocalInverse_eventually_left.self_of_nhds

end
noncomputable section

open Set SlashAction

local notation "D" => Derivative.normalizedDerivOfComplex

def e4Pull : ℂ → ℂ := e4Q ∘ zQLocalInverse

lemma e4Pull_zero : e4Pull 0 = 1 := by
  simp [e4Pull, zQLocalInverse_zero, e4Q_zero]

lemma analyticAt_e4Pull : AnalyticAt ℂ e4Pull 0 := by
  simpa only [e4Pull] using
    analyticAt_e4Q.comp_of_eq analyticAt_zQLocalInverse zQLocalInverse_zero

lemma hasDerivAt_e4Pull_zero : HasDerivAt e4Pull (5 / 36 : ℂ) 0 := by
  have hout := hasDerivAt_e4Q_zero
  rw [← zQLocalInverse_zero] at hout
  have h := hout.comp (0 : ℂ) hasStrictDerivAt_zQLocalInverse.hasDerivAt
  have h' : HasDerivAt e4Pull ((240 : ℂ) * (1728 : ℂ)⁻¹) 0 := by
    simpa only [e4Pull] using h
  norm_num at h' ⊢
  exact h'

lemma deriv_e4Pull_zero : deriv e4Pull 0 = (5 / 36 : ℂ) :=
  hasDerivAt_e4Pull_zero.deriv

def fourthPower (v : ℂ) : ℂ := v ^ 4

lemma hasDerivAt_fourthPower_one : HasDerivAt fourthPower 4 1 := by
  change HasDerivAt (fun v : ℂ ↦ v ^ 4) 4 1
  simpa using hasDerivAt_pow 4 (1 : ℂ)

lemma analyticAt_fourthPower_one : AnalyticAt ℂ fourthPower 1 := by
  apply (DifferentiableOn.analyticOnNhd (s := Set.univ) (f := fourthPower))
  · intro v hv
    change DifferentiableWithinAt ℂ (fun u : ℂ ↦ u ^ 4) Set.univ v
    fun_prop
  · exact isOpen_univ
  · exact Set.mem_univ 1

lemma deriv_fourthPower_one : deriv fourthPower 1 = 4 :=
  hasDerivAt_fourthPower_one.deriv

lemma deriv_fourthPower_one_ne : deriv fourthPower 1 ≠ 0 := by
  rw [deriv_fourthPower_one]
  norm_num

def fourthRootLocalInverse : ℂ → ℂ :=
  analyticAt_fourthPower_one.hasStrictDerivAt.localInverse fourthPower
    (deriv fourthPower 1) 1 deriv_fourthPower_one_ne

def fourthPowerOpenLocal : OpenPartialHomeomorph ℂ ℂ :=
  (analyticAt_fourthPower_one.hasStrictDerivAt.hasStrictFDerivAt_equiv
    deriv_fourthPower_one_ne).toOpenPartialHomeomorph fourthPower

lemma fourthRootLocalInverse_eq_fourthPowerOpenLocal_symm :
    fourthRootLocalInverse = fourthPowerOpenLocal.symm := rfl

lemma one_mem_fourthPowerOpenLocal_target :
    (1 : ℂ) ∈ fourthPowerOpenLocal.target := by
  have h :=
    (analyticAt_fourthPower_one.hasStrictDerivAt.hasStrictFDerivAt_equiv
      deriv_fourthPower_one_ne).image_mem_toOpenPartialHomeomorph_target
  simpa [fourthPowerOpenLocal, fourthPower] using h

lemma analyticAt_fourthRootLocalInverse :
    AnalyticAt ℂ fourthRootLocalInverse 1 := by
  simpa [fourthRootLocalInverse, fourthPower] using
    analyticAt_fourthPower_one.analyticAt_localInverse
      deriv_fourthPower_one_ne

lemma fourthRootLocalInverse_one : fourthRootLocalInverse 1 = 1 := by
  have h :=
    (analyticAt_fourthPower_one.hasStrictDerivAt.eventually_left_inverse
      deriv_fourthPower_one_ne).self_of_nhds
  simpa [fourthRootLocalInverse, fourthPower] using h

lemma hasStrictDerivAt_fourthRootLocalInverse :
    HasStrictDerivAt fourthRootLocalInverse (4 : ℂ)⁻¹ 1 := by
  simpa [fourthRootLocalInverse, fourthPower, deriv_fourthPower_one] using
    analyticAt_fourthPower_one.hasStrictDerivAt.to_localInverse
      deriv_fourthPower_one_ne

def root4 : ℂ → ℂ := fourthRootLocalInverse ∘ e4Pull

lemma root4_zero : root4 0 = 1 := by
  simp [root4, e4Pull_zero, fourthRootLocalInverse_one]

lemma analyticAt_root4 : AnalyticAt ℂ root4 0 := by
  simpa only [root4] using
    analyticAt_fourthRootLocalInverse.comp_of_eq analyticAt_e4Pull e4Pull_zero

lemma hasDerivAt_root4_zero : HasDerivAt root4 (5 / 144 : ℂ) 0 := by
  have hout := hasStrictDerivAt_fourthRootLocalInverse.hasDerivAt
  rw [← e4Pull_zero] at hout
  have h := hout.comp (0 : ℂ) hasDerivAt_e4Pull_zero
  have h' : HasDerivAt root4 ((4 : ℂ)⁻¹ * (5 / 36 : ℂ)) 0 := by
    simpa only [root4] using h
  norm_num at h' ⊢
  exact h'

lemma deriv_root4_zero : deriv root4 0 = (5 / 144 : ℂ) :=
  hasDerivAt_root4_zero.deriv

lemma e6Q_ne_zero_eventually : ∀ᶠ q in nhds (0 : ℂ), e6Q q ≠ 0 := by
  exact analyticAt_e6Q.continuousAt.eventually_ne (by rw [e6Q_zero]; norm_num)

def zQGood (w : ℂ) : Prop :=
  w ∈ zQOpenLocal.target ∧
  ‖w‖ < 1 ∧
  zQLocalInverse w ∈ Metric.ball 0 1 ∧
  e4Q (zQLocalInverse w) ≠ 0 ∧
  e6Q (zQLocalInverse w) ≠ 0 ∧
  zQ (zQLocalInverse w) = w ∧
  e4Pull w ∈ fourthPowerOpenLocal.target ∧
  AnalyticAt ℂ zQLocalInverse w ∧
  AnalyticAt ℂ e4Pull w ∧
  AnalyticAt ℂ root4 w

lemma zQGood_eventually : ∀ᶠ w in nhds (0 : ℂ), zQGood w := by
  have htarget : ∀ᶠ w in nhds (0 : ℂ), w ∈ zQOpenLocal.target :=
    zQOpenLocal_target_open.eventually_mem zero_mem_zQOpenLocal_target
  have hunit : ∀ᶠ w in nhds (0 : ℂ), ‖w‖ < 1 := by
    simpa only [mem_ball_zero_iff] using
      Metric.isOpen_ball.eventually_mem (Metric.mem_ball_self one_pos :
        (0 : ℂ) ∈ Metric.ball 0 1)
  have hinv_tendsto : Tendsto zQLocalInverse (nhds (0 : ℂ)) (nhds 0) := by
    have h := analyticAt_zQLocalInverse.continuousAt.tendsto
    rw [zQLocalInverse_zero] at h
    exact h
  have hinv_unit :
      ∀ᶠ w in nhds (0 : ℂ), zQLocalInverse w ∈ Metric.ball 0 1 :=
    hinv_tendsto.eventually <|
      Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self one_pos)
  have he4_ne : ∀ᶠ w in nhds (0 : ℂ), e4Q (zQLocalInverse w) ≠ 0 :=
    hinv_tendsto.eventually e4Q_ne_zero_eventually
  have he6_ne : ∀ᶠ w in nhds (0 : ℂ), e6Q (zQLocalInverse w) ≠ 0 :=
    hinv_tendsto.eventually e6Q_ne_zero_eventually
  have hpull_target :
      ∀ᶠ w in nhds (0 : ℂ), e4Pull w ∈ fourthPowerOpenLocal.target := by
    have ht : fourthPowerOpenLocal.target ∈ nhds (1 : ℂ) :=
      fourthPowerOpenLocal.open_target.mem_nhds one_mem_fourthPowerOpenLocal_target
    have hpull_tendsto : Tendsto e4Pull (nhds (0 : ℂ)) (nhds 1) := by
      have h := analyticAt_e4Pull.continuousAt.tendsto
      rw [e4Pull_zero] at h
      exact h
    exact hpull_tendsto.eventually ht
  filter_upwards [htarget, hunit, hinv_unit, he4_ne, he6_ne,
    zQLocalInverse_eventually_right, hpull_target,
    analyticAt_zQLocalInverse.eventually_analyticAt,
    analyticAt_e4Pull.eventually_analyticAt,
    analyticAt_root4.eventually_analyticAt] with w hwTarget hwUnit hwInvUnit
      hwE4 hwE6 hright hpTarget hinv hpull hroot
  exact ⟨hwTarget, hwUnit, hwInvUnit, hwE4, hwE6, hright, hpTarget,
    hinv, hpull, hroot⟩

lemma exists_zQTargetRadius :
    ∃ r > 0, ∀ {w : ℂ}, ‖w‖ < r → zQGood w := by
  rcases Metric.eventually_nhds_iff.mp zQGood_eventually with ⟨r, hr, h⟩
  refine ⟨r, hr, fun {w} hw ↦ h ?_⟩
  simpa only [dist_zero_right] using hw

noncomputable def zQTargetRadius : ℝ := Classical.choose exists_zQTargetRadius

lemma zQTargetRadius_pos : 0 < zQTargetRadius :=
  (Classical.choose_spec exists_zQTargetRadius).1

def zQTarget : Set ℂ := Metric.ball 0 zQTargetRadius

lemma zQTarget_open : IsOpen zQTarget := Metric.isOpen_ball

lemma zero_mem_zQTarget : (0 : ℂ) ∈ zQTarget := by
  exact Metric.mem_ball_self zQTargetRadius_pos

lemma zQTarget_good {w : ℂ} (hw : w ∈ zQTarget) : zQGood w := by
  apply (Classical.choose_spec exists_zQTargetRadius).2
  simpa [zQTarget, zQTargetRadius, mem_ball_zero_iff] using hw

lemma zQTarget_subset_openLocal_target : zQTarget ⊆ zQOpenLocal.target := by
  intro w hw
  exact (zQTarget_good hw).1

lemma zQTarget_norm_lt_one {w : ℂ} (hw : w ∈ zQTarget) : ‖w‖ < 1 :=
  (zQTarget_good hw).2.1

lemma zQTarget_inverse_mem_unitBall {w : ℂ} (hw : w ∈ zQTarget) :
    zQLocalInverse w ∈ Metric.ball 0 1 :=
  (zQTarget_good hw).2.2.1

lemma zQTarget_e4Q_ne_zero {w : ℂ} (hw : w ∈ zQTarget) :
    e4Q (zQLocalInverse w) ≠ 0 := by
  rcases zQTarget_good hw with ⟨_, _, _, h, _⟩
  exact h

lemma zQTarget_e6Q_ne_zero {w : ℂ} (hw : w ∈ zQTarget) :
    e6Q (zQLocalInverse w) ≠ 0 := by
  rcases zQTarget_good hw with ⟨_, _, _, _, h, _⟩
  exact h

lemma zQTarget_right_inv {w : ℂ} (hw : w ∈ zQTarget) :
    zQ (zQLocalInverse w) = w := by
  rcases zQTarget_good hw with ⟨_, _, _, _, _, h, _⟩
  exact h

lemma zQTarget_inverse_mem_source {w : ℂ} (hw : w ∈ zQTarget) :
    zQLocalInverse w ∈ zQOpenLocal.source := by
  rw [zQLocalInverse_eq_zQOpenLocal_symm]
  exact zQOpenLocal.map_target (zQTarget_subset_openLocal_target hw)

lemma analyticOnNhd_e4Pull_zQTarget : AnalyticOnNhd ℂ e4Pull zQTarget := by
  intro w hw
  rcases zQTarget_good hw with ⟨_, _, _, _, _, _, _, _, h, _⟩
  exact h

lemma analyticOnNhd_root4_zQTarget : AnalyticOnNhd ℂ root4 zQTarget := by
  intro w hw
  rcases zQTarget_good hw with ⟨_, _, _, _, _, _, _, _, _, h⟩
  exact h

lemma analyticOnNhd_zQLocalInverse_zQTarget :
    AnalyticOnNhd ℂ zQLocalInverse zQTarget := by
  intro w hw
  rcases zQTarget_good hw with ⟨_, _, _, _, _, _, _, h, _⟩
  exact h

lemma root4_pow_four {w : ℂ} (hw : w ∈ zQTarget) :
    root4 w ^ 4 = e4Pull w := by
  rw [root4, Function.comp_apply, fourthRootLocalInverse_eq_fourthPowerOpenLocal_symm]
  exact fourthPowerOpenLocal.right_inv
    (by
      rcases zQTarget_good hw with ⟨_, _, _, _, _, _, h, _⟩
      exact h)

def zQSource : Set ℂ := zQOpenLocal.source ∩ zQ ⁻¹' zQTarget

lemma zQSource_open : IsOpen zQSource := by
  simpa [zQSource, zQOpenLocal] using
    zQOpenLocal.isOpen_inter_preimage zQTarget_open

lemma zero_mem_zQSource : (0 : ℂ) ∈ zQSource := by
  refine ⟨zero_mem_zQOpenLocal_source, ?_⟩
  change zQ 0 ∈ zQTarget
  rw [zQ_zero]
  exact zero_mem_zQTarget

lemma zQSource_subset_openLocal_source : zQSource ⊆ zQOpenLocal.source :=
  fun _ h ↦ h.1

lemma zQ_mapsTo_target : Set.MapsTo zQ zQSource zQTarget := by
  intro q hq
  exact hq.2

lemma zQSource_left_inv {q : ℂ} (hq : q ∈ zQSource) :
    zQLocalInverse (zQ q) = q :=
  zQOpenLocal_left_inv hq.1

lemma normalizedDeriv_D2 (g : SL(2, ℤ)) (z : ℍ) :
    D (D2 g) z = -(g 1 0 : ℂ) ^ 2 / denom g z ^ 2 := by
  have hz : denom g z ≠ 0 := UpperHalfPlane.denom_ne_zero g z
  have hderiv : deriv ((D2 g) ∘ ofComplex) z =
      deriv (fun w ↦ (2 * π * Complex.I * (g 1 0 : ℂ)) / denom g w) z := by
    apply Filter.EventuallyEq.deriv_eq
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds z.im_pos] with w hw
    simp only [Function.comp_apply, ofComplex_apply_of_im_pos hw,
      EisensteinSeries.D2]
  simp only [Derivative.normalizedDerivOfComplex, hderiv, div_eq_mul_inv,
    ← zpow_neg_one]
  rw [deriv_const_mul _
      (UpperHalfPlane.hasDerivAt_denom_zpow g (-1) z).differentiableAt,
    UpperHalfPlane.deriv_denom_zpow g (-1) z]
  simp only [Int.reduceNeg, Int.reduceSub, zpow_neg_one]
  field_simp
  simp
  ring

lemma mdifferentiable_D2 (g : SL(2, ℤ)) : MDiff (D2 g) := fun z ↦ by
  rw [show D2 g =
    (fun z : ℍ ↦ (2 * π * Complex.I * (g 1 0 : ℂ)) / denom g z) from rfl]
  rw [show (fun z : ℍ ↦ (2 * π * Complex.I * (g 1 0 : ℂ)) / denom g z) =
      (fun z : ℍ ↦
        (2 * π * Complex.I * (g 1 0 : ℂ)) * denom g z ^ (-1 : ℤ)) by
    ext
    simp only [zpow_neg_one, div_eq_mul_inv]]
  have hc : MDiff (fun _ : ℍ ↦ (2 * π * Complex.I * (g 1 0 : ℂ))) :=
    mdifferentiable_const
  have h := hc.mul (UpperHalfPlane.mdifferentiable_denom_zpow g (-1))
  have heq :
      (fun z : ℍ ↦ (2 * π * Complex.I * (g 1 0 : ℂ)) * denom g z ^ (-1 : ℤ)) =
        (fun _ : ℍ ↦ (2 * π * Complex.I * (g 1 0 : ℂ))) *
          (fun z : ℍ ↦ denom g z ^ (-1 : ℤ)) := by
    ext
    rfl
  rw [heq]
  exact h z

lemma serreDerivative_E2_slash_invariant (g : SL(2, ℤ)) :
    Derivative.serreDerivative 1 E2 ∣[(4 : ℤ)] g =
      Derivative.serreDerivative 1 E2 := by
  have hserre12 : Derivative.serreDerivative 1 E2 =
      Derivative.serreDerivative 2 E2 + (1 / 12 : ℂ) • (E2 * E2) := by
    ext z
    simp only [Derivative.serreDerivative, Pi.add_apply, Pi.smul_apply,
      Pi.mul_apply, smul_eq_mul]
    ring
  have hequiv := Derivative.serreDerivative_slash_equivariant
    (k := (2 : ℤ)) E2_mdifferentiable (γ := g)
  have hE2slash := E2_slash_action g
  have hprod := ModularForm.mul_slash_SL2 (2 : ℤ) (2 : ℤ) g E2 E2
  ext z
  rw [hserre12]
  simp only [SlashAction.add_slash, Pi.add_apply, ModularForm.SL_smul_slash,
    Pi.smul_apply, smul_eq_mul]
  rw [show (Derivative.serreDerivative 2 E2 ∣[(4 : ℤ)] g) z =
        Derivative.serreDerivative 2 (E2 ∣[(2 : ℤ)] g) z by
          simpa using congrFun hequiv z,
      show ((E2 * E2) ∣[(4 : ℤ)] g) z =
        (E2 ∣[(2 : ℤ)] g) z * (E2 ∣[(2 : ℤ)] g) z by
          simpa using congrFun hprod z]
  set alpha := (1 : ℂ) / (2 * riemannZeta 2) with halpha
  have hE2slash_fun : E2 ∣[(2 : ℤ)] g = E2 - alpha • D2 g := by
    ext w
    simpa [alpha] using congrFun hE2slash w
  rw [hE2slash_fun]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  have hDlin : D (E2 - alpha • D2 g) z =
      D E2 z - alpha * D (D2 g) z := by
    have hAlphaD2 := (mdifferentiable_D2 g).const_smul alpha
    simp only [Derivative.normalizedDerivOfComplex_sub E2 _ E2_mdifferentiable
      hAlphaD2, Derivative.normalizedDerivOfComplex_smul alpha _
      (mdifferentiable_D2 g), Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  simp only [Derivative.serreDerivative, Pi.sub_apply, Pi.mul_apply,
    Pi.smul_apply, smul_eq_mul]
  rw [hDlin, normalizedDeriv_D2 g z]
  have halpha_val : alpha = 3 / π ^ 2 := by
    simp only [halpha, riemannZeta_two]
    field_simp
    ring
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [show D2 g z = (2 * π * Complex.I * (g 1 0 : ℂ)) / denom g z from rfl,
    halpha_val]
  field_simp [UpperHalfPlane.denom_ne_zero g z, hpi]
  ring_nf
  simp only [Complex.I_sq]
  ring

private lemma E2_periodic_comp_ofComplex_local :
    Periodic (E2 ∘ ofComplex) 1 := by
  intro w
  rcases lt_or_ge 0 w.im with hw | hw
  · have hw1 : 0 < (w + 1).im := by simpa using hw
    simp only [Function.comp_apply, ofComplex_apply_of_im_pos hw1,
      ofComplex_apply_of_im_pos hw]
    rw [E2_eq_tsum_cexp, E2_eq_tsum_cexp]
    congr 2
    apply tsum_congr
    intro n
    congr 2
    rw [show 2 * π * Complex.I * (w + 1) =
        2 * π * Complex.I * w + 2 * π * Complex.I by ring,
      Complex.exp_periodic]
  · have hw1 : (w + 1).im ≤ 0 := by simpa using hw
    simp [ofComplex_apply_of_im_nonpos hw1, ofComplex_apply_of_im_nonpos hw]

def e2Q : ℂ → ℂ := cuspFunction 1 E2

lemma analyticAt_e2Q : AnalyticAt ℂ e2Q 0 := by
  simpa only [e2Q] using
    analyticAt_cuspFunction_zero one_pos E2_periodic_comp_ofComplex_local
      E2_mdifferentiable isBoundedAtImInfty_E2

lemma analyticOnNhd_e2Q : AnalyticOnNhd ℂ e2Q (Metric.ball 0 1) := by
  refine DifferentiableOn.analyticOnNhd ?_ Metric.isOpen_ball
  intro q hq
  exact (differentiableAt_cuspFunction one_pos E2_periodic_comp_ofComplex_local
    E2_mdifferentiable isBoundedAtImInfty_E2
    (by simpa [e2Q, mem_ball_zero_iff] using hq)).differentiableWithinAt

lemma e2Q_zero : e2Q 0 = 1 := by
  let c : ℕ → ℂ := fun m ↦
    if m = 0 then 1 else -24 * ArithmeticFunction.sigma 1 m
  have hf : ∀ τ : ℍ, HasSum
      (fun m : ℕ ↦ c m • Function.Periodic.qParam (1 : ℝ) (τ : ℂ) ^ m)
      (E2 τ) := by
    intro τ
    simpa only [c, Function.Periodic.qParam, Complex.ofReal_one, div_one] using
      hasSum_qExpansion_E2 (z := τ)
  have h :=
    (hasFPowerSeriesOnBall_cuspFunction one_pos analyticAt_e2Q hf).coeff_zero
      (fun _ ↦ 1)
  simpa [FormalMultilinearSeries.ofScalars, c, e2Q] using h.symm

lemma e2Q_qParam (τ : ℍ) :
    e2Q (Function.Periodic.qParam (1 : ℝ) (τ : ℂ)) = E2 τ := by
  simpa only [e2Q] using
    (UpperHalfPlane.eq_cuspFunction τ one_ne_zero
      E2_periodic_comp_ofComplex_local)

lemma normalizedDeriv_E2_eq_q_mul_deriv_e2Q (z : ℍ) :
    D E2 z = Function.Periodic.qParam (1 : ℝ) (z : ℂ) *
      deriv e2Q (Function.Periodic.qParam (1 : ℝ) (z : ℂ)) := by
  have hqfun : Function.Periodic.qParam (1 : ℝ) =
      fun w : ℂ ↦ cexp (2 * π * Complex.I * w) := by
    ext w
    simp [Function.Periodic.qParam]
  have hq : HasDerivAt (Function.Periodic.qParam (1 : ℝ))
      (Function.Periodic.qParam (1 : ℝ) (z : ℂ) *
        (2 * π * Complex.I)) (z : ℂ) := by
    rw [hqfun]
    simpa [Function.comp_def, mul_assoc] using
      (Complex.hasDerivAt_exp (2 * π * Complex.I * (z : ℂ))).comp
        (z : ℂ) ((hasDerivAt_id (z : ℂ)).const_mul
          (2 * π * Complex.I))
  have hC : HasDerivAt e2Q
      (deriv e2Q (Function.Periodic.qParam (1 : ℝ) (z : ℂ)))
      (Function.Periodic.qParam (1 : ℝ) (z : ℂ)) := by
    have hnorm :
        ‖Function.Periodic.qParam (1 : ℝ) (z : ℂ)‖ < 1 := by
      simpa only [Nat.cast_one] using z.norm_qParam_lt_one 1
    simpa only [e2Q] using
      (differentiableAt_cuspFunction (h := (1 : ℝ)) one_pos
      E2_periodic_comp_ofComplex_local E2_mdifferentiable
      isBoundedAtImInfty_E2 hnorm).hasDerivAt
  have heq :
      (e2Q ∘ Function.Periodic.qParam (1 : ℝ)) =ᶠ[nhds (z : ℂ)]
        E2 ∘ ofComplex := by
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds z.im_pos] with w hw
    simpa [e2Q, Function.comp_apply, ofComplex_apply_of_im_pos hw] using
      UpperHalfPlane.eq_cuspFunction ⟨w, hw⟩ one_ne_zero
        E2_periodic_comp_ofComplex_local
  have hd : deriv (E2 ∘ ofComplex) (z : ℂ) =
      deriv e2Q (Function.Periodic.qParam (1 : ℝ) (z : ℂ)) *
        (Function.Periodic.qParam (1 : ℝ) (z : ℂ) *
          (2 * π * Complex.I)) := by
    simpa using ((hC.comp (z : ℂ) hq).congr_of_eventuallyEq heq.symm).deriv
  rw [Derivative.normalizedDerivOfComplex, hd]
  field_simp [two_pi_I_ne_zero]

lemma normalizedDeriv_E2_tendsto_zero :
    Tendsto (D E2) atImInfty (nhds 0) := by
  have hq : Tendsto
      (fun z : ℍ ↦ Function.Periodic.qParam (1 : ℝ) (z : ℂ))
      atImInfty (nhds 0) := qParam_tendsto_atImInfty one_pos
  have hd : Tendsto
      (fun z : ℍ ↦ deriv e2Q
        (Function.Periodic.qParam (1 : ℝ) (z : ℂ)))
      atImInfty (nhds (deriv e2Q 0)) :=
    analyticAt_e2Q.deriv.continuousAt.tendsto.comp hq
  convert hq.mul hd using 1
  · ext z
    exact normalizedDeriv_E2_eq_q_mul_deriv_e2Q z
  · simp

lemma E2_tendsto_one_local : Tendsto E2 atImInfty (nhds 1) := by
  rw [← e2Q_zero]
  have hq : Tendsto
      (fun z : ℍ ↦ Function.Periodic.qParam (1 : ℝ) (z : ℂ))
      atImInfty (nhds 0) := qParam_tendsto_atImInfty one_pos
  convert analyticAt_e2Q.continuousAt.tendsto.comp hq using 1
  ext z
  exact (e2Q_qParam z).symm

lemma serreDerivative_E2_isBoundedAtImInfty :
    IsBoundedAtImInfty (Derivative.serreDerivative 1 E2) := by
  have hD : IsBoundedAtImInfty (D E2) :=
    normalizedDeriv_E2_tendsto_zero.isBigO_one ℝ
  have hE2sq : IsBoundedAtImInfty (fun z : ℍ ↦ E2 z * E2 z) :=
    isBoundedAtImInfty_E2.mul isBoundedAtImInfty_E2
  have hconst : IsBoundedAtImInfty (fun _ : ℍ ↦ (12 : ℂ)⁻¹) :=
    Filter.const_boundedAtFilter _ _
  have hterm : IsBoundedAtImInfty
      (fun z : ℍ ↦ (1 : ℂ) * 12⁻¹ * E2 z * E2 z) := by
    have hprod := hconst.mul hE2sq
    change IsBoundedAtImInfty
      (fun z : ℍ ↦ (12 : ℂ)⁻¹ * (E2 z * E2 z)) at hprod
    simpa only [one_mul, mul_assoc] using hprod
  rw [isBoundedAtImInfty_iff] at hD hterm ⊢
  obtain ⟨MD, AD, hD⟩ := hD
  obtain ⟨MT, AT, hT⟩ := hterm
  refine ⟨MD + MT, max AD AT, fun z hz ↦ ?_⟩
  calc
    ‖Derivative.serreDerivative 1 E2 z‖
        ≤ ‖D E2 z‖ + ‖(1 : ℂ) * 12⁻¹ * E2 z * E2 z‖ := norm_sub_le _ _
    _ ≤ MD + MT := add_le_add
      (hD z (le_trans (le_max_left ..) hz))
      (hT z (le_trans (le_max_right ..) hz))

noncomputable def serreDerivativeE2ModularForm : ModularForm 𝒮ℒ 4 where
  toFun := Derivative.serreDerivative 1 E2
  slash_action_eq' A hA := by
    obtain ⟨g, rfl⟩ := hA
    exact serreDerivative_E2_slash_invariant g
  holo' := Derivative.serreDerivative_mdifferentiable 1 E2_mdifferentiable
  bdd_at_cusps' hc := by
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
    rw [OnePoint.isBoundedAt_iff_forall_SL2Z hc]
    intro g _
    exact (serreDerivative_E2_slash_invariant g).symm ▸
      serreDerivative_E2_isBoundedAtImInfty

lemma normalizedDeriv_eq_q_mul_deriv_cuspFunction_local {k : ℤ}
    (f : ModularForm 𝒮ℒ k) (z : ℍ) :
    D f z = Function.Periodic.qParam (1 : ℝ) (z : ℂ) *
      deriv (cuspFunction 1 f)
        (Function.Periodic.qParam (1 : ℝ) (z : ℂ)) := by
  have hper : Periodic (f ∘ ofComplex) 1 :=
    SlashInvariantFormClass.periodic_comp_ofComplex f one_mem_strictPeriods_SL
  have hqfun : Function.Periodic.qParam (1 : ℝ) =
      fun w : ℂ ↦ cexp (2 * π * Complex.I * w) := by
    ext w
    simp [Function.Periodic.qParam]
  have hq : HasDerivAt (Function.Periodic.qParam (1 : ℝ))
      (Function.Periodic.qParam (1 : ℝ) (z : ℂ) *
        (2 * π * Complex.I)) (z : ℂ) := by
    rw [hqfun]
    simpa [Function.comp_def, mul_assoc] using
      (Complex.hasDerivAt_exp (2 * π * Complex.I * (z : ℂ))).comp
        (z : ℂ) ((hasDerivAt_id (z : ℂ)).const_mul
          (2 * π * Complex.I))
  have hC : HasDerivAt (cuspFunction 1 f)
      (deriv (cuspFunction 1 f)
        (Function.Periodic.qParam (1 : ℝ) (z : ℂ)))
      (Function.Periodic.qParam (1 : ℝ) (z : ℂ)) := by
    have hnorm :
        ‖Function.Periodic.qParam (1 : ℝ) (z : ℂ)‖ < 1 := by
      simpa only [Nat.cast_one] using z.norm_qParam_lt_one 1
    exact (ModularFormClass.differentiableAt_cuspFunction f one_pos
      one_mem_strictPeriods_SL hnorm).hasDerivAt
  have heq :
      (cuspFunction 1 f ∘ Function.Periodic.qParam (1 : ℝ))
        =ᶠ[nhds (z : ℂ)] f ∘ ofComplex := by
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds z.im_pos] with w hw
    simpa [Function.comp_apply, ofComplex_apply_of_im_pos hw] using
      UpperHalfPlane.eq_cuspFunction (f := (f : ℍ → ℂ)) ⟨w, hw⟩
        one_ne_zero hper
  have hd : deriv (f ∘ ofComplex) (z : ℂ) =
      deriv (cuspFunction 1 f)
          (Function.Periodic.qParam (1 : ℝ) (z : ℂ)) *
        (Function.Periodic.qParam (1 : ℝ) (z : ℂ) *
          (2 * π * Complex.I)) := by
    simpa using ((hC.comp (z : ℂ) hq).congr_of_eventuallyEq heq.symm).deriv
  rw [Derivative.normalizedDerivOfComplex, hd]
  field_simp [two_pi_I_ne_zero]

lemma normalizedDeriv_tendsto_zero_local {k : ℤ}
    (f : ModularForm 𝒮ℒ k) :
    Tendsto (D f) atImInfty (nhds 0) := by
  have hq : Tendsto
      (fun z : ℍ ↦ Function.Periodic.qParam (1 : ℝ) (z : ℂ))
      atImInfty (nhds 0) := qParam_tendsto_atImInfty one_pos
  have hana : AnalyticAt ℂ (cuspFunction 1 f) 0 :=
    ModularFormClass.analyticAt_cuspFunction_zero f one_pos
      one_mem_strictPeriods_SL
  have hd : Tendsto
      (fun z : ℍ ↦ deriv (cuspFunction 1 f)
        (Function.Periodic.qParam (1 : ℝ) (z : ℂ)))
      atImInfty (nhds (deriv (cuspFunction 1 f) 0)) :=
    hana.deriv.continuousAt.tendsto.comp hq
  convert hq.mul hd using 1
  · ext z
    exact normalizedDeriv_eq_q_mul_deriv_cuspFunction_local f z
  · simp

lemma normalizedDeriv_isBoundedAtImInfty_local {k : ℤ}
    (f : ModularForm 𝒮ℒ k) : IsBoundedAtImInfty (D f) :=
  (normalizedDeriv_tendsto_zero_local f).isBigO_one ℝ

lemma serreDerivative_isBoundedAtImInfty_local {k : ℤ}
    (f : ModularForm 𝒮ℒ k) :
    IsBoundedAtImInfty (Derivative.serreDerivative (k : ℂ) f) := by
  have hD := normalizedDeriv_isBoundedAtImInfty_local f
  have hconst : IsBoundedAtImInfty (fun _ : ℍ ↦ (k : ℂ) * 12⁻¹) :=
    Filter.const_boundedAtFilter _ _
  have hterm : IsBoundedAtImInfty
      (fun z : ℍ ↦ ((k : ℂ) * 12⁻¹ * E2 z) * f z) :=
    (hconst.mul isBoundedAtImInfty_E2).mul
      (ModularFormClass.bdd_at_infty f)
  rw [isBoundedAtImInfty_iff] at hD hterm ⊢
  obtain ⟨MD, AD, hD⟩ := hD
  obtain ⟨MT, AT, hT⟩ := hterm
  refine ⟨MD + MT, max AD AT, fun z hz ↦ ?_⟩
  calc
    ‖Derivative.serreDerivative (k : ℂ) f z‖
        ≤ ‖D f z‖ + ‖(k : ℂ) * 12⁻¹ * E2 z * f z‖ := norm_sub_le _ _
    _ ≤ MD + MT := add_le_add
      (hD z (le_trans (le_max_left ..) hz))
      (hT z (le_trans (le_max_right ..) hz))

noncomputable def serreDerivativeModularFormLocal (k : ℤ)
    (f : ModularForm 𝒮ℒ k) : ModularForm 𝒮ℒ (k + 2) where
  toFun := Derivative.serreDerivative (k : ℂ) f
  slash_action_eq' A hA := by
    obtain ⟨g, rfl⟩ := hA
    exact Derivative.serreDerivative_slash_invariant f.holo'
      (f.slash_action_eq' _ ⟨g, rfl⟩)
  holo' := Derivative.serreDerivative_mdifferentiable (k : ℂ) f.holo'
  bdd_at_cusps' hc := by
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
    rw [OnePoint.isBoundedAt_iff_forall_SL2Z hc]
    intro g _
    have hslash :
        Derivative.serreDerivative (k : ℂ) (f : ℍ → ℂ) ∣[k + 2] g =
          Derivative.serreDerivative (k : ℂ) (f : ℍ → ℂ) :=
      Derivative.serreDerivative_slash_invariant f.holo'
        (f.slash_action_eq' _ ⟨g, rfl⟩)
    exact hslash.symm ▸ serreDerivative_isBoundedAtImInfty_local f

lemma E4_tendsto_one_local : Tendsto (E₄ : ℍ → ℂ) atImInfty (nhds 1) := by
  rw [← e4Q_zero]
  have hq : Tendsto
      (fun z : ℍ ↦ Function.Periodic.qParam (1 : ℝ) (z : ℂ))
      atImInfty (nhds 0) := qParam_tendsto_atImInfty one_pos
  convert analyticAt_e4Q.continuousAt.tendsto.comp hq using 1
  ext z
  exact (e4Q_qParam z).symm

lemma E6_tendsto_one_local : Tendsto (E₆ : ℍ → ℂ) atImInfty (nhds 1) := by
  rw [← e6Q_zero]
  have hq : Tendsto
      (fun z : ℍ ↦ Function.Periodic.qParam (1 : ℝ) (z : ℂ))
      atImInfty (nhds 0) := qParam_tendsto_atImInfty one_pos
  convert analyticAt_e6Q.continuousAt.tendsto.comp hq using 1
  ext z
  exact (e6Q_qParam z).symm

lemma serreDerivative_tendsto_neg_div_twelve_local {k : ℤ}
    (f : ModularForm 𝒮ℒ k)
    (hf : Tendsto (f : ℍ → ℂ) atImInfty (nhds 1)) :
    Tendsto (Derivative.serreDerivative (k : ℂ) f) atImInfty
      (nhds (-(k : ℂ) / 12)) := by
  have hterm : Tendsto
      (fun z : ℍ ↦ (k : ℂ) * 12⁻¹ * E2 z * f z) atImInfty
      (nhds ((k : ℂ) * 12⁻¹ * 1 * 1)) :=
    (tendsto_const_nhds.mul E2_tendsto_one_local).mul hf
  have ht := (normalizedDeriv_tendsto_zero_local f).sub hterm
  change Tendsto
    (fun z : ℍ ↦ D f z - (k : ℂ) * 12⁻¹ * E2 z * f z)
    atImInfty (nhds (-(k : ℂ) / 12))
  have hvalue : (0 : ℂ) - (k : ℂ) * 12⁻¹ * 1 * 1 =
      -(k : ℂ) / 12 := by ring
  rw [← hvalue]
  exact ht

lemma scalar_eq_of_tendsto_local {f g : ℍ → ℂ} {c L : ℂ}
    (hfun : ∀ z, f z = c * g z)
    (hf : Tendsto f atImInfty (nhds L))
    (hg : Tendsto g atImInfty (nhds 1)) : c = L := by
  have hcg : Tendsto (fun z ↦ c * g z) atImInfty (nhds c) := by
    simpa using tendsto_const_nhds.mul hg
  have heq : f =ᶠ[atImInfty] fun z ↦ c * g z :=
    Filter.Eventually.of_forall hfun
  exact tendsto_nhds_unique hcg (hf.congr' heq)

lemma serreDerivative_E2 :
    Derivative.serreDerivative 1 E2 =
      fun z ↦ -(1 / 12 : ℂ) * E₄ z := by
  let S : ModularForm 𝒮ℒ 4 := serreDerivativeE2ModularForm
  have hfin : Module.finrank ℂ (ModularForm 𝒮ℒ 4) = 1 :=
    Module.rank_eq_one_iff_finrank_eq_one.mp
      ModularForm.levelOne_weight_four_rank_one
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' E₄
    (E_ne_zero (by norm_num : 3 ≤ 4) ⟨2, rfl⟩)).mp hfin S
  have hfun : ∀ z : ℍ,
      Derivative.serreDerivative 1 E2 z = c * E₄ z := by
    intro z
    have hz := congrFun (congrArg DFunLike.coe hc) z
    dsimp [S, serreDerivativeE2ModularForm] at hz
    exact hz.symm
  have hterm : Tendsto (fun z : ℍ ↦ (12 : ℂ)⁻¹ * E2 z * E2 z)
      atImInfty (nhds ((12 : ℂ)⁻¹)) := by
    simpa only [Pi.mul_apply, mul_one] using
      (tendsto_const_nhds.mul E2_tendsto_one_local).mul
        E2_tendsto_one_local
  have hlim : Tendsto (Derivative.serreDerivative 1 E2) atImInfty
      (nhds (-(1 / 12 : ℂ))) := by
    have ht := normalizedDeriv_E2_tendsto_zero.sub hterm
    convert ht using 1
    · ext z
      simp only [Derivative.serreDerivative]
      ring
    · congr 1
      ring
  have hcval : c = -(1 / 12 : ℂ) :=
    scalar_eq_of_tendsto_local hfun hlim E4_tendsto_one_local
  ext z
  rw [hfun z, hcval]

lemma ramanujan_E2 : D E2 =
    fun z ↦ (E2 z ^ 2 - E₄ z) / 12 := by
  ext z
  calc
    D E2 z = Derivative.serreDerivative 1 E2 z +
        (1 : ℂ) * 12⁻¹ * E2 z * E2 z := by
      simp [Derivative.serreDerivative]
    _ = (E2 z ^ 2 - E₄ z) / 12 := by
      rw [congrFun serreDerivative_E2 z]
      ring

lemma serreDerivative_E4_local :
    Derivative.serreDerivative (4 : ℂ) (E₄ : ℍ → ℂ) =
      fun z ↦ -(1 / 3 : ℂ) * E₆ z := by
  let S : ModularForm 𝒮ℒ 6 := serreDerivativeModularFormLocal 4 E₄
  have hfin : Module.finrank ℂ (ModularForm 𝒮ℒ 6) = 1 :=
    Module.rank_eq_one_iff_finrank_eq_one.mp
      ModularForm.levelOne_weight_six_rank_one
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' E₆
    (E_ne_zero (by norm_num : 3 ≤ 6) ⟨3, rfl⟩)).mp hfin S
  have hfun : ∀ z : ℍ,
      Derivative.serreDerivative (4 : ℂ) E₄ z = c * E₆ z := by
    intro z
    have hz := congrFun (congrArg DFunLike.coe hc) z
    dsimp [S, serreDerivativeModularFormLocal] at hz
    exact hz.symm
  have hlim : Tendsto
      (Derivative.serreDerivative (4 : ℂ) (E₄ : ℍ → ℂ))
      atImInfty (nhds (-(1 / 3 : ℂ))) := by
    have h := serreDerivative_tendsto_neg_div_twelve_local E₄
      E4_tendsto_one_local
    norm_num at h
    convert h using 1
    ext z
    simp only [Derivative.serreDerivative]
    ring
  have hcval : c = -(1 / 3 : ℂ) :=
    scalar_eq_of_tendsto_local hfun hlim E6_tendsto_one_local
  ext z
  rw [hfun z, hcval]

lemma serreDerivative_E6_local :
    Derivative.serreDerivative (6 : ℂ) (E₆ : ℍ → ℂ) =
      fun z ↦ -(1 / 2 : ℂ) * (E₄ z * E₄ z) := by
  let E4sq : ModularForm 𝒮ℒ 8 := E₄.mul E₄
  let S : ModularForm 𝒮ℒ 8 := serreDerivativeModularFormLocal 6 E₆
  have hE4 : E₄ ≠ 0 := E_ne_zero (by norm_num : 3 ≤ 4) ⟨2, rfl⟩
  have hE4sq : E4sq ≠ 0 := by
    intro hs
    apply hE4
    ext z
    change E₄ z = 0
    have hz := congrFun (congrArg DFunLike.coe hs) z
    dsimp [E4sq] at hz
    exact mul_self_eq_zero.mp hz
  have hrank : Module.rank ℂ (ModularForm 𝒮ℒ 8) = 1 := by
    simpa [Nat.ModEq] using ModularForm.dimension_level_one 8 ⟨4, rfl⟩
  have hfin : Module.finrank ℂ (ModularForm 𝒮ℒ 8) = 1 :=
    Module.rank_eq_one_iff_finrank_eq_one.mp hrank
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' E4sq hE4sq).mp hfin S
  have hfun : ∀ z : ℍ, Derivative.serreDerivative (6 : ℂ) E₆ z =
      c * (E₄ z * E₄ z) := by
    intro z
    have hz := congrFun (congrArg DFunLike.coe hc) z
    dsimp [S, E4sq, serreDerivativeModularFormLocal] at hz
    exact hz.symm
  have hlim : Tendsto
      (Derivative.serreDerivative (6 : ℂ) (E₆ : ℍ → ℂ))
      atImInfty (nhds (-(1 / 2 : ℂ))) := by
    have h := serreDerivative_tendsto_neg_div_twelve_local E₆
      E6_tendsto_one_local
    norm_num at h
    convert h using 1
    ext z
    simp only [Derivative.serreDerivative]
    ring
  have hsq_lim : Tendsto (fun z : ℍ ↦ E₄ z * E₄ z) atImInfty
      (nhds 1) := by
    simpa using E4_tendsto_one_local.mul E4_tendsto_one_local
  have hcval : c = -(1 / 2 : ℂ) :=
    scalar_eq_of_tendsto_local hfun hlim hsq_lim
  ext z
  rw [hfun z, hcval]

lemma ramanujan_E4_local : D (E₄ : ℍ → ℂ) =
    fun z ↦ (E2 z * E₄ z - E₆ z) / 3 := by
  ext z
  calc
    D (E₄ : ℍ → ℂ) z =
        Derivative.serreDerivative (4 : ℂ) E₄ z +
          (4 : ℂ) * 12⁻¹ * E2 z * E₄ z := by
      simp [Derivative.serreDerivative]
    _ = (E2 z * E₄ z - E₆ z) / 3 := by
      rw [congrFun serreDerivative_E4_local z]
      ring

lemma ramanujan_E6_local : D (E₆ : ℍ → ℂ) =
    fun z ↦ (E2 z * E₆ z - E₄ z ^ 2) / 2 := by
  ext z
  calc
    D (E₆ : ℍ → ℂ) z =
        Derivative.serreDerivative (6 : ℂ) E₆ z +
          (6 : ℂ) * 12⁻¹ * E2 z * E₆ z := by
      simp [Derivative.serreDerivative]
    _ = (E2 z * E₆ z - E₄ z ^ 2) / 2 := by
      rw [congrFun serreDerivative_E6_local z]
      ring

lemma q_ramanujan_E2 {q : ℂ} (hq : q ∈ Metric.ball 0 1) :
    q * deriv e2Q q = (e2Q q ^ 2 - e4Q q) / 12 := by
  rcases eq_or_ne q 0 with rfl | hq0
  · simp [e2Q_zero, e4Q_zero]
  · have hnorm : ‖q‖ < 1 := by simpa [mem_ball_zero_iff] using hq
    let τ : ℍ := ⟨Function.Periodic.invQParam 1 q,
      Function.Periodic.im_invQParam_pos_of_norm_lt_one one_pos hnorm hq0⟩
    have hqparam : Function.Periodic.qParam (1 : ℝ) (τ : ℂ) = q := by
      exact Function.Periodic.qParam_right_inv one_ne_zero hq0
    calc
      q * deriv e2Q q = D E2 τ := by
        rw [← hqparam]
        exact (normalizedDeriv_E2_eq_q_mul_deriv_e2Q τ).symm
      _ = (E2 τ ^ 2 - E₄ τ) / 12 := congrFun ramanujan_E2 τ
      _ = (e2Q q ^ 2 - e4Q q) / 12 := by
        rw [← e2Q_qParam τ, ← e4Q_qParam τ, hqparam]

lemma q_ramanujan_E4 {q : ℂ} (hq : q ∈ Metric.ball 0 1) :
    q * deriv e4Q q = (e2Q q * e4Q q - e6Q q) / 3 := by
  rcases eq_or_ne q 0 with rfl | hq0
  · simp [e2Q_zero, e4Q_zero, e6Q_zero]
  · have hnorm : ‖q‖ < 1 := by simpa [mem_ball_zero_iff] using hq
    let τ : ℍ := ⟨Function.Periodic.invQParam 1 q,
      Function.Periodic.im_invQParam_pos_of_norm_lt_one one_pos hnorm hq0⟩
    have hqparam : Function.Periodic.qParam (1 : ℝ) (τ : ℂ) = q := by
      exact Function.Periodic.qParam_right_inv one_ne_zero hq0
    calc
      q * deriv e4Q q = D (E₄ : ℍ → ℂ) τ := by
        rw [← hqparam]
        simpa only [e4Q] using
          (normalizedDeriv_eq_q_mul_deriv_cuspFunction_local E₄ τ).symm
      _ = (E2 τ * E₄ τ - E₆ τ) / 3 :=
        congrFun ramanujan_E4_local τ
      _ = (e2Q q * e4Q q - e6Q q) / 3 := by
        rw [← e2Q_qParam τ, ← e4Q_qParam τ, ← e6Q_qParam τ,
          hqparam]

lemma q_ramanujan_E6 {q : ℂ} (hq : q ∈ Metric.ball 0 1) :
    q * deriv e6Q q = (e2Q q * e6Q q - e4Q q ^ 2) / 2 := by
  rcases eq_or_ne q 0 with rfl | hq0
  · simp [e2Q_zero, e4Q_zero, e6Q_zero]
  · have hnorm : ‖q‖ < 1 := by simpa [mem_ball_zero_iff] using hq
    let τ : ℍ := ⟨Function.Periodic.invQParam 1 q,
      Function.Periodic.im_invQParam_pos_of_norm_lt_one one_pos hnorm hq0⟩
    have hqparam : Function.Periodic.qParam (1 : ℝ) (τ : ℂ) = q := by
      exact Function.Periodic.qParam_right_inv one_ne_zero hq0
    calc
      q * deriv e6Q q = D (E₆ : ℍ → ℂ) τ := by
        rw [← hqparam]
        simpa only [e6Q] using
          (normalizedDeriv_eq_q_mul_deriv_cuspFunction_local E₆ τ).symm
      _ = (E2 τ * E₆ τ - E₄ τ ^ 2) / 2 :=
        congrFun ramanujan_E6_local τ
      _ = (e2Q q * e6Q q - e4Q q ^ 2) / 2 := by
        rw [← e2Q_qParam τ, ← e4Q_qParam τ, ← e6Q_qParam τ,
          hqparam]

lemma analyticAt_zQ_of_mem_unitBall {q : ℂ}
    (hq : q ∈ Metric.ball 0 1) (h4 : e4Q q ≠ 0) :
    AnalyticAt ℂ zQ q := by
  have hden : (e4Q ^ 3) q ≠ 0 := by
    simpa only [Pi.pow_apply] using pow_ne_zero 3 h4
  simpa only [zQ] using
    ((analyticOnNhd_e4Q q hq).pow 3).sub ((analyticOnNhd_e6Q q hq).pow 2)
      |>.div ((analyticOnNhd_e4Q q hq).pow 3) hden

lemma q_mul_deriv_zQ {q : ℂ} (hq : q ∈ Metric.ball 0 1)
    (h4 : e4Q q ≠ 0) :
    q * deriv zQ q = zQ q * e6Q q / e4Q q := by
  have h4der : HasDerivAt e4Q (deriv e4Q q) q :=
    (analyticOnNhd_e4Q q hq).differentiableAt.hasDerivAt
  have h6der : HasDerivAt e6Q (deriv e6Q q) q :=
    (analyticOnNhd_e6Q q hq).differentiableAt.hasDerivAt
  have hden : (e4Q ^ 3) q ≠ 0 := by
    simpa only [Pi.pow_apply] using pow_ne_zero 3 h4
  have hzder := ((h4der.pow 3).sub (h6der.pow 2)).div (h4der.pow 3) hden
  let dz : ℂ :=
      (((3 : ℂ) * e4Q q ^ 2 * deriv e4Q q -
          (2 : ℂ) * e6Q q * deriv e6Q q) * e4Q q ^ 3 -
        (e4Q q ^ 3 - e6Q q ^ 2) *
          ((3 : ℂ) * e4Q q ^ 2 * deriv e4Q q)) /
        (e4Q q ^ 3) ^ 2
  have hzder' : HasDerivAt zQ dz q := by
    simpa [dz, zQ, Pi.div_apply, Pi.sub_apply, Pi.pow_apply] using hzder
  rw [hzder'.deriv]
  dsimp only [dz]
  have hR4 := q_ramanujan_E4 hq
  have hR6 := q_ramanujan_E6 hq
  simp only [zQ, Pi.div_apply, Pi.sub_apply, Pi.pow_apply]
  field_simp [h4] at hR4 hR6 ⊢
  ring_nf at hR4 hR6 ⊢
  linear_combination
    (e6Q q ^ 2) * hR4 - (e4Q q * e6Q q) * hR6

def e2Pull : ℂ → ℂ := e2Q ∘ zQLocalInverse

def e6Pull : ℂ → ℂ := e6Q ∘ zQLocalInverse

lemma analyticOnNhd_e2Pull_zQTarget :
    AnalyticOnNhd ℂ e2Pull zQTarget := by
  intro w hw
  have hinv := analyticOnNhd_zQLocalInverse_zQTarget w hw
  have hq := zQTarget_inverse_mem_unitBall hw
  simpa only [e2Pull] using
    (analyticOnNhd_e2Q (zQLocalInverse w) hq).comp_of_eq hinv rfl

lemma analyticOnNhd_e6Pull_zQTarget :
    AnalyticOnNhd ℂ e6Pull zQTarget := by
  intro w hw
  have hinv := analyticOnNhd_zQLocalInverse_zQTarget w hw
  have hq := zQTarget_inverse_mem_unitBall hw
  simpa only [e6Pull] using
    (analyticOnNhd_e6Q (zQLocalInverse w) hq).comp_of_eq hinv rfl

lemma hasDerivAt_e2Pull {w : ℂ} (hw : w ∈ zQTarget) :
    HasDerivAt e2Pull
      (deriv e2Q (zQLocalInverse w) * deriv zQLocalInverse w) w := by
  have hout :=
    (analyticOnNhd_e2Q (zQLocalInverse w)
      (zQTarget_inverse_mem_unitBall hw)).differentiableAt.hasDerivAt
  have hin :=
    (analyticOnNhd_zQLocalInverse_zQTarget w hw).differentiableAt.hasDerivAt
  simpa only [e2Pull] using hout.comp w hin

lemma hasDerivAt_e4Pull {w : ℂ} (hw : w ∈ zQTarget) :
    HasDerivAt e4Pull
      (deriv e4Q (zQLocalInverse w) * deriv zQLocalInverse w) w := by
  have hout :=
    (analyticOnNhd_e4Q (zQLocalInverse w)
      (zQTarget_inverse_mem_unitBall hw)).differentiableAt.hasDerivAt
  have hin :=
    (analyticOnNhd_zQLocalInverse_zQTarget w hw).differentiableAt.hasDerivAt
  simpa only [e4Pull] using hout.comp w hin

lemma hasDerivAt_e6Pull {w : ℂ} (hw : w ∈ zQTarget) :
    HasDerivAt e6Pull
      (deriv e6Q (zQLocalInverse w) * deriv zQLocalInverse w) w := by
  have hout :=
    (analyticOnNhd_e6Q (zQLocalInverse w)
      (zQTarget_inverse_mem_unitBall hw)).differentiableAt.hasDerivAt
  have hin :=
    (analyticOnNhd_zQLocalInverse_zQTarget w hw).differentiableAt.hasDerivAt
  simpa only [e6Pull] using hout.comp w hin

lemma deriv_zQ_mul_deriv_zQLocalInverse {w : ℂ} (hw : w ∈ zQTarget) :
    deriv zQ (zQLocalInverse w) * deriv zQLocalInverse w = 1 := by
  have hz : HasDerivAt zQ (deriv zQ (zQLocalInverse w))
      (zQLocalInverse w) :=
    (analyticAt_zQ_of_mem_unitBall (zQTarget_inverse_mem_unitBall hw)
      (zQTarget_e4Q_ne_zero hw)).differentiableAt.hasDerivAt
  have hinv : HasDerivAt zQLocalInverse (deriv zQLocalInverse w) w :=
    (analyticOnNhd_zQLocalInverse_zQTarget w hw).differentiableAt.hasDerivAt
  have hcomp := hz.comp w hinv
  have heq : zQ ∘ zQLocalInverse =ᶠ[nhds w] id := by
    filter_upwards [zQTarget_open.eventually_mem hw] with u hu
    exact zQTarget_right_inv hu
  calc
    deriv zQ (zQLocalInverse w) * deriv zQLocalInverse w =
        deriv (zQ ∘ zQLocalInverse) w := hcomp.deriv.symm
    _ = deriv id w := heq.deriv_eq
    _ = 1 := by exact (hasDerivAt_id w).deriv

lemma deriv_zQLocalInverse_ne_zero {w : ℂ} (hw : w ∈ zQTarget) :
    deriv zQLocalInverse w ≠ 0 := by
  intro hzero
  have h := deriv_zQ_mul_deriv_zQLocalInverse hw
  rw [hzero, mul_zero] at h
  norm_num at h

lemma inverse_e4_eq_w_e6_mul_deriv {w : ℂ} (hw : w ∈ zQTarget) :
    zQLocalInverse w * e4Q (zQLocalInverse w) =
      w * e6Q (zQLocalInverse w) * deriv zQLocalInverse w := by
  have hz := q_mul_deriv_zQ (zQTarget_inverse_mem_unitBall hw)
    (zQTarget_e4Q_ne_zero hw)
  rw [zQTarget_right_inv hw] at hz
  have hinv := deriv_zQ_mul_deriv_zQLocalInverse hw
  calc
    zQLocalInverse w * e4Q (zQLocalInverse w) =
        zQLocalInverse w *
          (deriv zQ (zQLocalInverse w) * deriv zQLocalInverse w) *
            e4Q (zQLocalInverse w) := by rw [hinv]; ring
    _ = (zQLocalInverse w * deriv zQ (zQLocalInverse w)) *
          deriv zQLocalInverse w * e4Q (zQLocalInverse w) := by ring
    _ = (w * e6Q (zQLocalInverse w) / e4Q (zQLocalInverse w)) *
          deriv zQLocalInverse w * e4Q (zQLocalInverse w) := by
      rw [hz]
    _ = w * e6Q (zQLocalInverse w) * deriv zQLocalInverse w := by
      field_simp [zQTarget_e4Q_ne_zero hw]

lemma pulled_ramanujan_E2 {w : ℂ} (hw : w ∈ zQTarget) :
    12 * w * e6Pull w * deriv e2Pull w =
      e4Pull w * (e2Pull w ^ 2 - e4Pull w) := by
  have hchain := hasDerivAt_e2Pull hw
  rw [hchain.deriv]
  have hcoord := inverse_e4_eq_w_e6_mul_deriv hw
  have hR := q_ramanujan_E2 (zQTarget_inverse_mem_unitBall hw)
  simp only [e2Pull, e4Pull, e6Pull, Function.comp_apply]
  field_simp at hR
  ring_nf at hcoord hR ⊢
  linear_combination
    e4Q (zQLocalInverse w) * hR -
      (12 * deriv e2Q (zQLocalInverse w)) * hcoord

lemma pulled_ramanujan_E4 {w : ℂ} (hw : w ∈ zQTarget) :
    3 * w * e6Pull w * deriv e4Pull w =
      e4Pull w * (e2Pull w * e4Pull w - e6Pull w) := by
  have hchain := hasDerivAt_e4Pull hw
  rw [hchain.deriv]
  have hcoord := inverse_e4_eq_w_e6_mul_deriv hw
  have hR := q_ramanujan_E4 (zQTarget_inverse_mem_unitBall hw)
  simp only [e2Pull, e4Pull, e6Pull, Function.comp_apply]
  field_simp at hR
  ring_nf at hcoord hR ⊢
  linear_combination
    e4Q (zQLocalInverse w) * hR -
      (3 * deriv e4Q (zQLocalInverse w)) * hcoord

lemma pulled_ramanujan_E6 {w : ℂ} (hw : w ∈ zQTarget) :
    2 * w * e6Pull w * deriv e6Pull w =
      e4Pull w * (e2Pull w * e6Pull w - e4Pull w ^ 2) := by
  have hchain := hasDerivAt_e6Pull hw
  rw [hchain.deriv]
  have hcoord := inverse_e4_eq_w_e6_mul_deriv hw
  have hR := q_ramanujan_E6 (zQTarget_inverse_mem_unitBall hw)
  simp only [e2Pull, e4Pull, e6Pull, Function.comp_apply]
  field_simp at hR
  ring_nf at hcoord hR ⊢
  linear_combination
    e4Q (zQLocalInverse w) * hR -
      (2 * deriv e6Q (zQLocalInverse w)) * hcoord

lemma e6Pull_ne_zero {w : ℂ} (hw : w ∈ zQTarget) : e6Pull w ≠ 0 := by
  simpa only [e6Pull, Function.comp_apply] using zQTarget_e6Q_ne_zero hw

lemma root4_ne_zero {w : ℂ} (hw : w ∈ zQTarget) : root4 w ≠ 0 := by
  intro hr
  have hp := root4_pow_four hw
  have h4 := zQTarget_e4Q_ne_zero hw
  apply h4
  change e4Pull w = 0
  rw [← hp]
  simp [hr]

lemma one_sub_ne_zero_of_mem_zQTarget {w : ℂ} (hw : w ∈ zQTarget) :
    1 - w ≠ 0 := by
  rw [sub_ne_zero]
  intro hw1
  have hn := zQTarget_norm_lt_one hw
  rw [← hw1] at hn
  simp at hn

lemma e6Pull_sq {w : ℂ} (hw : w ∈ zQTarget) :
    e6Pull w ^ 2 = e4Pull w ^ 3 * (1 - w) := by
  have hz := zQTarget_right_inv hw
  have h4 := zQTarget_e4Q_ne_zero hw
  simp only [zQ, Pi.div_apply, Pi.sub_apply, Pi.pow_apply, e4Pull, e6Pull,
    Function.comp_apply] at hz ⊢
  field_simp [h4] at hz
  linear_combination -hz

lemma deriv_e4Pull_eq_root4 {w : ℂ} (hw : w ∈ zQTarget) :
    deriv e4Pull w = 4 * root4 w ^ 3 * deriv root4 w := by
  have heq : (fun u : ℂ ↦ root4 u ^ 4) =ᶠ[nhds w] e4Pull := by
    filter_upwards [zQTarget_open.eventually_mem hw] with u hu
    exact root4_pow_four hu
  have hd := heq.deriv_eq
  have hr : HasDerivAt root4 (deriv root4 w) w :=
    (analyticOnNhd_root4_zQTarget w hw).differentiableAt.hasDerivAt
  have hr4 := (hr.pow 4).deriv
  change deriv (root4 ^ 4) w = deriv e4Pull w at hd
  rw [hr4] at hd
  norm_num at hd ⊢
  exact hd.symm

lemma root4_first_order {w : ℂ} (hw : w ∈ zQTarget) :
    12 * w * e6Pull w * deriv root4 w =
      root4 w * (e2Pull w * root4 w ^ 4 - e6Pull w) := by
  have hE := pulled_ramanujan_E4 hw
  rw [deriv_e4Pull_eq_root4 hw] at hE
  have hp := root4_pow_four hw
  rw [← hp] at hE
  apply mul_left_cancel₀ (pow_ne_zero 3 (root4_ne_zero hw))
  ring_nf at hE ⊢
  exact hE

lemma e6Pull_sq_root4 {w : ℂ} (hw : w ∈ zQTarget) :
    e6Pull w ^ 2 = root4 w ^ 12 * (1 - w) := by
  rw [e6Pull_sq hw, ← root4_pow_four hw]
  ring

lemma e6Pull_derivative_relation {w : ℂ} (hw : w ∈ zQTarget) :
    2 * e6Pull w * deriv e6Pull w =
      12 * root4 w ^ 11 * deriv root4 w * (1 - w) - root4 w ^ 12 := by
  have heq : (fun u : ℂ ↦ e6Pull u ^ 2) =ᶠ[nhds w]
      fun u : ℂ ↦ root4 u ^ 12 * (1 - u) := by
    filter_upwards [zQTarget_open.eventually_mem hw] with u hu
    exact e6Pull_sq_root4 hu
  have hd := heq.deriv_eq
  have hB : HasDerivAt e6Pull (deriv e6Pull w) w :=
    (analyticOnNhd_e6Pull_zQTarget w hw).differentiableAt.hasDerivAt
  have hR : HasDerivAt root4 (deriv root4 w) w :=
    (analyticOnNhd_root4_zQTarget w hw).differentiableAt.hasDerivAt
  have hone : HasDerivAt (fun u : ℂ ↦ 1 - u) (-1) w := by
    have h := (hasDerivAt_const w (1 : ℂ)).sub (hasDerivAt_id w)
    have hcoef : (0 : ℂ) - 1 = -1 := by ring
    rw [hcoef] at h
    apply h.congr_of_eventuallyEq
    exact Filter.Eventually.of_forall (fun _ ↦ rfl)
  have hleft := (hB.pow 2).deriv
  have hright := ((hR.pow 12).mul hone).deriv
  change deriv (e6Pull ^ 2) w = _ at hleft
  change deriv ((root4 ^ 12) * fun u : ℂ ↦ 1 - u) w = _ at hright
  change deriv (e6Pull ^ 2) w =
    deriv ((root4 ^ 12) * fun u : ℂ ↦ 1 - u) w at hd
  rw [hleft, hright] at hd
  norm_num at hd ⊢
  ring_nf at hd ⊢
  exact hd

lemma root4_first_order_derivative {w : ℂ} (hw : w ∈ zQTarget) :
    12 * (e6Pull w * deriv root4 w +
      w * deriv e6Pull w * deriv root4 w +
      w * e6Pull w * deriv (deriv root4) w) =
    deriv root4 w * (e2Pull w * root4 w ^ 4 - e6Pull w) +
      root4 w *
        (deriv e2Pull w * root4 w ^ 4 +
          e2Pull w * (4 * root4 w ^ 3 * deriv root4 w) -
          deriv e6Pull w) := by
  have heq :
      (fun u : ℂ ↦ 12 * u * e6Pull u * deriv root4 u) =ᶠ[nhds w]
        fun u : ℂ ↦
          root4 u * (e2Pull u * root4 u ^ 4 - e6Pull u) := by
    filter_upwards [zQTarget_open.eventually_mem hw] with u hu
    exact root4_first_order hu
  have hd := heq.deriv_eq
  have hB : HasDerivAt e6Pull (deriv e6Pull w) w :=
    (analyticOnNhd_e6Pull_zQTarget w hw).differentiableAt.hasDerivAt
  have hC : HasDerivAt e2Pull (deriv e2Pull w) w :=
    (analyticOnNhd_e2Pull_zQTarget w hw).differentiableAt.hasDerivAt
  have hR : HasDerivAt root4 (deriv root4 w) w :=
    (analyticOnNhd_root4_zQTarget w hw).differentiableAt.hasDerivAt
  have hR2 : HasDerivAt (deriv root4) (deriv (deriv root4) w) w :=
    (analyticOnNhd_root4_zQTarget w hw).deriv.differentiableAt.hasDerivAt
  have h12w : HasDerivAt (fun u : ℂ ↦ 12 * u) 12 w := by
    exact hasDerivAt_const_mul (x := w) 12
  have hleft := ((h12w.mul hB).mul hR2).deriv
  have hinner := (hC.mul (hR.pow 4)).sub hB
  have hright := (hR.mul hinner).deriv
  change deriv (((fun u : ℂ ↦ 12 * u) * e6Pull) * deriv root4) w = _
    at hleft
  change deriv (root4 * (e2Pull * root4 ^ 4 - e6Pull)) w = _ at hright
  have hleft_eq : deriv (fun u : ℂ ↦
      12 * u * e6Pull u * deriv root4 u) w =
      deriv (((fun u : ℂ ↦ 12 * u) * e6Pull) * deriv root4) w := by
    apply Filter.EventuallyEq.deriv_eq
    exact Filter.Eventually.of_forall (fun _ ↦ rfl)
  have hright_eq : deriv (fun u : ℂ ↦
      root4 u * (e2Pull u * root4 u ^ 4 - e6Pull u)) w =
      deriv (root4 * (e2Pull * root4 ^ 4 - e6Pull)) w := by
    apply Filter.EventuallyEq.deriv_eq
    exact Filter.Eventually.of_forall (fun _ ↦ rfl)
  rw [hleft_eq, hleft, hright_eq, hright] at hd
  norm_num at hd ⊢
  ring_nf at hd ⊢
  exact hd

lemma root4_gauss_deriv_form {w : ℂ} (hw : w ∈ zQTarget) :
    144 * (1 - w) *
        (deriv root4 w + w * deriv (deriv root4) w) =
      72 * w * deriv root4 w + 5 * root4 w := by
  rcases eq_or_ne w 0 with rfl | hw0
  · rw [root4_zero, deriv_root4_zero]
    norm_num
  · have hr : root4 w ≠ 0 := root4_ne_zero hw
    have hB : e6Pull w ≠ 0 := e6Pull_ne_zero hw
    have hp := root4_pow_four hw
    have hfirst := root4_first_order hw
    have hBder := e6Pull_derivative_relation hw
    have hCder := pulled_ramanujan_E2 hw
    have hsq := e6Pull_sq_root4 hw
    have hdiff := root4_first_order_derivative hw
    have hC : e2Pull w =
        e6Pull w *
          (root4 w + 12 * w * deriv root4 w) / root4 w ^ 5 := by
      field_simp [hr]
      ring_nf at hfirst ⊢
      linear_combination -hfirst
    have hb : deriv e6Pull w =
        (12 * root4 w ^ 11 * deriv root4 w * (1 - w) -
          root4 w ^ 12) / (2 * e6Pull w) := by
      field_simp [hB]
      ring_nf at hBder ⊢
      exact hBder
    have hc : deriv e2Pull w =
        root4 w ^ 4 * (e2Pull w ^ 2 - root4 w ^ 4) /
          (12 * w * e6Pull w) := by
      rw [← hp] at hCder
      field_simp [hw0, hB]
      ring_nf at hCder ⊢
      exact hCder
    rw [hc, hb, hC] at hdiff
    field_simp [hw0, hB, hr] at hdiff
    ring_nf at hdiff hsq ⊢
    rw [hsq] at hdiff
    ring_nf at hdiff
    have hfactor :
        (2 * w * root4 w ^ 13) *
          (144 * (1 - w) *
              (deriv root4 w + w * deriv (deriv root4) w) -
            (72 * w * deriv root4 w + 5 * root4 w)) = 0 := by
      have hzero := sub_eq_zero.mpr hdiff
      convert hzero using 1
      ring
    have hfactor_ne : 2 * w * root4 w ^ 13 ≠ 0 := by
      exact mul_ne_zero (mul_ne_zero (by norm_num) hw0) (pow_ne_zero 13 hr)
    have hgauss := (mul_eq_zero.mp hfactor).resolve_left hfactor_ne
    convert sub_eq_zero.mp hgauss using 1
    ring
    ring

def theta (f : ℂ → ℂ) : ℂ → ℂ := fun w ↦ w * deriv f w

lemma theta_theta_root4 {w : ℂ} (hw : w ∈ zQTarget) :
    theta (theta root4) w =
      w * (deriv root4 w + w * deriv (deriv root4) w) := by
  have hR : HasDerivAt root4 (deriv root4 w) w :=
    (analyticOnNhd_root4_zQTarget w hw).differentiableAt.hasDerivAt
  have hR2 : HasDerivAt (deriv root4) (deriv (deriv root4) w) w :=
    (analyticOnNhd_root4_zQTarget w hw).deriv.differentiableAt.hasDerivAt
  have htheta : HasDerivAt (theta root4)
      (deriv root4 w + w * deriv (deriv root4) w) w := by
    have h := (hasDerivAt_id w).mul hR2
    simp only [one_mul] at h
    change HasDerivAt (id * deriv root4)
      (deriv root4 w + w * deriv (deriv root4) w) w at h
    apply h.congr_of_eventuallyEq
    exact Filter.Eventually.of_forall (fun _ ↦ rfl)
  rw [theta, htheta.deriv]

lemma root4_gauss {w : ℂ} (hw : w ∈ zQTarget) :
    theta (theta root4) w =
      w * (theta (theta root4) w +
        (1 / 2 : ℂ) * theta root4 w + (5 / 144 : ℂ) * root4 w) := by
  rw [theta_theta_root4 hw]
  simp only [theta]
  have h := root4_gauss_deriv_form hw
  field_simp at h ⊢
  ring_nf at h ⊢
  linear_combination (2 * w) * h

lemma iteratedDeriv_zero_mul (g : ℂ → ℂ) (hg : AnalyticAt ℂ g 0)
    (n : ℕ) :
    iteratedDeriv n (fun z : ℂ ↦ z * g z) 0 =
      (n : ℂ) * iteratedDeriv (n - 1) g 0 := by
  cases n with
  | zero => simp
  | succ n =>
      rw [show (fun z : ℂ ↦ z * g z) = id * g by rfl,
        iteratedDeriv_mul contDiffAt_id hg.contDiffAt]
      rw [Finset.sum_eq_single 1]
      · simp [iteratedDeriv_id]
      · intro b hb hb1
        simp [iteratedDeriv_id, hb1]
      · simp

def gaussAux (f : ℂ → ℂ) : ℂ → ℂ :=
  deriv f + fun z ↦ z * deriv (deriv f) z

lemma analyticAt_gaussAux {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) :
    AnalyticAt ℂ (gaussAux f) 0 := by
  apply hf.deriv.add
  exact analyticAt_id.mul hf.deriv.deriv

lemma iteratedDeriv_deriv_eq {f : ℂ → ℂ} (n : ℕ) :
    iteratedDeriv n (deriv f) 0 = iteratedDeriv (n + 1) f 0 := by
  exact congrFun iteratedDeriv_succ' 0 |>.symm

lemma iteratedDeriv_gaussAux {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0)
    (n : ℕ) :
    iteratedDeriv n (gaussAux f) 0 =
      (n + 1 : ℂ) * iteratedDeriv (n + 1) f 0 := by
  rw [gaussAux, show (fun z ↦ z * deriv (deriv f) z) =
      id * deriv (deriv f) by rfl,
    iteratedDeriv_add hf.deriv.contDiffAt
    (analyticAt_id.mul hf.deriv.deriv).contDiffAt]
  have hmul : iteratedDeriv n (id * deriv (deriv f)) 0 =
      (n : ℂ) * iteratedDeriv (n - 1) (deriv (deriv f)) 0 := by
    calc
      _ = iteratedDeriv n (fun z : ℂ ↦ z * deriv (deriv f) z) 0 := by
        apply Filter.EventuallyEq.iteratedDeriv_eq
        exact Filter.Eventually.of_forall (fun _ ↦ rfl)
      _ = _ := iteratedDeriv_zero_mul (deriv (deriv f)) hf.deriv.deriv n
  rw [hmul, iteratedDeriv_deriv_eq]
  cases n with
  | zero => simp
  | succ n =>
      rw [show n + 1 + 1 = n + 2 by omega]
      simp only [Nat.add_sub_cancel]
      rw [iteratedDeriv_deriv_eq (f := deriv f) n]
      rw [iteratedDeriv_deriv_eq (f := f) (n + 1)]
      norm_num
      ring

lemma iteratedDeriv_const_mul_sub_zero_mul (g : ℂ → ℂ)
    (hg : AnalyticAt ℂ g 0) (c : ℂ) (n : ℕ) :
    iteratedDeriv n (fun z : ℂ ↦ c * (g z - z * g z)) 0 =
      c * (iteratedDeriv n g 0 -
        (n : ℂ) * iteratedDeriv (n - 1) g 0) := by
  have hmul : iteratedDeriv n ((id : ℂ → ℂ) * g) 0 =
      (n : ℂ) * iteratedDeriv (n - 1) g 0 := by
    calc
      _ = iteratedDeriv n (fun z : ℂ ↦ z * g z) 0 := by
        apply Filter.EventuallyEq.iteratedDeriv_eq
        exact Filter.Eventually.of_forall (fun _ ↦ rfl)
      _ = _ := iteratedDeriv_zero_mul g hg n
  calc
    _ = iteratedDeriv n
        (fun z : ℂ ↦ c * ((g - (id : ℂ → ℂ) * g) z)) 0 := by
      apply Filter.EventuallyEq.iteratedDeriv_eq
      exact Filter.Eventually.of_forall (fun _ ↦ rfl)
    _ = c * iteratedDeriv n (g - (id : ℂ → ℂ) * g) 0 :=
      iteratedDeriv_const_mul_field c (g - (id : ℂ → ℂ) * g)
    _ = _ := by
      rw [iteratedDeriv_sub hg.contDiffAt
        (analyticAt_id.mul hg).contDiffAt, hmul]

lemma iteratedDeriv_const_zero_mul_add (f g : ℂ → ℂ)
    (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0)
    (c d : ℂ) (n : ℕ) :
    iteratedDeriv n (fun z : ℂ ↦ c * (z * g z) + d * f z) 0 =
      c * ((n : ℂ) * iteratedDeriv (n - 1) g 0) +
        d * iteratedDeriv n f 0 := by
  have hmul : iteratedDeriv n ((id : ℂ → ℂ) * g) 0 =
      (n : ℂ) * iteratedDeriv (n - 1) g 0 := by
    calc
      _ = iteratedDeriv n (fun z : ℂ ↦ z * g z) 0 := by
        apply Filter.EventuallyEq.iteratedDeriv_eq
        exact Filter.Eventually.of_forall (fun _ ↦ rfl)
      _ = _ := iteratedDeriv_zero_mul g hg n
  calc
    _ = iteratedDeriv n
        ((fun z : ℂ ↦ c * (((id : ℂ → ℂ) * g) z)) +
          fun z ↦ d * f z) 0 := by
      apply Filter.EventuallyEq.iteratedDeriv_eq
      exact Filter.Eventually.of_forall (fun _ ↦ rfl)
    _ = iteratedDeriv n
        (fun z : ℂ ↦ c * (((id : ℂ → ℂ) * g) z)) 0 +
        iteratedDeriv n (fun z : ℂ ↦ d * f z) 0 := by
      have hleft : AnalyticAt ℂ
          (fun z : ℂ ↦ c * (((id : ℂ → ℂ) * g) z)) 0 := by
        fun_prop
      have hright : AnalyticAt ℂ (fun z : ℂ ↦ d * f z) 0 := by
        fun_prop
      exact iteratedDeriv_add hleft.contDiffAt hright.contDiffAt
    _ = _ := by
      rw [iteratedDeriv_const_mul_field c ((id : ℂ → ℂ) * g),
        iteratedDeriv_const_mul_field d f, hmul]

lemma gauss_iteratedDeriv_recurrence {f : ℂ → ℂ}
    (hf : AnalyticAt ℂ f 0)
    (hgauss : ∀ᶠ z in nhds (0 : ℂ),
      144 * (1 - z) * gaussAux f z =
        72 * z * deriv f z + 5 * f z) (n : ℕ) :
    144 * (n + 1 : ℂ) * iteratedDeriv (n + 1) f 0 =
      (12 * n + 1 : ℂ) * (12 * n + 5 : ℂ) * iteratedDeriv n f 0 := by
  have hA : AnalyticAt ℂ (gaussAux f) 0 := analyticAt_gaussAux hf
  have hleft :
      iteratedDeriv n
          (fun z : ℂ ↦ 144 * (1 - z) * gaussAux f z) 0 =
        144 * (iteratedDeriv n (gaussAux f) 0 -
          (n : ℂ) * iteratedDeriv (n - 1) (gaussAux f) 0) := by
    calc
      _ = iteratedDeriv n
          (fun z : ℂ ↦ 144 * (gaussAux f z - z * gaussAux f z)) 0 := by
        apply Filter.EventuallyEq.iteratedDeriv_eq
        exact Filter.Eventually.of_forall (fun _ ↦ by ring)
      _ = _ := iteratedDeriv_const_mul_sub_zero_mul (gaussAux f) hA 144 n
  have hright :
      iteratedDeriv n
          (fun z : ℂ ↦ 72 * z * deriv f z + 5 * f z) 0 =
        72 * ((n : ℂ) * iteratedDeriv (n - 1) (deriv f) 0) +
          5 * iteratedDeriv n f 0 := by
    calc
      _ = iteratedDeriv n
          (fun z : ℂ ↦ 72 * (z * deriv f z) + 5 * f z) 0 := by
        apply Filter.EventuallyEq.iteratedDeriv_eq
        exact Filter.Eventually.of_forall (fun _ ↦ by ring)
      _ = _ := iteratedDeriv_const_zero_mul_add f (deriv f) hf hf.deriv 72 5 n
  have hi := Filter.EventuallyEq.iteratedDeriv_eq n hgauss
  rw [hleft, hright] at hi
  cases n with
  | zero =>
      rw [iteratedDeriv_gaussAux hf 0] at hi
      norm_num at hi ⊢
      exact hi
  | succ n =>
      rw [iteratedDeriv_gaussAux hf (n + 1),
        show n + 1 - 1 = n by omega,
        iteratedDeriv_gaussAux hf n,
        iteratedDeriv_deriv_eq (f := f) n] at hi
      push_cast at hi ⊢
      ring_nf at hi ⊢
      linear_combination hi

lemma root4_iteratedDeriv_recurrence (n : ℕ) :
    144 * (n + 1 : ℂ) * iteratedDeriv (n + 1) root4 0 =
      (12 * n + 1 : ℂ) * (12 * n + 5 : ℂ) *
        iteratedDeriv n root4 0 := by
  apply gauss_iteratedDeriv_recurrence analyticAt_root4
  filter_upwards [zQTarget_open.eventually_mem zero_mem_zQTarget] with w hw
  simpa only [gaussAux, Pi.add_apply] using root4_gauss_deriv_form hw

noncomputable def hyperCoeff (n : ℕ) : ℂ :=
  ordinaryHypergeometricCoefficient (1 / 12 : ℂ) (5 / 12 : ℂ) 1 n

lemma hyperCoeff_recurrence (n : ℕ) :
    144 * (n + 1 : ℂ) ^ 2 * hyperCoeff (n + 1) =
      (12 * n + 1 : ℂ) * (12 * n + 5 : ℂ) * hyperCoeff n := by
  have hfac : (n.factorial : ℂ) ≠ 0 := by
    exact_mod_cast n.factorial_ne_zero
  have hn1 : (n + 1 : ℂ) ≠ 0 := by
    exact_mod_cast n.succ_ne_zero
  have hn1' : (1 + n : ℂ) ≠ 0 := by
    rw [add_comm]
    exact hn1
  simp only [hyperCoeff, ordinaryHypergeometricCoefficient, Nat.factorial_succ,
    ascPochhammer_succ_eval,
    ascPochhammer_eval_one]
  push_cast
  field_simp [hfac, hn1, hn1']
  ring

def hyperF : ℂ → ℂ := ₂F₁ (1 / 12 : ℂ) (5 / 12 : ℂ) 1

lemma hyperSeries_radius :
    (ordinaryHypergeometricSeries ℂ (1 / 12 : ℂ) (5 / 12 : ℂ) 1).radius = 1 := by
  apply ordinaryHypergeometricSeries_radius_eq_one
  intro n
  constructor
  · intro h
    have hre := congrArg Complex.re h
    norm_num at hre
    have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith
  constructor
  · intro h
    have hre := congrArg Complex.re h
    norm_num at hre
    have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith
  · intro h
    have hre := congrArg Complex.re h
    norm_num at hre
    have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith

lemma hyperF_hasFPowerSeriesOnBall :
    HasFPowerSeriesOnBall hyperF
      (ordinaryHypergeometricSeries ℂ (1 / 12 : ℂ) (5 / 12 : ℂ) 1)
      0 1 := by
  let p := ordinaryHypergeometricSeries ℂ
    (1 / 12 : ℂ) (5 / 12 : ℂ) 1
  have hp : 0 < p.radius := by
    rw [show p.radius = 1 from hyperSeries_radius]
    norm_num
  have h := p.hasFPowerSeriesOnBall hp
  rw [show p.radius = 1 from hyperSeries_radius] at h
  change HasFPowerSeriesOnBall
    (ordinaryHypergeometricSeries ℂ (1 / 12 : ℂ) (5 / 12 : ℂ) 1).sum
    (ordinaryHypergeometricSeries ℂ (1 / 12 : ℂ) (5 / 12 : ℂ) 1)
    0 1
  exact h

lemma analyticAt_hyperF : AnalyticAt ℂ hyperF 0 :=
  hyperF_hasFPowerSeriesOnBall.analyticAt

lemma hyperF_zero : hyperF 0 = 1 := by
  simp [hyperF]

lemma iteratedDeriv_hyperF_zero (n : ℕ) :
    iteratedDeriv n hyperF 0 = (n.factorial : ℂ) * hyperCoeff n := by
  have h := hyperF_hasFPowerSeriesOnBall.factorial_smul (1 : ℂ) n
  rw [← iteratedDeriv_eq_iteratedFDeriv] at h
  simpa [ordinaryHypergeometricSeries, FormalMultilinearSeries.coeff_ofScalars,
    hyperCoeff, nsmul_eq_mul] using h.symm

lemma hyperF_iteratedDeriv_recurrence (n : ℕ) :
    144 * (n + 1 : ℂ) * iteratedDeriv (n + 1) hyperF 0 =
      (12 * n + 1 : ℂ) * (12 * n + 5 : ℂ) *
        iteratedDeriv n hyperF 0 := by
  rw [iteratedDeriv_hyperF_zero, iteratedDeriv_hyperF_zero,
    Nat.factorial_succ]
  have hc := hyperCoeff_recurrence n
  push_cast at hc ⊢
  ring_nf at hc ⊢
  linear_combination (n.factorial : ℂ) * hc

lemma iteratedDeriv_root4_eq_hyperF :
    ∀ n : ℕ, iteratedDeriv n root4 0 = iteratedDeriv n hyperF 0 := by
  intro n
  induction n with
  | zero => simp [root4_zero, hyperF_zero]
  | succ n ih =>
      have hr := root4_iteratedDeriv_recurrence n
      have hh := hyperF_iteratedDeriv_recurrence n
      rw [ih] at hr
      apply mul_left_cancel₀
        (mul_ne_zero (by norm_num : (144 : ℂ) ≠ 0)
          (by exact_mod_cast n.succ_ne_zero : (n + 1 : ℂ) ≠ 0))
      exact hr.trans hh.symm

lemma root4_eventuallyEq_hyperF : root4 =ᶠ[nhds (0 : ℂ)] hyperF := by
  have hr := analyticAt_root4.hasFPowerSeriesAt
  have hh := analyticAt_hyperF.hasFPowerSeriesAt
  have hcoeff :
      (fun n : ℕ ↦ iteratedDeriv n root4 0 / (n.factorial : ℂ)) =
        fun n : ℕ ↦ iteratedDeriv n hyperF 0 / (n.factorial : ℂ) := by
    funext n
    rw [iteratedDeriv_root4_eq_hyperF n]
  rw [hcoeff] at hr
  filter_upwards [hr.eventually_hasSum_sub, hh.eventually_hasSum_sub] with w hwr hwh
  exact hwr.unique hwh

lemma analyticOnNhd_hyperF_zQTarget : AnalyticOnNhd ℂ hyperF zQTarget := by
  intro w hw
  apply hyperF_hasFPowerSeriesOnBall.analyticAt_of_mem
  rw [Metric.mem_eball, edist_eq_enorm_sub, sub_zero, enorm_eq_nnnorm,
    ← ENNReal.coe_one, ENNReal.coe_lt_coe]
  exact_mod_cast zQTarget_norm_lt_one hw

lemma root4_eq_hyperF_on_zQTarget {w : ℂ} (hw : w ∈ zQTarget) :
    root4 w = hyperF w := by
  exact AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
    analyticOnNhd_root4_zQTarget analyticOnNhd_hyperF_zQTarget
    Metric.isPreconnected_ball zero_mem_zQTarget root4_eventuallyEq_hyperF hw

noncomputable def qHighRadius : ℝ := Real.exp (-2 * π * (5 / 4))

def qHighBall : Set ℂ := Metric.ball 0 qHighRadius

lemma qHighRadius_pos : 0 < qHighRadius := by
  exact Real.exp_pos _

lemma qHighRadius_lt_one : qHighRadius < 1 := by
  rw [qHighRadius, Real.exp_lt_one_iff]
  have hpi := Real.pi_pos
  norm_num
  nlinarith

lemma zero_mem_qHighBall : (0 : ℂ) ∈ qHighBall := by
  exact Metric.mem_ball_self qHighRadius_pos

lemma qHighBall_subset_unitBall : qHighBall ⊆ Metric.ball (0 : ℂ) 1 := by
  intro q hq
  rw [qHighBall, mem_ball_zero_iff] at hq
  rw [mem_ball_zero_iff]
  exact hq.trans qHighRadius_lt_one

lemma invQParam_high_of_mem_qHighBall {q : ℂ} (hq : q ∈ qHighBall)
    (hq0 : q ≠ 0) :
    5 / 4 < (Function.Periodic.invQParam (1 : ℝ) q).im := by
  have hqparam : Function.Periodic.qParam (1 : ℝ)
      (Function.Periodic.invQParam (1 : ℝ) q) = q :=
    Function.Periodic.qParam_right_inv one_ne_zero hq0
  apply (Function.Periodic.norm_qParam_lt_iff one_pos (5 / 4)
    (Function.Periodic.invQParam (1 : ℝ) q)).mp
  rw [hqparam]
  simpa [qHighBall, qHighRadius, mem_ball_zero_iff] using hq

lemma e4Q_ne_zero_on_qHighBall {q : ℂ} (hq : q ∈ qHighBall) :
    e4Q q ≠ 0 := by
  rcases eq_or_ne q 0 with rfl | hq0
  · rw [e4Q_zero]
    norm_num
  · let τ : ℍ := ⟨Function.Periodic.invQParam (1 : ℝ) q,
      (by norm_num : (0 : ℝ) < 5 / 4) |>.trans
        (invQParam_high_of_mem_qHighBall hq hq0)⟩
    have hhigh : 5 / 4 < τ.im := invQParam_high_of_mem_qHighBall hq hq0
    have hqparam : Function.Periodic.qParam (1 : ℝ) (τ : ℂ) = q :=
      Function.Periodic.qParam_right_inv one_ne_zero hq0
    rw [← hqparam, e4Q_qParam]
    exact E4_ne_zero_on_high_half_plane hhigh

lemma norm_zQ_lt_one_on_qHighBall {q : ℂ} (hq : q ∈ qHighBall) :
    ‖zQ q‖ < 1 := by
  rcases eq_or_ne q 0 with rfl | hq0
  · simp [zQ_zero]
  · let τ : ℍ := ⟨Function.Periodic.invQParam (1 : ℝ) q,
      (by norm_num : (0 : ℝ) < 5 / 4) |>.trans
        (invQParam_high_of_mem_qHighBall hq hq0)⟩
    have hhigh : 5 / 4 < τ.im := invQParam_high_of_mem_qHighBall hq hq0
    have hqparam : Function.Periodic.qParam (1 : ℝ) (τ : ℂ) = q :=
      Function.Periodic.qParam_right_inv one_ne_zero hq0
    rw [← hqparam, zQ_qParam_eq_inv_J]
    simpa only [modularJ] using norm_inv_modularJ_lt_one hhigh

lemma analyticOnNhd_zQ_qHighBall : AnalyticOnNhd ℂ zQ qHighBall := by
  intro q hq
  exact analyticAt_zQ_of_mem_unitBall (qHighBall_subset_unitBall hq)
    (e4Q_ne_zero_on_qHighBall hq)

lemma analyticAt_hyperF_of_norm_lt_one {w : ℂ} (hw : ‖w‖ < 1) :
    AnalyticAt ℂ hyperF w := by
  apply hyperF_hasFPowerSeriesOnBall.analyticAt_of_mem
  rw [Metric.mem_eball, edist_eq_enorm_sub, sub_zero, enorm_eq_nnnorm,
    ← ENNReal.coe_one, ENNReal.coe_lt_coe]
  exact_mod_cast hw

lemma analyticOnNhd_hyperF_zQ_pow_four_qHighBall :
    AnalyticOnNhd ℂ (fun q ↦ hyperF (zQ q) ^ 4) qHighBall := by
  intro q hq
  exact ((analyticAt_hyperF_of_norm_lt_one (norm_zQ_lt_one_on_qHighBall hq)).comp_of_eq
    (analyticOnNhd_zQ_qHighBall q hq) rfl).pow 4

lemma hyperF_zQ_pow_four_eventuallyEq_e4Q :
    (fun q ↦ hyperF (zQ q) ^ 4) =ᶠ[nhds (0 : ℂ)] e4Q := by
  filter_upwards [zQSource_open.eventually_mem zero_mem_zQSource] with q hq
  have hw := zQ_mapsTo_target hq
  calc
    hyperF (zQ q) ^ 4 = root4 (zQ q) ^ 4 := by
      rw [root4_eq_hyperF_on_zQTarget hw]
    _ = e4Pull (zQ q) := root4_pow_four hw
    _ = e4Q q := by simp [e4Pull, zQSource_left_inv hq]

lemma hyperF_zQ_pow_four_eq_e4Q {q : ℂ} (hq : q ∈ qHighBall) :
    hyperF (zQ q) ^ 4 = e4Q q := by
  exact AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
    analyticOnNhd_hyperF_zQ_pow_four_qHighBall
    (analyticOnNhd_e4Q.mono qHighBall_subset_unitBall)
    Metric.isPreconnected_ball zero_mem_qHighBall
    hyperF_zQ_pow_four_eventuallyEq_e4Q hq

lemma hyperF_inv_modularJ_pow_four {z : ℍ} (hz : 5 / 4 < z.im) :
    hyperF (modularJ z)⁻¹ ^ 4 = E₄ z := by
  have hqnorm : ‖Function.Periodic.qParam (1 : ℝ) (z : ℂ)‖ < qHighRadius := by
    apply (Function.Periodic.norm_qParam_lt_iff one_pos (5 / 4) (z : ℂ)).mpr at hz
    simpa [qHighRadius] using hz
  have hqmem : Function.Periodic.qParam (1 : ℝ) (z : ℂ) ∈ qHighBall := by
    simpa [qHighBall, mem_ball_zero_iff] using hqnorm
  have h := hyperF_zQ_pow_four_eq_e4Q hqmem
  rw [zQ_qParam_eq_inv_J, e4Q_qParam] at h
  simpa only [modularJ] using h

end

noncomputable section

open Set SlashAction

def sqrtArgQ (q : ℂ) : ℂ := (1 - zQ q)⁻¹

def candidateQ (q : ℂ) : ℂ :=
  hyperF (zQ q) ^ 2 * e4Q q / e6Q q

def principalSqrtQ (q : ℂ) : ℂ := Complex.sqrt (sqrtArgQ q)

lemma e6Q_ne_zero_on_qHighBall {q : ℂ} (hq : q ∈ qHighBall) :
    e6Q q ≠ 0 := by
  rcases eq_or_ne q 0 with rfl | hq0
  · rw [e6Q_zero]
    norm_num
  · let tau : ℍ := ⟨Function.Periodic.invQParam (1 : ℝ) q,
      (by norm_num : (0 : ℝ) < 5 / 4) |>.trans
        (invQParam_high_of_mem_qHighBall hq hq0)⟩
    have hhigh : 5 / 4 < tau.im := invQParam_high_of_mem_qHighBall hq hq0
    have hqparam : Function.Periodic.qParam (1 : ℝ) (tau : ℂ) = q :=
      Function.Periodic.qParam_right_inv one_ne_zero hq0
    rw [← hqparam, e6Q_qParam]
    exact E6_ne_zero_on_high_half_plane hhigh

lemma zQ_re_lt_one_on_qHighBall {q : ℂ} (hq : q ∈ qHighBall) :
    (zQ q).re < 1 :=
  (Complex.re_le_norm (zQ q)).trans_lt (norm_zQ_lt_one_on_qHighBall hq)

lemma one_sub_zQ_ne_zero_on_qHighBall {q : ℂ} (hq : q ∈ qHighBall) :
    1 - zQ q ≠ 0 := by
  rw [sub_ne_zero]
  intro hz
  have hn := norm_zQ_lt_one_on_qHighBall hq
  rw [← hz] at hn
  simp at hn

lemma sqrtArgQ_re_formula {q : ℂ} :
    (sqrtArgQ q).re =
      (1 - (zQ q).re) / Complex.normSq (1 - zQ q) := by
  simp only [sqrtArgQ, Complex.inv_re, Complex.sub_re, Complex.one_re]

lemma sqrtArgQ_re_pos_on_qHighBall {q : ℂ} (hq : q ∈ qHighBall) :
    0 < (sqrtArgQ q).re := by
  rw [sqrtArgQ_re_formula]
  exact div_pos (sub_pos.mpr (zQ_re_lt_one_on_qHighBall hq))
    (Complex.normSq_pos.mpr (one_sub_zQ_ne_zero_on_qHighBall hq))

lemma sqrtArgQ_mem_slitPlane {q : ℂ} (hq : q ∈ qHighBall) :
    sqrtArgQ q ∈ Complex.slitPlane :=
  Complex.mem_slitPlane_iff.mpr (Or.inl (sqrtArgQ_re_pos_on_qHighBall hq))

lemma analyticOnNhd_sqrtArgQ_qHighBall :
    AnalyticOnNhd ℂ sqrtArgQ qHighBall := by
  intro q hq
  change AnalyticAt ℂ (fun u : ℂ ↦ (1 - zQ u)⁻¹) q
  exact (analyticAt_const.sub (analyticOnNhd_zQ_qHighBall q hq)).inv
    (one_sub_zQ_ne_zero_on_qHighBall hq)

lemma analyticOnNhd_complexSqrt_slitPlane :
    AnalyticOnNhd ℂ Complex.sqrt Complex.slitPlane :=
  Complex.differentiableOn_sqrt.analyticOnNhd Complex.isOpen_slitPlane

lemma analyticOnNhd_principalSqrtQ_qHighBall :
    AnalyticOnNhd ℂ principalSqrtQ qHighBall := by
  intro q hq
  change AnalyticAt ℂ (fun u : ℂ ↦ Complex.sqrt (sqrtArgQ u)) q
  exact
    (analyticOnNhd_complexSqrt_slitPlane _ (sqrtArgQ_mem_slitPlane hq)).comp_of_eq
      (analyticOnNhd_sqrtArgQ_qHighBall q hq) rfl

lemma analyticOnNhd_candidateQ_qHighBall :
    AnalyticOnNhd ℂ candidateQ qHighBall := by
  intro q hq
  have hF : AnalyticAt ℂ (fun u ↦ hyperF (zQ u)) q :=
    (analyticAt_hyperF_of_norm_lt_one (norm_zQ_lt_one_on_qHighBall hq)).comp_of_eq
      (analyticOnNhd_zQ_qHighBall q hq) rfl
  change AnalyticAt ℂ
    (fun u : ℂ ↦ hyperF (zQ u) ^ 2 * e4Q u / e6Q u) q
  exact ((hF.pow 2).mul
      (analyticOnNhd_e4Q q (qHighBall_subset_unitBall hq))).div
    (analyticOnNhd_e6Q q (qHighBall_subset_unitBall hq))
    (e6Q_ne_zero_on_qHighBall hq)

lemma principalSqrtQ_sq (q : ℂ) :
    principalSqrtQ q ^ 2 = sqrtArgQ q := by
  simp [principalSqrtQ, Complex.sqrt]

lemma candidateQ_sq {q : ℂ} (hq : q ∈ qHighBall) :
    candidateQ q ^ 2 = sqrtArgQ q := by
  have hF := hyperF_zQ_pow_four_eq_e4Q hq
  have h4 := e4Q_ne_zero_on_qHighBall hq
  have h6 := e6Q_ne_zero_on_qHighBall hq
  rw [candidateQ, sqrtArgQ]
  rw [show (hyperF (zQ q) ^ 2 * e4Q q / e6Q q) ^ 2 =
      hyperF (zQ q) ^ 4 * e4Q q ^ 2 / e6Q q ^ 2 by ring]
  rw [hF]
  simp only [zQ, Pi.div_apply, Pi.sub_apply, Pi.pow_apply]
  field_simp [h4, h6]
  ring

lemma sqrtArgQ_zero : sqrtArgQ 0 = 1 := by
  simp [sqrtArgQ, zQ_zero]

lemma principalSqrtQ_zero : principalSqrtQ 0 = 1 := by
  simp [principalSqrtQ, sqrtArgQ_zero]

lemma candidateQ_zero : candidateQ 0 = 1 := by
  simp [candidateQ, zQ_zero, hyperF_zero, e4Q_zero, e6Q_zero]

lemma principalSqrtQ_eventuallyEq_candidateQ :
    principalSqrtQ =ᶠ[nhds (0 : ℂ)] candidateQ := by
  have hcont : ContinuousAt
      (fun q : ℂ ↦ principalSqrtQ q + candidateQ q) 0 :=
    (analyticOnNhd_principalSqrtQ_qHighBall 0 zero_mem_qHighBall).continuousAt.add
      (analyticOnNhd_candidateQ_qHighBall 0 zero_mem_qHighBall).continuousAt
  have hne : principalSqrtQ 0 + candidateQ 0 ≠ 0 := by
    rw [principalSqrtQ_zero, candidateQ_zero]
    norm_num
  filter_upwards [hcont.eventually_ne hne,
      Metric.isOpen_ball.eventually_mem zero_mem_qHighBall] with q hsum hq
  have hprod :
      (principalSqrtQ q - candidateQ q) *
          (principalSqrtQ q + candidateQ q) = 0 := by
    calc
      _ = principalSqrtQ q ^ 2 - candidateQ q ^ 2 := by ring
      _ = 0 := by rw [principalSqrtQ_sq, candidateQ_sq hq, sub_self]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right hsum)

lemma principalSqrtQ_eq_candidateQ {q : ℂ} (hq : q ∈ qHighBall) :
    principalSqrtQ q = candidateQ q := by
  exact AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
    analyticOnNhd_principalSqrtQ_qHighBall
    analyticOnNhd_candidateQ_qHighBall
    Metric.isPreconnected_ball zero_mem_qHighBall
    principalSqrtQ_eventuallyEq_candidateQ hq

lemma inv_one_sub_inv_eq_div_sub_one {x : ℂ} (hx : x ≠ 0) :
    (1 - x⁻¹)⁻¹ = x / (x - 1) := by
  rcases eq_or_ne (x - 1) 0 with h | h
  · rw [sub_eq_zero.mp h]
    simp
  · field_simp [hx, h]

lemma principal_sqrt_modular_identity {z : ℍ} (hz : 5 / 4 < z.im) :
    Complex.sqrt (modularJ z / (modularJ z - 1)) =
      hyperF (modularJ z)⁻¹ ^ 2 * E₄ z / E₆ z := by
  have hhigh := hz
  have hqnorm :
      ‖Function.Periodic.qParam (1 : ℝ) (z : ℂ)‖ < qHighRadius := by
    apply (Function.Periodic.norm_qParam_lt_iff one_pos (5 / 4) (z : ℂ)).mpr at hz
    simpa [qHighRadius] using hz
  have hqmem :
      Function.Periodic.qParam (1 : ℝ) (z : ℂ) ∈ qHighBall := by
    simpa [qHighBall, mem_ball_zero_iff] using hqnorm
  have h := principalSqrtQ_eq_candidateQ hqmem
  simp only [principalSqrtQ, candidateQ, sqrtArgQ] at h
  rw [zQ_qParam_eq_inv_J, e4Q_qParam, e6Q_qParam] at h
  have h' : Complex.sqrt ((1 - (modularJ z)⁻¹)⁻¹) =
      hyperF (modularJ z)⁻¹ ^ 2 * E₄ z / E₆ z := by
    simpa only [modularJ] using h
  rw [inv_one_sub_inv_eq_div_sub_one
    (modularJ_ne_zero_on_high_half_plane hhigh)] at h'
  exact h'

def hyperSquare (w : ℂ) : ℂ := hyperF w ^ 2

lemma analyticAt_hyperSquare_of_norm_lt_one {w : ℂ} (hw : ‖w‖ < 1) :
    AnalyticAt ℂ hyperSquare w := by
  change AnalyticAt ℂ (fun u : ℂ ↦ hyperF u ^ 2) w
  exact (analyticAt_hyperF_of_norm_lt_one hw).pow 2

lemma hyperSquare_zQ_sq_eq_e4Q {q : ℂ} (hq : q ∈ qHighBall) :
    hyperSquare (zQ q) ^ 2 = e4Q q := by
  rw [hyperSquare]
  have h := hyperF_zQ_pow_four_eq_e4Q hq
  ring_nf at h ⊢
  exact h

lemma hyperSquare_zQ_ne_zero {q : ℂ} (hq : q ∈ qHighBall) :
    hyperSquare (zQ q) ≠ 0 := by
  intro hzero
  have hsq := hyperSquare_zQ_sq_eq_e4Q hq
  have h4 := e4Q_ne_zero_on_qHighBall hq
  apply h4
  rw [← hsq, hzero]
  norm_num

lemma hyperSquare_zQ_derivative_relation {q : ℂ} (hq : q ∈ qHighBall) :
    2 * hyperSquare (zQ q) * deriv hyperSquare (zQ q) * deriv zQ q =
      deriv e4Q q := by
  have hH : HasDerivAt hyperSquare (deriv hyperSquare (zQ q)) (zQ q) :=
    (analyticAt_hyperSquare_of_norm_lt_one
      (norm_zQ_lt_one_on_qHighBall hq)).differentiableAt.hasDerivAt
  have hz : HasDerivAt zQ (deriv zQ q) q :=
    (analyticOnNhd_zQ_qHighBall q hq).differentiableAt.hasDerivAt
  have hcomp := hH.comp q hz
  have hleft : HasDerivAt (fun u : ℂ ↦ hyperSquare (zQ u) ^ 2)
      ((2 : ℂ) * hyperSquare (zQ q) ^ (2 - 1) *
        (deriv hyperSquare (zQ q) * deriv zQ q)) q := by
    apply (hcomp.pow 2).congr_of_eventuallyEq
    exact Filter.Eventually.of_forall (fun _ ↦ rfl)
  have heq :
      (fun u : ℂ ↦ hyperSquare (zQ u) ^ 2) =ᶠ[nhds q] e4Q := by
    filter_upwards [Metric.isOpen_ball.eventually_mem hq] with u hu
    exact hyperSquare_zQ_sq_eq_e4Q hu
  have hd := heq.deriv_eq
  rw [hleft.deriv] at hd
  norm_num at hd ⊢
  ring_nf at hd ⊢
  exact hd

lemma hyperSquare_derivative_identity_q {q : ℂ} (hq : q ∈ qHighBall) :
    zQ q * deriv hyperSquare (zQ q) =
      hyperSquare (zQ q) * (e2Q q * e4Q q / e6Q q - 1) / 6 := by
  have h4 := e4Q_ne_zero_on_qHighBall hq
  have h6 := e6Q_ne_zero_on_qHighBall hq
  have hH := hyperSquare_zQ_ne_zero hq
  have hD := hyperSquare_zQ_derivative_relation hq
  have hcoord := q_mul_deriv_zQ (qHighBall_subset_unitBall hq) h4
  have hR := q_ramanujan_E4 (qHighBall_subset_unitBall hq)
  have hsq := hyperSquare_zQ_sq_eq_e4Q hq
  have hcoord' : q * deriv zQ q * e4Q q = zQ q * e6Q q := by
    field_simp [h4] at hcoord
    exact hcoord
  have hR' : 3 * q * deriv e4Q q = e2Q q * e4Q q - e6Q q := by
    field_simp at hR
    linear_combination hR
  have hmul :
      6 * hyperSquare (zQ q) * deriv hyperSquare (zQ q) *
          zQ q * e6Q q =
        e4Q q * (e2Q q * e4Q q - e6Q q) := by
    calc
      _ = 6 * hyperSquare (zQ q) * deriv hyperSquare (zQ q) *
          (q * deriv zQ q * e4Q q) := by rw [hcoord']; ring
      _ = 3 * q * e4Q q *
          (2 * hyperSquare (zQ q) * deriv hyperSquare (zQ q) *
            deriv zQ q) := by ring
      _ = 3 * q * e4Q q * deriv e4Q q := by rw [hD]
      _ = e4Q q * (3 * q * deriv e4Q q) := by ring
      _ = e4Q q * (e2Q q * e4Q q - e6Q q) := by rw [hR']
  have hmul' :
      6 * hyperSquare (zQ q) * deriv hyperSquare (zQ q) *
          zQ q * e6Q q =
        hyperSquare (zQ q) ^ 2 * (e2Q q * e4Q q - e6Q q) := by
    rw [hsq]
    exact hmul
  have hcancel :
      6 * deriv hyperSquare (zQ q) * zQ q * e6Q q =
        hyperSquare (zQ q) * (e2Q q * e4Q q - e6Q q) := by
    apply mul_left_cancel₀ hH
    calc
      hyperSquare (zQ q) *
          (6 * deriv hyperSquare (zQ q) * zQ q * e6Q q) =
        6 * hyperSquare (zQ q) * deriv hyperSquare (zQ q) *
          zQ q * e6Q q := by ring
      _ = hyperSquare (zQ q) ^ 2 *
          (e2Q q * e4Q q - e6Q q) := hmul'
      _ = hyperSquare (zQ q) *
          (hyperSquare (zQ q) *
            (e2Q q * e4Q q - e6Q q)) := by ring
  field_simp [h6]
  ring_nf at hcancel ⊢
  exact hcancel

lemma hyperSquare_derivative_modular_identity {z : ℍ} (hz : 5 / 4 < z.im) :
    (modularJ z)⁻¹ * deriv hyperSquare (modularJ z)⁻¹ =
      hyperSquare (modularJ z)⁻¹ *
        (E2 z * E₄ z / E₆ z - 1) / 6 := by
  have hqnorm :
      ‖Function.Periodic.qParam (1 : ℝ) (z : ℂ)‖ < qHighRadius := by
    apply (Function.Periodic.norm_qParam_lt_iff one_pos (5 / 4) (z : ℂ)).mpr at hz
    simpa [qHighRadius] using hz
  have hqmem :
      Function.Periodic.qParam (1 : ℝ) (z : ℂ) ∈ qHighBall := by
    simpa [qHighBall, mem_ball_zero_iff] using hqnorm
  have h := hyperSquare_derivative_identity_q hqmem
  rw [zQ_qParam_eq_inv_J, e2Q_qParam, e4Q_qParam, e6Q_qParam] at h
  simpa only [modularJ] using h

def E2star (z : ℍ) : ℂ :=
  E2 z - 3 / ((Real.pi * z.im : ℝ) : ℂ)

def s2 (z : ℍ) : ℂ := E₄ z / E₆ z * E2star z

lemma differentiated_modular_identity {z : ℍ} (hz : 5 / 4 < z.im) :
    1 / (2 * ((Real.pi * z.im : ℝ) : ℂ)) *
        Complex.sqrt (modularJ z / (modularJ z - 1)) =
      (1 - s2 z) / 6 * hyperSquare (modularJ z)⁻¹ +
        (modularJ z)⁻¹ * deriv hyperSquare (modularJ z)⁻¹ := by
  have hsqrt := principal_sqrt_modular_identity hz
  have hder := hyperSquare_derivative_modular_identity hz
  have h6 := E6_ne_zero_on_high_half_plane hz
  have hpireal : Real.pi * z.im ≠ 0 :=
    mul_ne_zero Real.pi_ne_zero z.im_pos.ne'
  have hpi : ((Real.pi * z.im : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast hpireal
  rw [hsqrt, hder]
  simp only [hyperSquare]
  unfold s2 E2star
  field_simp [h6, hpi]
  ring

def chudnovskyHyperCoeff (n : ℕ) : ℂ :=
  (Nat.factorial (6 * n) : ℂ) /
    ((Nat.factorial (3 * n) : ℂ) * (Nat.factorial n : ℂ) ^ 3 *
      (1728 : ℂ) ^ n)

lemma chudnovskyHyperCoeff_zero : chudnovskyHyperCoeff 0 = 1 := by
  norm_num [chudnovskyHyperCoeff]

lemma chudnovskyHyperCoeff_ne_zero (n : ℕ) :
    chudnovskyHyperCoeff n ≠ 0 := by
  apply div_ne_zero
  · exact_mod_cast (Nat.factorial_ne_zero (6 * n))
  · exact mul_ne_zero
      (mul_ne_zero
        (by exact_mod_cast (Nat.factorial_ne_zero (3 * n)))
        (pow_ne_zero 3 (by exact_mod_cast n.factorial_ne_zero)))
      (pow_ne_zero n (by norm_num))

lemma factorial_six_succ (n : ℕ) :
    Nat.factorial (6 * (n + 1)) =
      (6 * n + 6) * (6 * n + 5) * (6 * n + 4) *
        (6 * n + 3) * (6 * n + 2) * (6 * n + 1) *
          Nat.factorial (6 * n) := by
  rw [show 6 * (n + 1) = 6 * n + 6 by omega]
  rw [show 6 * n + 6 = (6 * n + 5) + 1 by omega, Nat.factorial_succ]
  rw [show 6 * n + 5 = (6 * n + 4) + 1 by omega, Nat.factorial_succ]
  rw [show 6 * n + 4 = (6 * n + 3) + 1 by omega, Nat.factorial_succ]
  rw [show 6 * n + 3 = (6 * n + 2) + 1 by omega, Nat.factorial_succ]
  rw [show 6 * n + 2 = (6 * n + 1) + 1 by omega, Nat.factorial_succ]
  rw [show 6 * n + 1 = 6 * n + 1 by rfl, Nat.factorial_succ]
  ring

lemma factorial_three_succ (n : ℕ) :
    Nat.factorial (3 * (n + 1)) =
      (3 * n + 3) * (3 * n + 2) * (3 * n + 1) *
        Nat.factorial (3 * n) := by
  rw [show 3 * (n + 1) = 3 * n + 3 by omega]
  rw [show 3 * n + 3 = (3 * n + 2) + 1 by omega, Nat.factorial_succ]
  rw [show 3 * n + 2 = (3 * n + 1) + 1 by omega, Nat.factorial_succ]
  rw [show 3 * n + 1 = 3 * n + 1 by rfl, Nat.factorial_succ]
  ring

lemma chudnovskyHyperCoeff_recurrence (n : ℕ) :
    72 * (n + 1 : ℂ) ^ 3 * chudnovskyHyperCoeff (n + 1) =
      (6 * n + 1 : ℂ) * (2 * n + 1 : ℂ) * (6 * n + 5 : ℂ) *
        chudnovskyHyperCoeff n := by
  have h6 := factorial_six_succ n
  have h3 := factorial_three_succ n
  have hn : (Nat.factorial n : ℂ) ≠ 0 := by
    exact_mod_cast n.factorial_ne_zero
  have h3n : (Nat.factorial (3 * n) : ℂ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero (3 * n)
  have h6n : (Nat.factorial (6 * n) : ℂ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero (6 * n)
  have hn1 : (n + 1 : ℂ) ≠ 0 := by exact_mod_cast n.succ_ne_zero
  have h31 : 3 * (n : ℂ) + 1 ≠ 0 := by
    exact_mod_cast (by omega : 3 * n + 1 ≠ 0)
  have h32 : 3 * (n : ℂ) + 2 ≠ 0 := by
    exact_mod_cast (by omega : 3 * n + 2 ≠ 0)
  have h33 : 3 * (n : ℂ) + 3 ≠ 0 := by
    exact_mod_cast (by omega : 3 * n + 3 ≠ 0)
  have hden : ((n : ℂ) * 3 + 2) * ((n : ℂ) * 3 + 1) ≠ 0 := by
    exact mul_ne_zero (by simpa [mul_comm] using h32)
      (by simpa [mul_comm] using h31)
  have hpoly : 2 + (n : ℂ) * 9 + (n : ℂ) ^ 2 * 9 ≠ 0 := by
    have heq : 2 + (n : ℂ) * 9 + (n : ℂ) ^ 2 * 9 =
        ((n : ℂ) * 3 + 2) * ((n : ℂ) * 3 + 1) := by ring
    rw [heq]
    exact hden
  rw [chudnovskyHyperCoeff, chudnovskyHyperCoeff, h6, h3,
    Nat.factorial_succ, pow_succ]
  push_cast
  field_simp [hn, h3n, h6n, hn1, h31, h32, h33]
  all_goals
    try field_simp [hden]
    ring_nf
    try field_simp [hpoly]
    ring

lemma chudnovskyHyperCoeff_norm_ratio (n : ℕ) :
    ‖chudnovskyHyperCoeff n‖ / ‖chudnovskyHyperCoeff (n + 1)‖ =
      ((6 + 6 * n : ℝ) / (1 + 6 * n)) *
        ((2 + 2 * n : ℝ) / (1 + 2 * n)) *
          ((6 + 6 * n : ℝ) / (5 + 6 * n)) := by
  have h := congrArg norm (chudnovskyHyperCoeff_recurrence n)
  have hgn := norm_ne_zero_iff.mpr (chudnovskyHyperCoeff_ne_zero n)
  have hgs := norm_ne_zero_iff.mpr (chudnovskyHyperCoeff_ne_zero (n + 1))
  norm_num [norm_mul, norm_pow] at h
  have hnorm (a b : ℕ) :
      ‖(a : ℂ) + (n : ℂ) * b‖ = (a + n * b : ℕ) := by
    rw [show (a : ℂ) + (n : ℂ) * b = ((a + n * b : ℕ) : ℂ) by
      push_cast
      ring, Complex.norm_natCast]
  have hnrm1 : ‖(n : ℂ) + 1‖ = (n + 1 : ℕ) := by
    simpa [mul_comm, add_comm] using hnorm 1 1
  have hnrm6 : ‖6 * (n : ℂ) + 1‖ = (6 * n + 1 : ℕ) := by
    simpa [mul_comm, add_comm] using hnorm 1 6
  have hnrm2 : ‖2 * (n : ℂ) + 1‖ = (2 * n + 1 : ℕ) := by
    simpa [mul_comm, add_comm] using hnorm 1 2
  have hnrm5 : ‖6 * (n : ℂ) + 5‖ = (6 * n + 5 : ℕ) := by
    simpa [mul_comm, add_comm] using hnorm 5 6
  rw [hnrm1, hnrm6, hnrm2, hnrm5] at h
  push_cast at h ⊢
  field_simp [hgn, hgs]
  ring_nf at h ⊢
  linear_combination -h

def chudnovskyHyperSeries : FormalMultilinearSeries ℂ ℂ ℂ :=
  FormalMultilinearSeries.ofScalars ℂ chudnovskyHyperCoeff

lemma chudnovskyHyperSeries_radius : chudnovskyHyperSeries.radius = 1 := by
  apply FormalMultilinearSeries.ofScalars_radius_eq_of_tendsto ℂ _ one_ne_zero
  simp_rw [chudnovskyHyperCoeff_norm_ratio]
  have h1 : Tendsto (fun n : ℕ ↦ (6 + 6 * n : ℝ) / (1 + 6 * n))
      atTop (nhds 1) := by
    simpa using tendsto_add_mul_div_add_mul_atTop_nhds (6 : ℝ) 1 6
      (by norm_num : (6 : ℝ) ≠ 0)
  have h2 : Tendsto (fun n : ℕ ↦ (2 + 2 * n : ℝ) / (1 + 2 * n))
      atTop (nhds 1) := by
    simpa using tendsto_add_mul_div_add_mul_atTop_nhds (2 : ℝ) 1 2
      (by norm_num : (2 : ℝ) ≠ 0)
  have h3 : Tendsto (fun n : ℕ ↦ (6 + 6 * n : ℝ) / (5 + 6 * n))
      atTop (nhds 1) := by
    simpa using tendsto_add_mul_div_add_mul_atTop_nhds (6 : ℝ) 5 6
      (by norm_num : (6 : ℝ) ≠ 0)
  simpa only [NNReal.coe_one, one_mul] using (h1.mul h2).mul h3

def hyperPowerSeries : PowerSeries ℂ := PowerSeries.mk hyperCoeff

def chudnovskyPowerSeries : PowerSeries ℂ :=
  PowerSeries.mk chudnovskyHyperCoeff

lemma hyperCoeff_zero_value : hyperCoeff 0 = 1 := by
  norm_num [hyperCoeff, ordinaryHypergeometricCoefficient]

def powerSeriesTheta (p : PowerSeries ℂ) : PowerSeries ℂ :=
  PowerSeries.X * PowerSeries.derivative p

@[simp] lemma coeff_hyperPowerSeries (n : ℕ) :
    PowerSeries.coeff n hyperPowerSeries = hyperCoeff n := by
  simp [hyperPowerSeries]

@[simp] lemma coeff_chudnovskyPowerSeries (n : ℕ) :
    PowerSeries.coeff n chudnovskyPowerSeries = chudnovskyHyperCoeff n := by
  simp [chudnovskyPowerSeries]

lemma coeff_powerSeriesTheta (p : PowerSeries ℂ) (n : ℕ) :
    PowerSeries.coeff n (powerSeriesTheta p) =
      (n : ℂ) * PowerSeries.coeff n p := by
  cases n with
  | zero => simp [powerSeriesTheta]
  | succ n =>
      rw [powerSeriesTheta, PowerSeries.coeff_succ_X_mul,
        PowerSeries.coeff_derivative]
      push_cast
      ring

lemma powerSeriesTheta_add (p q : PowerSeries ℂ) :
    powerSeriesTheta (p + q) = powerSeriesTheta p + powerSeriesTheta q := by
  simp only [powerSeriesTheta, map_add]
  ring

lemma powerSeriesTheta_mul (p q : PowerSeries ℂ) :
    powerSeriesTheta (p * q) =
      powerSeriesTheta p * q + p * powerSeriesTheta q := by
  rw [powerSeriesTheta, (PowerSeries.derivative (R := ℂ)).leibniz]
  simp only [smul_eq_mul]
  unfold powerSeriesTheta
  ring

lemma powerSeriesTheta_C_mul (a : ℂ) (p : PowerSeries ℂ) :
    powerSeriesTheta (PowerSeries.C a * p) =
      PowerSeries.C a * powerSeriesTheta p := by
  rw [powerSeriesTheta_mul]
  simp [powerSeriesTheta]

lemma powerSeriesTheta_natCast_mul (n : ℕ) (p : PowerSeries ℂ) :
    powerSeriesTheta ((n : PowerSeries ℂ) * p) =
      (n : PowerSeries ℂ) * powerSeriesTheta p := by
  rw [powerSeriesTheta_mul]
  simp [powerSeriesTheta]

lemma powerSeriesTheta_X :
    powerSeriesTheta (PowerSeries.X : PowerSeries ℂ) = PowerSeries.X := by
  simp [powerSeriesTheta]

lemma hyperPowerSeries_gauss :
    powerSeriesTheta (powerSeriesTheta hyperPowerSeries) =
      PowerSeries.X *
        (powerSeriesTheta (powerSeriesTheta hyperPowerSeries) +
          PowerSeries.C (1 / 2 : ℂ) * powerSeriesTheta hyperPowerSeries +
          PowerSeries.C (5 / 144 : ℂ) * hyperPowerSeries) := by
  ext n
  cases n with
  | zero => simp [coeff_powerSeriesTheta]
  | succ n =>
      rw [coeff_powerSeriesTheta, coeff_powerSeriesTheta,
        PowerSeries.coeff_succ_X_mul]
      simp only [map_add, PowerSeries.coeff_C_mul,
        coeff_powerSeriesTheta, coeff_hyperPowerSeries]
      have h := hyperCoeff_recurrence n
      push_cast at h ⊢
      ring_nf at h ⊢
      linear_combination h / 144

lemma powerSeries_C_natCast (n : ℕ) :
    PowerSeries.C (n : ℂ) = (n : PowerSeries ℂ) := by
  rw [PowerSeries.C_eq_algebraMap, map_natCast]

lemma powerSeries_C_two :
    PowerSeries.C (2 : ℂ) = (2 : PowerSeries ℂ) := by
  simpa only [Nat.cast_ofNat] using powerSeries_C_natCast 2

lemma powerSeries_C_six :
    PowerSeries.C (6 : ℂ) = (6 : PowerSeries ℂ) := by
  simpa only [Nat.cast_ofNat] using powerSeries_C_natCast 6

lemma powerSeries_C_eight :
    PowerSeries.C (8 : ℂ) = (8 : PowerSeries ℂ) := by
  simpa only [Nat.cast_ofNat] using powerSeries_C_natCast 8

lemma powerSeriesTheta_sq (p : PowerSeries ℂ) :
    powerSeriesTheta (p ^ 2) =
      p * powerSeriesTheta p + p * powerSeriesTheta p := by
  rw [pow_two, powerSeriesTheta_mul]
  ring

lemma powerSeriesTheta_sq_two (p : PowerSeries ℂ) :
    powerSeriesTheta (powerSeriesTheta (p ^ 2)) =
      (powerSeriesTheta p) ^ 2 + (powerSeriesTheta p) ^ 2 +
        p * powerSeriesTheta (powerSeriesTheta p) +
          p * powerSeriesTheta (powerSeriesTheta p) := by
  rw [powerSeriesTheta_sq]
  simp only [powerSeriesTheta_add, powerSeriesTheta_mul]
  ring

lemma powerSeriesTheta_sq_three (p : PowerSeries ℂ) :
    powerSeriesTheta (powerSeriesTheta (powerSeriesTheta (p ^ 2))) =
      (6 : PowerSeries ℂ) *
          (powerSeriesTheta p * powerSeriesTheta (powerSeriesTheta p)) +
        (2 : PowerSeries ℂ) *
          (p * powerSeriesTheta
            (powerSeriesTheta (powerSeriesTheta p))) := by
  rw [powerSeriesTheta_sq_two]
  simp only [powerSeriesTheta_add, powerSeriesTheta_mul,
    powerSeriesTheta_sq]
  ring

lemma hyperPowerSeries_gauss_deriv :
    powerSeriesTheta (powerSeriesTheta (powerSeriesTheta hyperPowerSeries)) =
      powerSeriesTheta (powerSeriesTheta hyperPowerSeries) +
        PowerSeries.X *
          (powerSeriesTheta
              (powerSeriesTheta (powerSeriesTheta hyperPowerSeries)) +
            PowerSeries.C (1 / 2 : ℂ) *
              powerSeriesTheta (powerSeriesTheta hyperPowerSeries) +
            PowerSeries.C (5 / 144 : ℂ) *
              powerSeriesTheta hyperPowerSeries) := by
  have h := congrArg powerSeriesTheta hyperPowerSeries_gauss
  rw [powerSeriesTheta_mul, powerSeriesTheta_X,
    powerSeriesTheta_add, powerSeriesTheta_add,
    powerSeriesTheta_C_mul, powerSeriesTheta_C_mul,
    ← hyperPowerSeries_gauss] at h
  exact h

lemma powerSeries_natCast_mul_C (n : ℕ) (a : ℂ) :
    (n : PowerSeries ℂ) * PowerSeries.C a =
      PowerSeries.C ((n : ℂ) * a) := by
  calc
    _ = PowerSeries.C (n : ℂ) * PowerSeries.C a :=
      congrArg (fun r : PowerSeries ℂ ↦ r * PowerSeries.C a)
        (powerSeries_C_natCast n).symm
    _ = _ := (map_mul (PowerSeries.C : ℂ →+* PowerSeries ℂ) _ _).symm

lemma powerSeries_one_add_C (a : ℂ) :
    (1 : PowerSeries ℂ) + PowerSeries.C a = PowerSeries.C (1 + a) := by
  calc
    _ = PowerSeries.C (1 : ℂ) + PowerSeries.C a :=
      congrArg (fun r : PowerSeries ℂ ↦ r + PowerSeries.C a)
        (map_one (PowerSeries.C : ℂ →+* PowerSeries ℂ)).symm
    _ = _ := (map_add (PowerSeries.C : ℂ →+* PowerSeries ℂ) _ _).symm

lemma powerSeries_scalar_three_halves_left :
    (2 : PowerSeries ℂ) * PowerSeries.C (3 / 2 : ℂ) =
      (6 : PowerSeries ℂ) * PowerSeries.C (1 / 2 : ℂ) := by
  have h : (2 : ℕ) • (3 / 2 : ℂ) = (6 : ℕ) • (1 / 2 : ℂ) := by
    norm_num
  have hc := congrArg (PowerSeries.C : ℂ →+* PowerSeries ℂ) h
  simpa only [nsmul_eq_mul, map_mul, Nat.cast_ofNat,
    powerSeries_C_two, powerSeries_C_six] using hc

lemma powerSeries_scalar_three_halves_right :
    (2 : PowerSeries ℂ) * PowerSeries.C (3 / 2 : ℂ) =
      (2 : PowerSeries ℂ) *
        (1 + PowerSeries.C (1 / 2 : ℂ)) := by
  rw [powerSeries_one_add_C]
  norm_num

lemma powerSeries_scalar_twenty_three :
    (2 : PowerSeries ℂ) * PowerSeries.C (23 / 36 : ℂ) =
      (8 : PowerSeries ℂ) * PowerSeries.C (5 / 144 : ℂ) +
        (2 : PowerSeries ℂ) * PowerSeries.C (1 / 2 : ℂ) := by
  have h : (2 : ℕ) • (23 / 36 : ℂ) =
      (8 : ℕ) • (5 / 144 : ℂ) + (2 : ℕ) • (1 / 2 : ℂ) := by
    norm_num
  have hc := congrArg (PowerSeries.C : ℂ →+* PowerSeries ℂ) h
  simpa only [nsmul_eq_mul, map_mul, map_add, Nat.cast_ofNat,
    powerSeries_C_two, powerSeries_C_eight] using hc

lemma powerSeries_scalar_five_over_seventy_two :
    PowerSeries.C (5 / 72 : ℂ) =
      (2 : PowerSeries ℂ) * PowerSeries.C (5 / 144 : ℂ) := by
  have h : (5 / 72 : ℂ) = (2 : ℕ) • (5 / 144 : ℂ) := by
    norm_num
  have hc := congrArg (PowerSeries.C : ℂ →+* PowerSeries ℂ) h
  simpa only [nsmul_eq_mul, map_mul, Nat.cast_ofNat,
    powerSeries_C_two] using hc

lemma hyperPowerSeries_square_expanded_equation :
    powerSeriesTheta
        (powerSeriesTheta (powerSeriesTheta (hyperPowerSeries ^ 2))) =
      PowerSeries.X *
        (powerSeriesTheta
            (powerSeriesTheta (powerSeriesTheta (hyperPowerSeries ^ 2))) +
          (6 : PowerSeries ℂ) * PowerSeries.C (1 / 2 : ℂ) *
            (powerSeriesTheta hyperPowerSeries) ^ 2 +
          (2 : PowerSeries ℂ) *
            (1 + PowerSeries.C (1 / 2 : ℂ)) *
              (hyperPowerSeries *
                powerSeriesTheta (powerSeriesTheta hyperPowerSeries)) +
          ((8 : PowerSeries ℂ) * PowerSeries.C (5 / 144 : ℂ) +
              (2 : PowerSeries ℂ) * PowerSeries.C (1 / 2 : ℂ)) *
            (hyperPowerSeries * powerSeriesTheta hyperPowerSeries) +
          (2 : PowerSeries ℂ) * PowerSeries.C (5 / 144 : ℂ) *
            hyperPowerSeries ^ 2) := by
  rw [powerSeriesTheta_sq_three]
  have hg := hyperPowerSeries_gauss
  have hd := hyperPowerSeries_gauss_deriv
  linear_combination
    ((6 : PowerSeries ℂ) * powerSeriesTheta hyperPowerSeries +
      (2 : PowerSeries ℂ) * hyperPowerSeries) * hg +
    ((2 : PowerSeries ℂ) * hyperPowerSeries) * hd

lemma hyperPowerSeries_symmetric_square :
    powerSeriesTheta
        (powerSeriesTheta (powerSeriesTheta (hyperPowerSeries ^ 2))) =
      PowerSeries.X *
        (powerSeriesTheta
            (powerSeriesTheta (powerSeriesTheta (hyperPowerSeries ^ 2))) +
          PowerSeries.C (3 / 2 : ℂ) *
            powerSeriesTheta (powerSeriesTheta (hyperPowerSeries ^ 2)) +
          PowerSeries.C (23 / 36 : ℂ) *
            powerSeriesTheta (hyperPowerSeries ^ 2) +
          PowerSeries.C (5 / 72 : ℂ) * hyperPowerSeries ^ 2) := by
  have hinside :
      powerSeriesTheta
          (powerSeriesTheta (powerSeriesTheta (hyperPowerSeries ^ 2))) +
        PowerSeries.C (3 / 2 : ℂ) *
          powerSeriesTheta (powerSeriesTheta (hyperPowerSeries ^ 2)) +
        PowerSeries.C (23 / 36 : ℂ) *
          powerSeriesTheta (hyperPowerSeries ^ 2) +
        PowerSeries.C (5 / 72 : ℂ) * hyperPowerSeries ^ 2 =
      powerSeriesTheta
          (powerSeriesTheta (powerSeriesTheta (hyperPowerSeries ^ 2))) +
        (6 : PowerSeries ℂ) * PowerSeries.C (1 / 2 : ℂ) *
          (powerSeriesTheta hyperPowerSeries) ^ 2 +
        (2 : PowerSeries ℂ) *
          (1 + PowerSeries.C (1 / 2 : ℂ)) *
            (hyperPowerSeries *
              powerSeriesTheta (powerSeriesTheta hyperPowerSeries)) +
        ((8 : PowerSeries ℂ) * PowerSeries.C (5 / 144 : ℂ) +
            (2 : PowerSeries ℂ) * PowerSeries.C (1 / 2 : ℂ)) *
          (hyperPowerSeries * powerSeriesTheta hyperPowerSeries) +
        (2 : PowerSeries ℂ) * PowerSeries.C (5 / 144 : ℂ) *
          hyperPowerSeries ^ 2 := by
    rw [powerSeriesTheta_sq_two, powerSeriesTheta_sq]
    linear_combination
      ((powerSeriesTheta hyperPowerSeries) ^ 2) *
          powerSeries_scalar_three_halves_left +
        (hyperPowerSeries *
            powerSeriesTheta (powerSeriesTheta hyperPowerSeries)) *
          powerSeries_scalar_three_halves_right +
        (hyperPowerSeries * powerSeriesTheta hyperPowerSeries) *
          powerSeries_scalar_twenty_three +
        (hyperPowerSeries ^ 2) *
          powerSeries_scalar_five_over_seventy_two
  rw [hinside]
  exact hyperPowerSeries_square_expanded_equation

lemma chudnovskyPowerSeries_equation :
    powerSeriesTheta
        (powerSeriesTheta (powerSeriesTheta chudnovskyPowerSeries)) =
      PowerSeries.X *
        (powerSeriesTheta
            (powerSeriesTheta (powerSeriesTheta chudnovskyPowerSeries)) +
          PowerSeries.C (3 / 2 : ℂ) *
            powerSeriesTheta (powerSeriesTheta chudnovskyPowerSeries) +
          PowerSeries.C (23 / 36 : ℂ) *
            powerSeriesTheta chudnovskyPowerSeries +
          PowerSeries.C (5 / 72 : ℂ) * chudnovskyPowerSeries) := by
  ext n
  cases n with
  | zero => simp [coeff_powerSeriesTheta]
  | succ n =>
      rw [coeff_powerSeriesTheta, coeff_powerSeriesTheta,
        coeff_powerSeriesTheta, PowerSeries.coeff_succ_X_mul]
      simp only [map_add, PowerSeries.coeff_C_mul,
        coeff_powerSeriesTheta, coeff_chudnovskyPowerSeries]
      have h := chudnovskyHyperCoeff_recurrence n
      push_cast at h ⊢
      ring_nf at h ⊢
      linear_combination h / 72

lemma powerSeries_symmetric_coeff_recurrence (p : PowerSeries ℂ)
    (hp :
      powerSeriesTheta (powerSeriesTheta (powerSeriesTheta p)) =
        PowerSeries.X *
          (powerSeriesTheta (powerSeriesTheta (powerSeriesTheta p)) +
            PowerSeries.C (3 / 2 : ℂ) *
              powerSeriesTheta (powerSeriesTheta p) +
            PowerSeries.C (23 / 36 : ℂ) * powerSeriesTheta p +
            PowerSeries.C (5 / 72 : ℂ) * p))
    (n : ℕ) :
    72 * (n + 1 : ℂ) ^ 3 * PowerSeries.coeff (n + 1) p =
      (6 * n + 1 : ℂ) * (2 * n + 1 : ℂ) * (6 * n + 5 : ℂ) *
        PowerSeries.coeff n p := by
  have h := congrArg (PowerSeries.coeff (n + 1)) hp
  rw [coeff_powerSeriesTheta, coeff_powerSeriesTheta,
    coeff_powerSeriesTheta, PowerSeries.coeff_succ_X_mul] at h
  simp only [map_add, PowerSeries.coeff_C_mul,
    coeff_powerSeriesTheta] at h
  push_cast at h ⊢
  ring_nf at h ⊢
  linear_combination 72 * h

lemma hyperPowerSeries_sq_eq_chudnovskyPowerSeries :
    hyperPowerSeries ^ 2 = chudnovskyPowerSeries := by
  ext n
  induction n with
  | zero =>
      simp [hyperPowerSeries, chudnovskyPowerSeries, hyperCoeff_zero_value,
        chudnovskyHyperCoeff_zero]
  | succ n ih =>
      have hp := powerSeries_symmetric_coeff_recurrence
        (hyperPowerSeries ^ 2) hyperPowerSeries_symmetric_square n
      have hq := powerSeries_symmetric_coeff_recurrence
        chudnovskyPowerSeries chudnovskyPowerSeries_equation n
      rw [ih] at hp
      have hne : 72 * (n + 1 : ℂ) ^ 3 ≠ 0 := by
        exact mul_ne_zero (by norm_num)
          (pow_ne_zero 3 (by exact_mod_cast n.succ_ne_zero))
      apply mul_left_cancel₀ hne
      exact hp.trans hq.symm

lemma summable_norm_hyperCoeff_mul_pow {z : ℂ} (hz : ‖z‖ < 1) :
    Summable (fun n : ℕ ↦ ‖hyperCoeff n * z ^ n‖) := by
  have hmem : z ∈ Metric.eball (0 : ℂ)
      (ordinaryHypergeometricSeries ℂ
        (1 / 12 : ℂ) (5 / 12 : ℂ) 1).radius := by
    rw [mem_eball_zero_iff, hyperSeries_radius, ← ENNReal.coe_one,
      enorm_lt_coe]
    exact_mod_cast hz
  have h := (ordinaryHypergeometricSeries ℂ
    (1 / 12 : ℂ) (5 / 12 : ℂ) 1).summable_norm_apply hmem
  simpa only [ordinaryHypergeometricSeries,
    FormalMultilinearSeries.ofScalars_apply_eq, hyperCoeff, smul_eq_mul]
    using h

lemma summable_norm_chudnovskyHyperCoeff_mul_pow {z : ℂ} (hz : ‖z‖ < 1) :
    Summable (fun n : ℕ ↦ ‖chudnovskyHyperCoeff n * z ^ n‖) := by
  have hmem : z ∈ Metric.eball (0 : ℂ) chudnovskyHyperSeries.radius := by
    rw [mem_eball_zero_iff, chudnovskyHyperSeries_radius,
      ← ENNReal.coe_one, enorm_lt_coe]
    exact_mod_cast hz
  have h := chudnovskyHyperSeries.summable_norm_apply hmem
  simpa only [chudnovskyHyperSeries,
    FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul] using h

lemma hyperF_eq_tsum_hyperCoeff (z : ℂ) :
    hyperF z = ∑' n : ℕ, hyperCoeff n * z ^ n := by
  simp [hyperF, ordinaryHypergeometric_eq_tsum, hyperCoeff,
    ordinaryHypergeometricCoefficient, ascPochhammer_eval_one,
    smul_eq_mul]

lemma hyperCoeff_cauchy_antidiagonal (z : ℂ) (n : ℕ) :
    (∑ kl ∈ Finset.antidiagonal n,
        (hyperCoeff kl.1 * z ^ kl.1) *
          (hyperCoeff kl.2 * z ^ kl.2)) =
      chudnovskyHyperCoeff n * z ^ n := by
  have hcoeff := congrArg (PowerSeries.coeff n)
    hyperPowerSeries_sq_eq_chudnovskyPowerSeries
  rw [pow_two, PowerSeries.coeff_mul] at hcoeff
  simp only [coeff_hyperPowerSeries,
    coeff_chudnovskyPowerSeries] at hcoeff
  calc
    _ = ∑ kl ∈ Finset.antidiagonal n,
        (hyperCoeff kl.1 * hyperCoeff kl.2) * z ^ n := by
      apply Finset.sum_congr rfl
      intro kl hkl
      have hsum : kl.1 + kl.2 = n := Finset.mem_antidiagonal.mp hkl
      rw [← hsum, pow_add]
      ring
    _ = (∑ kl ∈ Finset.antidiagonal n,
        hyperCoeff kl.1 * hyperCoeff kl.2) * z ^ n := by
      rw [Finset.sum_mul]
    _ = _ := by rw [hcoeff]

lemma hyperSquare_eq_chudnovsky_tsum {z : ℂ} (hz : ‖z‖ < 1) :
    hyperSquare z = ∑' n : ℕ, chudnovskyHyperCoeff n * z ^ n := by
  rw [hyperSquare, hyperF_eq_tsum_hyperCoeff, pow_two,
    tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
      (summable_norm_hyperCoeff_mul_pow hz)
      (summable_norm_hyperCoeff_mul_pow hz)]
  exact tsum_congr (hyperCoeff_cauchy_antidiagonal z)

lemma chudnovskyHyperSeries_sum_eq_tsum (z : ℂ) :
    chudnovskyHyperSeries.sum z =
      ∑' n : ℕ, chudnovskyHyperCoeff n * z ^ n := by
  rw [FormalMultilinearSeries.sum]
  apply tsum_congr
  intro n
  rw [chudnovskyHyperSeries,
    FormalMultilinearSeries.ofScalars_apply_eq]
  simp only [smul_eq_mul]

lemma chudnovsky_derivSeries_term (z : ℂ) (n : ℕ) :
    (chudnovskyHyperSeries.derivSeries n fun _ ↦ z) 1 =
      (n + 1 : ℂ) * chudnovskyHyperCoeff (n + 1) * z ^ n := by
  rw [FormalMultilinearSeries.apply_eq_pow_smul_coeff, smul_apply,
    FormalMultilinearSeries.derivSeries_coeff_one]
  simp only [chudnovskyHyperSeries,
    FormalMultilinearSeries.coeff_ofScalars, nsmul_eq_mul, smul_eq_mul]
  push_cast
  ring

lemma hasDerivAt_chudnovskyHyperSeries_sum {z : ℂ} (hz : ‖z‖ < 1) :
    HasDerivAt chudnovskyHyperSeries.sum
      (∑' n : ℕ,
        (n + 1 : ℂ) * chudnovskyHyperCoeff (n + 1) * z ^ n) z := by
  have hlt : ‖z‖ₑ < chudnovskyHyperSeries.radius := by
    rw [chudnovskyHyperSeries_radius, ← ENNReal.coe_one, enorm_lt_coe]
    exact_mod_cast hz
  have hltD : ‖z‖ₑ < chudnovskyHyperSeries.derivSeries.radius :=
    hlt.trans_le chudnovskyHyperSeries.radius_le_radius_derivSeries
  have hmemD : z ∈ Metric.eball (0 : ℂ)
      chudnovskyHyperSeries.derivSeries.radius :=
    mem_eball_zero_iff.mpr hltD
  have hsD := chudnovskyHyperSeries.derivSeries.summable hmemD
  have hd := (chudnovskyHyperSeries.hasFDerivAt_sum hlt).hasDerivAt
  apply hd.congr_deriv
  change (chudnovskyHyperSeries.derivSeries.sum z) 1 = _
  calc
    _ = ∑' n : ℕ,
        (chudnovskyHyperSeries.derivSeries n fun _ ↦ z) 1 := by
      rw [FormalMultilinearSeries.sum]
      exact (ContinuousLinearMap.apply ℂ ℂ (1 : ℂ)).map_tsum hsD
    _ = _ := by
      exact tsum_congr (chudnovsky_derivSeries_term z)

lemma hasDerivAt_hyperSquare_series {z : ℂ} (hz : ‖z‖ < 1) :
    HasDerivAt hyperSquare
      (∑' n : ℕ,
        (n + 1 : ℂ) * chudnovskyHyperCoeff (n + 1) * z ^ n) z := by
  have hzmem : z ∈ Metric.ball (0 : ℂ) 1 := by
    simpa [Metric.mem_ball] using hz
  have heq : hyperSquare =ᶠ[nhds z] chudnovskyHyperSeries.sum := by
    filter_upwards [Metric.isOpen_ball.eventually_mem hzmem] with w hw
    have hwnorm : ‖w‖ < 1 := by simpa [Metric.mem_ball] using hw
    rw [hyperSquare_eq_chudnovsky_tsum hwnorm,
      chudnovskyHyperSeries_sum_eq_tsum]
  exact (hasDerivAt_chudnovskyHyperSeries_sum hz).congr_of_eventuallyEq heq

lemma deriv_hyperSquare_eq_series {z : ℂ} (hz : ‖z‖ < 1) :
    deriv hyperSquare z =
      ∑' n : ℕ,
        (n + 1 : ℂ) * chudnovskyHyperCoeff (n + 1) * z ^ n :=
  (hasDerivAt_hyperSquare_series hz).deriv

lemma summable_norm_chudnovsky_derivative_terms {z : ℂ} (hz : ‖z‖ < 1) :
    Summable (fun n : ℕ ↦
      ‖(n + 1 : ℂ) * chudnovskyHyperCoeff (n + 1) * z ^ n‖) := by
  have hlt : ‖z‖ₑ < chudnovskyHyperSeries.radius := by
    rw [chudnovskyHyperSeries_radius, ← ENNReal.coe_one, enorm_lt_coe]
    exact_mod_cast hz
  have hltD : ‖z‖ₑ < chudnovskyHyperSeries.derivSeries.radius :=
    hlt.trans_le chudnovskyHyperSeries.radius_le_radius_derivSeries
  have hmemD : z ∈ Metric.eball (0 : ℂ)
      chudnovskyHyperSeries.derivSeries.radius :=
    mem_eball_zero_iff.mpr hltD
  have hsD := chudnovskyHyperSeries.derivSeries.summable_norm_apply hmemD
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hsD
  rw [← chudnovsky_derivSeries_term z n]
  simpa using
    (chudnovskyHyperSeries.derivSeries n fun _ ↦ z).le_opNorm (1 : ℂ)

lemma summable_norm_chudnovsky_weighted_terms {z : ℂ} (hz : ‖z‖ < 1) :
    Summable (fun n : ℕ ↦
      ‖(n : ℂ) * chudnovskyHyperCoeff n * z ^ n‖) := by
  have hd := summable_norm_chudnovsky_derivative_terms hz
  have hshift : Summable (fun n : ℕ ↦
      ‖(n + 1 : ℂ) * chudnovskyHyperCoeff (n + 1) * z ^ (n + 1)‖) := by
    have hmul := hd.mul_left ‖z‖
    refine hmul.congr (fun n ↦ ?_)
    rw [← norm_mul, pow_succ]
    congr 1
    ring
  rw [← summable_nat_add_iff 1]
  simpa [add_comm] using hshift

lemma hyperSquare_euler_series {z : ℂ} (hz : ‖z‖ < 1) :
    z * deriv hyperSquare z =
      ∑' n : ℕ, (n : ℂ) * chudnovskyHyperCoeff n * z ^ n := by
  rw [deriv_hyperSquare_eq_series hz]
  have hd := (summable_norm_chudnovsky_derivative_terms hz).of_norm
  have hw := (summable_norm_chudnovsky_weighted_terms hz).of_norm
  calc
    z * (∑' n : ℕ,
        (n + 1 : ℂ) * chudnovskyHyperCoeff (n + 1) * z ^ n) =
        ∑' n : ℕ,
          z * ((n + 1 : ℂ) * chudnovskyHyperCoeff (n + 1) * z ^ n) := by
      rw [hd.tsum_mul_left]
    _ = ∑' n : ℕ,
        (n + 1 : ℂ) * chudnovskyHyperCoeff (n + 1) * z ^ (n + 1) := by
      apply tsum_congr
      intro n
      rw [pow_succ]
      ring
    _ = ∑' n : ℕ, (n : ℂ) * chudnovskyHyperCoeff n * z ^ n := by
      rw [hw.tsum_eq_zero_add]
      norm_num

lemma summable_norm_hypergeometric_linear_terms (a : ℂ) {z : ℂ}
    (hz : ‖z‖ < 1) :
    Summable (fun n : ℕ ↦
      ‖(a + n) * chudnovskyHyperCoeff n * z ^ n‖) := by
  have hg := summable_norm_chudnovskyHyperCoeff_mul_pow hz
  have hw := summable_norm_chudnovsky_weighted_terms hz
  have hmajor : Summable (fun n : ℕ ↦
      ‖a‖ * ‖chudnovskyHyperCoeff n * z ^ n‖ +
        ‖(n : ℂ) * chudnovskyHyperCoeff n * z ^ n‖) :=
    (hg.mul_left ‖a‖).add hw
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hmajor
  calc
    ‖(a + n) * chudnovskyHyperCoeff n * z ^ n‖ =
        ‖a * (chudnovskyHyperCoeff n * z ^ n) +
          (n : ℂ) * chudnovskyHyperCoeff n * z ^ n‖ := by
      congr 1
      ring
    _ ≤ ‖a * (chudnovskyHyperCoeff n * z ^ n)‖ +
        ‖(n : ℂ) * chudnovskyHyperCoeff n * z ^ n‖ := norm_add_le _ _
    _ = _ := by rw [norm_mul]

lemma specialized_hypergeometric_identity (a : ℂ) {z : ℂ} (hz : ‖z‖ < 1) :
    Summable (fun n : ℕ ↦
        ‖(a + n) * chudnovskyHyperCoeff n * z ^ n‖) ∧
      a * hyperSquare z + z * deriv hyperSquare z =
        ∑' n : ℕ, (a + n) * chudnovskyHyperCoeff n * z ^ n := by
  refine ⟨summable_norm_hypergeometric_linear_terms a hz, ?_⟩
  rw [hyperSquare_eq_chudnovsky_tsum hz, hyperSquare_euler_series hz]
  have hg := (summable_norm_chudnovskyHyperCoeff_mul_pow hz).of_norm
  have ha := hg.mul_left a
  have hw := (summable_norm_chudnovsky_weighted_terms hz).of_norm
  rw [← hg.tsum_mul_left a, ← ha.tsum_add hw]
  apply tsum_congr
  intro n
  ring

def chudnovskyFactorialRatio (n : ℕ) : ℂ :=
  (Nat.factorial (6 * n) : ℂ) /
    ((Nat.factorial (3 * n) : ℂ) * (Nat.factorial n : ℂ) ^ 3)

lemma chudnovsky_term_normalization (a J : ℂ) (hJ : J ≠ 0) (n : ℕ) :
    (a + n) * chudnovskyHyperCoeff n * J⁻¹ ^ n =
      (a + n) * chudnovskyFactorialRatio n / (1728 * J) ^ n := by
  have hn : (Nat.factorial n : ℂ) ≠ 0 := by
    exact_mod_cast n.factorial_ne_zero
  have h3n : (Nat.factorial (3 * n) : ℂ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero (3 * n)
  have h6n : (Nat.factorial (6 * n) : ℂ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero (6 * n)
  rw [chudnovskyHyperCoeff, chudnovskyFactorialRatio, inv_pow]
  field_simp [hJ, hn, h3n, h6n]
  ring

lemma chudnovsky_general_level_one_identity {z : ℍ} (hz : 5 / 4 < z.im) :
    E₄ z ≠ 0 ∧
      E₆ z ≠ 0 ∧
      E₄ z ^ 3 - E₆ z ^ 2 ≠ 0 ∧
      modularJ z ≠ 0 ∧
      modularJ z - 1 ≠ 0 ∧
      ((Real.pi * z.im : ℝ) : ℂ) ≠ 0 ∧
      (∀ n : ℕ, (1728 * modularJ z) ^ n ≠ 0) ∧
      Summable (fun n : ℕ ↦
        ‖((1 - s2 z) / 6 + n) * chudnovskyFactorialRatio n /
          (1728 * modularJ z) ^ n‖) ∧
      1 / (2 * ((Real.pi * z.im : ℝ) : ℂ)) *
          Complex.sqrt (modularJ z / (modularJ z - 1)) =
        ∑' n : ℕ,
          ((1 - s2 z) / 6 + n) * chudnovskyFactorialRatio n /
            (1728 * modularJ z) ^ n := by
  have h4 := E4_ne_zero_on_high_half_plane hz
  have h6 := E6_ne_zero_on_high_half_plane hz
  have hP := E4_cube_sub_E6_sq_ne_zero z
  have hJ := modularJ_ne_zero_on_high_half_plane hz
  have hJ1 := modularJ_sub_one_ne_zero_on_high_half_plane hz
  have hpireal : Real.pi * z.im ≠ 0 :=
    mul_ne_zero Real.pi_ne_zero z.im_pos.ne'
  have hpi : ((Real.pi * z.im : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast hpireal
  have hden : ∀ n : ℕ, (1728 * modularJ z) ^ n ≠ 0 := fun n ↦
    pow_ne_zero n (mul_ne_zero (by norm_num) hJ)
  have hH := specialized_hypergeometric_identity
    ((1 - s2 z) / 6) (norm_inv_modularJ_lt_one hz)
  have hnorm : Summable (fun n : ℕ ↦
      ‖((1 - s2 z) / 6 + n) * chudnovskyFactorialRatio n /
        (1728 * modularJ z) ^ n‖) := by
    refine hH.1.congr (fun n ↦ ?_)
    exact congrArg norm
      (chudnovsky_term_normalization ((1 - s2 z) / 6) (modularJ z) hJ n)
  have hid :
      1 / (2 * ((Real.pi * z.im : ℝ) : ℂ)) *
          Complex.sqrt (modularJ z / (modularJ z - 1)) =
        ∑' n : ℕ,
          ((1 - s2 z) / 6 + n) * chudnovskyFactorialRatio n /
            (1728 * modularJ z) ^ n := by
    calc
      _ = (1 - s2 z) / 6 * hyperSquare (modularJ z)⁻¹ +
          (modularJ z)⁻¹ * deriv hyperSquare (modularJ z)⁻¹ :=
        differentiated_modular_identity hz
      _ = ∑' n : ℕ,
          ((1 - s2 z) / 6 + n) * chudnovskyHyperCoeff n *
            (modularJ z)⁻¹ ^ n := hH.2
      _ = _ := tsum_congr
        (chudnovsky_term_normalization
          ((1 - s2 z) / 6) (modularJ z) hJ)
  exact ⟨h4, h6, hP, hJ, hJ1, hpi, hden, hnorm, hid⟩

end
