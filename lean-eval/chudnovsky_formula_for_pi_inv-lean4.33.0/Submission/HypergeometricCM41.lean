import Submission.MasserEvaluation41

namespace Submission.Helpers

open Complex Filter Function FormalMultilinearSeries UpperHalfPlane
open scoped ENNReal MatrixGroups NNReal Real Topology

noncomputable def chudnovskyCMQ : ℂ :=
  -(chudnovskyQRadius : ℂ)

lemma chudnovskyCMQ_eq_qParam :
    chudnovskyCMQ =
      Function.Periodic.qParam 1 (chudnovskyTau : ℂ) := by
  rw [qParam_chudnovskyTau]
  rfl

lemma chudnovskyCMQ_mem_continuationDisk :
    chudnovskyCMQ ∈ chudnovskyContinuationDisk := by
  rw [chudnovskyContinuationDisk, mem_ball_zero_iff]
  calc
    ‖chudnovskyCMQ‖ = chudnovskyQRadius := by
      simp [chudnovskyCMQ, abs_of_pos chudnovskyQRadius_pos]
    _ < (2 * 10 ^ 17 : ℝ)⁻¹ := chudnovskyQRadius_lt
    _ < chudnovskyContinuationRadius := by
      norm_num [chudnovskyContinuationRadius]

lemma chudnovskyE2Cusp_CMQ :
    chudnovskyE2Cusp chudnovskyCMQ =
      EisensteinSeries.E2 chudnovskyTau := by
  rw [chudnovskyCMQ_eq_qParam]
  exact UpperHalfPlane.eq_cuspFunction chudnovskyTau one_ne_zero
    E2_periodic_comp_ofComplex

lemma chudnovskyE4Cusp_CMQ :
    chudnovskyE4Cusp chudnovskyCMQ =
      ModularForm.E₄ chudnovskyTau := by
  rw [chudnovskyCMQ_eq_qParam]
  exact SlashInvariantFormClass.eq_cuspFunction ModularForm.E₄ chudnovskyTau
    one_mem_strictPeriods_SL one_ne_zero

lemma chudnovskyE6Cusp_CMQ :
    chudnovskyE6Cusp chudnovskyCMQ =
      ModularForm.E₆ chudnovskyTau := by
  rw [chudnovskyCMQ_eq_qParam]
  exact SlashInvariantFormClass.eq_cuspFunction ModularForm.E₆ chudnovskyTau
    one_mem_strictPeriods_SL one_ne_zero

lemma chudnovskyDeltaCusp_CMQ :
    chudnovskyDeltaCusp chudnovskyCMQ =
      ModularForm.discriminant chudnovskyTau := by
  rw [chudnovskyCMQ_eq_qParam]
  exact SlashInvariantFormClass.eq_cuspFunction
    (CuspForm.discriminant : ModularForm 𝒮ℒ 12) chudnovskyTau
    one_mem_strictPeriods_SL one_ne_zero

lemma chudnovskyJInvCusp_CMQ :
    chudnovskyJInvCusp chudnovskyCMQ = (z0 : ℂ) := by
  rw [chudnovskyJInvCusp, chudnovskyDeltaCusp_CMQ,
    chudnovskyE4Cusp_CMQ]
  have hJ := chudnovskyJLevelOne_tau
  rw [chudnovskyJLevelOne_apply] at hJ
  change ModularForm.E₄ chudnovskyTau ^ 3 /
      ModularForm.discriminant chudnovskyTau = -(640320 : ℂ) ^ 3 at hJ
  field_simp [ModularForm.discriminant_ne_zero chudnovskyTau] at hJ
  calc
    ModularForm.discriminant chudnovskyTau *
          (ModularForm.E₄ chudnovskyTau)⁻¹ ^ 3 =
        ModularForm.discriminant chudnovskyTau /
          ModularForm.E₄ chudnovskyTau ^ 3 := by
      field_simp [chudnovskyE4_ne_zero]
    _ = -((640320 : ℂ) ^ 3)⁻¹ := by
      field_simp [chudnovskyE4_ne_zero]
      linear_combination hJ
    _ = (z0 : ℂ) := by norm_num [z0]

lemma chudnovskyGaussComplex_ofReal (x : ℝ) :
    chudnovskyGaussComplex (x : ℂ) = (chudnovskyGaussF x : ℂ) := by
  rw [chudnovskyGaussComplex, chudnovskyGaussF]
  rw [show chudnovskyGaussFormalMultilinearSeries.sum (x : ℂ) =
      ∑' n : ℕ, (chudnovskyGaussCoeff n : ℂ) * (x : ℂ) ^ n by
    simpa [chudnovskyGaussFormalMultilinearSeries,
      FormalMultilinearSeries.ofScalarsSum, smul_eq_mul] using
      (FormalMultilinearSeries.ofScalars_sum_eq
        (E := ℂ) (c := fun n => (chudnovskyGaussCoeff n : ℂ)) (x : ℂ))]
  rw [Complex.ofReal_tsum]
  apply tsum_congr
  intro n
  norm_cast

lemma chudnovskyGaussAtJInv_CMQ :
    chudnovskyGaussAtJInv chudnovskyCMQ =
      (chudnovskyGaussF z0 : ℂ) := by
  rw [chudnovskyGaussAtJInv, Function.comp_apply,
    chudnovskyJInvCusp_CMQ, chudnovskyGaussComplex_ofReal]

lemma differentiableOn_chudnovskyE6Cusp_continuationDisk :
    DifferentiableOn ℂ chudnovskyE6Cusp chudnovskyContinuationDisk := by
  intro q hq
  have hqnorm : ‖q‖ < chudnovskyContinuationRadius :=
    mem_ball_zero_iff.mp hq
  have hq1 : ‖q‖ < 1 := hqnorm.trans chudnovskyContinuationRadius_lt_one
  exact (ModularFormClass.differentiableAt_cuspFunction ModularForm.E₆
    one_pos one_mem_strictPeriods_SL hq1).differentiableWithinAt

lemma analyticOnNhd_chudnovskyE6Cusp_continuationDisk :
    AnalyticOnNhd ℂ chudnovskyE6Cusp chudnovskyContinuationDisk :=
  differentiableOn_chudnovskyE6Cusp_continuationDisk.analyticOnNhd
    Metric.isOpen_ball

lemma analyticOnNhd_chudnovskyJInvDerivativeRatioCusp_continuationDisk :
    AnalyticOnNhd ℂ chudnovskyJInvDerivativeRatioCusp
      chudnovskyContinuationDisk := by
  intro q hq
  have hqnorm : ‖q‖ < chudnovskyContinuationRadius :=
    mem_ball_zero_iff.mp hq
  exact (analyticOnNhd_chudnovskyE6Cusp_continuationDisk q hq).mul
    ((analyticOnNhd_chudnovskyE4Cusp_continuationDisk q hq).inv
      (chudnovskyE4Cusp_ne_zero hqnorm.le))

lemma analyticOnNhd_chudnovskyJInvEuler_continuationDisk :
    AnalyticOnNhd ℂ (chudnovskyAnalyticEuler chudnovskyJInvCusp)
      chudnovskyContinuationDisk := by
  intro q hq
  exact analyticAt_id.mul
    (analyticOnNhd_chudnovskyJInvCusp_continuationDisk q hq).deriv

lemma analyticOnNhd_chudnovskyJInvEulerRight_continuationDisk :
    AnalyticOnNhd ℂ
      (fun q => chudnovskyJInvDerivativeRatioCusp q *
        chudnovskyJInvCusp q) chudnovskyContinuationDisk := by
  intro q hq
  exact
    (analyticOnNhd_chudnovskyJInvDerivativeRatioCusp_continuationDisk q hq).mul
      (analyticOnNhd_chudnovskyJInvCusp_continuationDisk q hq)

lemma chudnovskyJInvEuler_continuationDisk {q : ℂ}
    (hq : q ∈ chudnovskyContinuationDisk) :
    chudnovskyAnalyticEuler chudnovskyJInvCusp q =
      chudnovskyJInvDerivativeRatioCusp q * chudnovskyJInvCusp q := by
  have hzero : (0 : ℂ) ∈ chudnovskyContinuationDisk := by
    rw [chudnovskyContinuationDisk, mem_ball_zero_iff, norm_zero]
    exact chudnovskyContinuationRadius_pos
  exact AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
    analyticOnNhd_chudnovskyJInvEuler_continuationDisk
    analyticOnNhd_chudnovskyJInvEulerRight_continuationDisk
    Metric.isPreconnected_ball hzero chudnovskyJInvEuler_eventually hq

lemma z0_complex_enorm_lt_chudnovskyGauss_radius :
    ‖(z0 : ℂ)‖ₑ < chudnovskyGaussFormalMultilinearSeries.radius := by
  calc
    ‖(z0 : ℂ)‖ₑ = (‖z0‖₊ : ENNReal) := by
      rw [enorm_eq_nnnorm, Complex.nnnorm_real]
    _ < ((1 / 4096 : ℝ≥0) : ENNReal) := z0_nnnorm_lt_radiusLower
    _ < ((1 / 3456 : ℝ≥0) : ENNReal) := by norm_num
    _ ≤ chudnovskyGaussFormalMultilinearSeries.radius :=
      chudnovskyGaussFormal_radius_lower

lemma hasSum_chudnovskyGaussCoeff_weighted_z0_complex :
    HasSum
      (fun n : ℕ =>
        (n : ℂ) * (chudnovskyGaussCoeff n : ℂ) * (z0 : ℂ) ^ n)
      ((z0 : ℂ) * deriv chudnovskyGaussComplex (z0 : ℂ)) := by
  have hderiv := chudnovskyGaussComplex_hasFPowerSeriesOnBall.fderiv.hasSum
    (mem_eball_zero_iff.2 z0_complex_enorm_lt_chudnovskyGauss_radius)
  have heval := hderiv.mapL (ContinuousLinearMap.apply ℂ ℂ (z0 : ℂ))
  have heval' :
      HasSum
        (fun n : ℕ =>
          chudnovskyGaussFormalMultilinearSeries.derivSeries n
            (fun _ => (z0 : ℂ)) (z0 : ℂ))
        ((fderiv ℂ chudnovskyGaussComplex (z0 : ℂ)) (z0 : ℂ)) := by
    simpa only [zero_add, ContinuousLinearMap.apply_apply] using heval
  have hterm (n : ℕ) :
      chudnovskyGaussFormalMultilinearSeries.derivSeries n
          (fun _ => (z0 : ℂ)) (z0 : ℂ) =
        ((n + 1 : ℕ) : ℂ) * (chudnovskyGaussCoeff (n + 1) : ℂ) *
          (z0 : ℂ) ^ (n + 1) := by
    rw [FormalMultilinearSeries.derivSeries_apply_diag]
    simp only [chudnovskyGaussFormalMultilinearSeries,
      FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul,
      Nat.cast_add, Nat.cast_one]
    ring
  have hshift :
      HasSum
        (fun n : ℕ =>
          ((n + 1 : ℕ) : ℂ) * (chudnovskyGaussCoeff (n + 1) : ℂ) *
            (z0 : ℂ) ^ (n + 1))
        ((z0 : ℂ) * deriv chudnovskyGaussComplex (z0 : ℂ)) := by
    have hshift' :
        HasSum
          (fun n : ℕ =>
            ((n + 1 : ℕ) : ℂ) * (chudnovskyGaussCoeff (n + 1) : ℂ) *
              (z0 : ℂ) ^ (n + 1))
          ((fderiv ℂ chudnovskyGaussComplex (z0 : ℂ)) (z0 : ℂ)) :=
      HasSum.congr_fun heval' fun n => (hterm n).symm
    convert hshift' using 1
    rw [fderiv_eq_deriv_mul]
    ring
  rw [← hasSum_nat_add_iff' 1]
  simpa using hshift

lemma chudnovskyGaussEuler_z0 :
    chudnovskyGaussEuler (z0 : ℂ) = (chudnovskyGaussMoment : ℂ) := by
  have hreal :
      HasSum
        (fun n : ℕ =>
          (n : ℝ) * chudnovskyGaussCoeff n * z0 ^ n)
        chudnovskyGaussMoment := by
    simpa [chudnovskyGaussMoment] using
      summable_chudnovskyGaussMomentTerm.hasSum
  have hrealComplex :
      HasSum
        (fun n : ℕ =>
          (n : ℂ) * (chudnovskyGaussCoeff n : ℂ) * (z0 : ℂ) ^ n)
        (chudnovskyGaussMoment : ℂ) := by
    exact_mod_cast hreal
  rw [chudnovskyGaussEuler, chudnovskyAnalyticEuler]
  exact HasSum.unique hasSum_chudnovskyGaussCoeff_weighted_z0_complex hrealComplex

lemma analyticAt_chudnovskyGaussComplex_z0 :
    AnalyticAt ℂ chudnovskyGaussComplex (z0 : ℂ) :=
  chudnovskyGaussComplex_hasFPowerSeriesOnBall.analyticAt_of_mem
    (mem_eball_zero_iff.2 z0_complex_enorm_lt_chudnovskyGauss_radius)

lemma chudnovskyCMQ_mul_deriv_JInvCusp :
    chudnovskyCMQ * deriv chudnovskyJInvCusp chudnovskyCMQ =
      chudnovskyA * (z0 : ℂ) := by
  have h := chudnovskyJInvEuler_continuationDisk
    chudnovskyCMQ_mem_continuationDisk
  rw [chudnovskyAnalyticEuler, chudnovskyJInvDerivativeRatioCusp,
    chudnovskyE6Cusp_CMQ, chudnovskyE4Cusp_CMQ,
    chudnovskyJInvCusp_CMQ] at h
  simpa [chudnovskyA, div_eq_mul_inv] using h

lemma chudnovskyCMQ_mul_deriv_GaussAtJInv :
    chudnovskyCMQ * deriv chudnovskyGaussAtJInv chudnovskyCMQ =
      chudnovskyA * (chudnovskyGaussMoment : ℂ) := by
  have hinner :=
    analyticOnNhd_chudnovskyJInvCusp_continuationDisk chudnovskyCMQ
      chudnovskyCMQ_mem_continuationDisk
  have houter :
      DifferentiableAt ℂ chudnovskyGaussComplex
        (chudnovskyJInvCusp chudnovskyCMQ) := by
    rw [chudnovskyJInvCusp_CMQ]
    exact analyticAt_chudnovskyGaussComplex_z0.differentiableAt
  change chudnovskyCMQ *
      deriv (chudnovskyGaussComplex ∘ chudnovskyJInvCusp) chudnovskyCMQ = _
  rw [deriv_comp chudnovskyCMQ houter hinner.differentiableAt,
    chudnovskyJInvCusp_CMQ]
  calc
    chudnovskyCMQ *
          (deriv chudnovskyGaussComplex (z0 : ℂ) *
            deriv chudnovskyJInvCusp chudnovskyCMQ) =
        (chudnovskyCMQ * deriv chudnovskyJInvCusp chudnovskyCMQ) *
          deriv chudnovskyGaussComplex (z0 : ℂ) := by ring
    _ = (chudnovskyA * (z0 : ℂ)) *
          deriv chudnovskyGaussComplex (z0 : ℂ) := by
      rw [chudnovskyCMQ_mul_deriv_JInvCusp]
    _ = chudnovskyA * chudnovskyGaussEuler (z0 : ℂ) := by
      rw [chudnovskyGaussEuler, chudnovskyAnalyticEuler]
      ring
    _ = chudnovskyA * (chudnovskyGaussMoment : ℂ) := by
      rw [chudnovskyGaussEuler_z0]

lemma chudnovskyGaussF_pow_four_complex :
    (chudnovskyGaussF z0 : ℂ) ^ 4 =
      ModularForm.E₄ chudnovskyTau := by
  have h := chudnovskyGaussAtJInv_pow_four_continuationDisk
    chudnovskyCMQ_mem_continuationDisk
  rw [chudnovskyGaussAtJInv_CMQ, chudnovskyE4Cusp_CMQ] at h
  exact h

lemma chudnovskyGaussAtJInv_pow_four_eventually_CMQ :
    (fun q => chudnovskyGaussAtJInv q ^ 4) =ᶠ[𝓝 chudnovskyCMQ]
      chudnovskyE4Cusp := by
  have hdisk : chudnovskyContinuationDisk ∈ 𝓝 chudnovskyCMQ :=
    Metric.isOpen_ball.mem_nhds chudnovskyCMQ_mem_continuationDisk
  filter_upwards [hdisk] with q hq
  exact chudnovskyGaussAtJInv_pow_four_continuationDisk hq

lemma chudnovskyGauss_pow_derivative_CM :
    4 * (chudnovskyGaussF z0 : ℂ) ^ 3 *
        (chudnovskyA * (chudnovskyGaussMoment : ℂ)) =
      (EisensteinSeries.E2 chudnovskyTau *
          ModularForm.E₄ chudnovskyTau -
        ModularForm.E₆ chudnovskyTau) / 3 := by
  have hKdiff :=
    (analyticOnNhd_chudnovskyGaussAtJInv_continuationDisk chudnovskyCMQ
      chudnovskyCMQ_mem_continuationDisk).differentiableAt
  have hderiv := chudnovskyGaussAtJInv_pow_four_eventually_CMQ.deriv_eq
  have hpowderiv :
      deriv (fun q => chudnovskyGaussAtJInv q ^ 4) chudnovskyCMQ =
        4 * chudnovskyGaussAtJInv chudnovskyCMQ ^ 3 *
          deriv chudnovskyGaussAtJInv chudnovskyCMQ := by
    have h := deriv_pow hKdiff 4
    rw [show chudnovskyGaussAtJInv ^ 4 =
      (fun q => chudnovskyGaussAtJInv q ^ 4) by rfl] at h
    exact h
  have hE4 := normalizedDeriv_eq_q_mul_deriv_cuspFunction
    (SlashInvariantFormClass.periodic_comp_ofComplex ModularForm.E₄
      one_mem_strictPeriods_SL) ModularForm.E₄.holo' chudnovskyTau
  change Derivative.normalizedDerivOfComplex ModularForm.E₄ chudnovskyTau =
      Function.Periodic.qParam 1 (chudnovskyTau : ℂ) *
        deriv chudnovskyE4Cusp
          (Function.Periodic.qParam 1 (chudnovskyTau : ℂ)) at hE4
  rw [← chudnovskyCMQ_eq_qParam] at hE4
  have hqderiv :
      chudnovskyCMQ *
          (4 * chudnovskyGaussAtJInv chudnovskyCMQ ^ 3 *
            deriv chudnovskyGaussAtJInv chudnovskyCMQ) =
        (EisensteinSeries.E2 chudnovskyTau *
            ModularForm.E₄ chudnovskyTau -
          ModularForm.E₆ chudnovskyTau) / 3 := by
    calc
      _ = chudnovskyCMQ *
          deriv (fun q => chudnovskyGaussAtJInv q ^ 4) chudnovskyCMQ := by
            rw [hpowderiv]
      _ = chudnovskyCMQ * deriv chudnovskyE4Cusp chudnovskyCMQ := by
        rw [hderiv]
      _ = Derivative.normalizedDerivOfComplex ModularForm.E₄ chudnovskyTau :=
        hE4.symm
      _ = _ := ramanujan_E4 chudnovskyTau
  rw [chudnovskyGaussAtJInv_CMQ] at hqderiv
  calc
    4 * (chudnovskyGaussF z0 : ℂ) ^ 3 *
          (chudnovskyA * (chudnovskyGaussMoment : ℂ)) =
        chudnovskyCMQ *
          (4 * (chudnovskyGaussF z0 : ℂ) ^ 3 *
            deriv chudnovskyGaussAtJInv chudnovskyCMQ) := by
      rw [← chudnovskyCMQ_mul_deriv_GaussAtJInv]
      ring
    _ = _ := hqderiv

lemma chudnovskyGauss_derivative_relation_complex :
    12 * (chudnovskyGaussF z0 : ℂ) * (chudnovskyGaussMoment : ℂ) +
        (chudnovskyGaussF z0 : ℂ) ^ 2 =
      EisensteinSeries.E2 chudnovskyTau *
          ModularForm.E₄ chudnovskyTau /
          ModularForm.E₆ chudnovskyTau *
        (chudnovskyGaussF z0 : ℂ) ^ 2 := by
  let K : ℂ := chudnovskyGaussF z0
  let L : ℂ := chudnovskyGaussMoment
  let e2 : ℂ := EisensteinSeries.E2 chudnovskyTau
  let e4 : ℂ := ModularForm.E₄ chudnovskyTau
  let e6 : ℂ := ModularForm.E₆ chudnovskyTau
  have hpow : 4 * K ^ 3 * (chudnovskyA * L) = (e2 * e4 - e6) / 3 := by
    simpa [K, L, e2, e4, e6] using chudnovskyGauss_pow_derivative_CM
  have hK4 : K ^ 4 = e4 := by
    simpa [K, e4] using chudnovskyGaussF_pow_four_complex
  have he4 : e4 ≠ 0 := by simpa [e4] using chudnovskyE4_ne_zero
  have he6 : e6 ≠ 0 := by simpa [e6] using chudnovskyE6_ne_zero
  have hK : K ≠ 0 := by
    intro hzero
    apply he4
    rw [← hK4, hzero]
    norm_num
  rw [chudnovskyA] at hpow
  change 4 * K ^ 3 * (e6 / e4 * L) = (e2 * e4 - e6) / 3 at hpow
  have hpoly :
      12 * K ^ 3 * e6 * L - e4 * (e2 * e4 - e6) = 0 := by
    field_simp [he4] at hpow
    linear_combination hpow
  have hscaled :
      K ^ 2 *
          (12 * K * L * e6 + K ^ 2 * e6 - e2 * e4 * K ^ 2) = 0 := by
    linear_combination hpoly + (e6 - e2 * e4) * hK4
  have hrelation :
      12 * K * L * e6 + K ^ 2 * e6 - e2 * e4 * K ^ 2 = 0 :=
    (mul_eq_zero.mp hscaled).resolve_left (pow_ne_zero 2 hK)
  have hcleared :
      12 * K * L * e6 + K ^ 2 * e6 = e2 * e4 * K ^ 2 := by
    exact sub_eq_zero.mp hrelation
  change 12 * K * L + K ^ 2 = e2 * e4 / e6 * K ^ 2
  calc
    12 * K * L + K ^ 2 =
        (12 * K * L * e6 + K ^ 2 * e6) / e6 := by
      field_simp [he6]
    _ = (e2 * e4 * K ^ 2) / e6 := by rw [hcleared]
    _ = e2 * e4 / e6 * K ^ 2 := by ring

lemma chudnovskyGaussF_pow_four_real :
    chudnovskyGaussF z0 ^ 4 =
      (ModularForm.E₄ chudnovskyTau).re := by
  have h := chudnovskyGaussF_pow_four_complex
  rw [chudnovskyE4_eq_real] at h
  exact_mod_cast h

lemma chudnovskyF_sq_eq_E4_re :
    chudnovskyF z0 ^ 2 = (ModularForm.E₄ chudnovskyTau).re := by
  rw [chudnovskyF_z0_eq_gaussF_sq]
  calc
    (chudnovskyGaussF z0 ^ 2) ^ 2 = chudnovskyGaussF z0 ^ 4 := by ring
    _ = (ModularForm.E₄ chudnovskyTau).re :=
      chudnovskyGaussF_pow_four_real

lemma chudnovskyGauss_derivative_relation_real :
    12 * chudnovskyGaussF z0 * chudnovskyGaussMoment +
        chudnovskyGaussF z0 ^ 2 =
      (EisensteinSeries.E2 chudnovskyTau).re *
          (ModularForm.E₄ chudnovskyTau).re /
          (ModularForm.E₆ chudnovskyTau).re *
        chudnovskyGaussF z0 ^ 2 := by
  have h := congrArg Complex.re chudnovskyGauss_derivative_relation_complex
  rw [chudnovskyE4_eq_real, chudnovskyE6_eq_real] at h
  generalize hK : chudnovskyGaussF z0 = K at h
  norm_num at h ⊢
  have hpow : (K : ℂ) ^ 2 = (K ^ 2 : ℝ) :=
    (Complex.ofReal_pow K 2).symm
  rw [hpow, Complex.ofReal_re, Complex.ofReal_im] at h
  simpa only [Complex.re_mul_ofReal, Complex.div_ofReal_re, mul_zero, sub_zero] using h

lemma chudnovskyF_derivative_relation_real :
    6 * (z0 * deriv chudnovskyF z0) + chudnovskyF z0 =
      (EisensteinSeries.E2 chudnovskyTau).re *
          (ModularForm.E₄ chudnovskyTau).re /
          (ModularForm.E₆ chudnovskyTau).re *
        chudnovskyF z0 := by
  rw [← chudnovskyMoment_one, chudnovskyMoment_one_eq_gauss,
    chudnovskyF_z0_eq_gaussF_sq]
  convert chudnovskyGauss_derivative_relation_real using 1
  ring

lemma chudnovskyE6_E4_ratio_real :
    (ModularForm.E₆ chudnovskyTau).re ^ 2 /
          (ModularForm.E₄ chudnovskyTau).re ^ 3 =
      ((640320 : ℝ) ^ 3 + 1728) / 640320 ^ 3 := by
  have hcomplex := chudnovskyJ_discriminant_relation
  rw [chudnovskyE4_eq_real, chudnovskyE6_eq_real] at hcomplex
  have hreal :
      (phi41J0 : ℝ) *
          ((ModularForm.E₄ chudnovskyTau).re ^ 3 -
            (ModularForm.E₆ chudnovskyTau).re ^ 2) =
        1728 * (ModularForm.E₄ chudnovskyTau).re ^ 3 := by
    exact_mod_cast hcomplex
  norm_num [phi41J0] at hreal
  have hcross :
      (640320 : ℝ) ^ 3 * (ModularForm.E₆ chudnovskyTau).re ^ 2 =
        ((640320 : ℝ) ^ 3 + 1728) *
          (ModularForm.E₄ chudnovskyTau).re ^ 3 := by
    linear_combination hreal
  have he4 : (ModularForm.E₄ chudnovskyTau).re ≠ 0 :=
    ne_of_gt chudnovskyE4_re_pos
  field_simp [he4]
  simpa only [mul_comm] using hcross

lemma chudnovskyF_pos : 0 < chudnovskyF z0 := by
  rw [chudnovskyF_z0_eq_gaussF_sq]
  have hK : chudnovskyGaussF z0 ≠ 0 := by
    intro hzero
    have hfour := chudnovskyGaussF_pow_four_real
    rw [hzero] at hfour
    norm_num at hfour
    linarith [chudnovskyE4_re_pos]
  exact sq_pos_of_ne_zero hK

theorem chudnovsky_formula_for_pi_inv_via_CM :
    chudnovskySum = π⁻¹ := by
  exact chudnovskySum_eq_pi_inv_of_modular_values
    (chudnovskyF z0) (z0 * deriv chudnovskyF z0)
    (EisensteinSeries.E2 chudnovskyTau).re
    (ModularForm.E₄ chudnovskyTau).re
    (ModularForm.E₆ chudnovskyTau).re
    rfl rfl chudnovskyF_sq_eq_E4_re
    chudnovskyF_derivative_relation_real
    chudnovskyE2Star_real_identity
    chudnovskyE6_E4_ratio_real
    chudnovskyF_pos chudnovskyE4_re_pos chudnovskyE6_re_pos

end Submission.Helpers
