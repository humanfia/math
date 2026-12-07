import Submission.TaylorModular
import Mathlib

namespace Submission.Helpers

open Complex Filter Function PowerSeries UpperHalfPlane
open scoped ENNReal MatrixGroups NNReal Real Topology

noncomputable def chudnovskyE2Cusp : ℂ → ℂ :=
  cuspFunction 1 EisensteinSeries.E2

noncomputable def chudnovskyE4Cusp : ℂ → ℂ :=
  cuspFunction 1 ModularForm.E₄

noncomputable def chudnovskyE6Cusp : ℂ → ℂ :=
  cuspFunction 1 ModularForm.E₆

noncomputable def chudnovskyDeltaCusp : ℂ → ℂ :=
  cuspFunction 1 (CuspForm.discriminant : ModularForm 𝒮ℒ 12)

noncomputable def chudnovskyJInvCusp : ℂ → ℂ := fun q =>
  chudnovskyDeltaCusp q * (chudnovskyE4Cusp q)⁻¹ ^ 3

lemma analyticAt_chudnovskyE2Cusp :
    AnalyticAt ℂ chudnovskyE2Cusp 0 := by
  exact analyticAt_cuspFunction_E2

lemma analyticAt_chudnovskyE4Cusp :
    AnalyticAt ℂ chudnovskyE4Cusp 0 := by
  exact ModularFormClass.analyticAt_cuspFunction_zero ModularForm.E₄
    one_pos one_mem_strictPeriods_SL

lemma analyticAt_chudnovskyE6Cusp :
    AnalyticAt ℂ chudnovskyE6Cusp 0 := by
  exact ModularFormClass.analyticAt_cuspFunction_zero ModularForm.E₆
    one_pos one_mem_strictPeriods_SL

lemma analyticAt_chudnovskyDeltaCusp :
    AnalyticAt ℂ chudnovskyDeltaCusp 0 := by
  exact ModularFormClass.analyticAt_cuspFunction_zero
    (CuspForm.discriminant : ModularForm 𝒮ℒ 12)
    one_pos one_mem_strictPeriods_SL

lemma complexTaylorSeries_chudnovskyE2Cusp :
    complexTaylorSeries chudnovskyE2Cusp = e2Formal := by
  exact complexTaylorSeries_cuspFunction EisensteinSeries.E2

lemma complexTaylorSeries_chudnovskyE4Cusp :
    complexTaylorSeries chudnovskyE4Cusp = e4Formal := by
  change complexTaylorSeries (cuspFunction 1 ModularForm.E₄) = _
  rw [complexTaylorSeries_cuspFunction, qExpansion_E4_eq_e4Formal]

lemma complexTaylorSeries_chudnovskyE6Cusp :
    complexTaylorSeries chudnovskyE6Cusp = e6Formal := by
  change complexTaylorSeries (cuspFunction 1 ModularForm.E₆) = _
  rw [complexTaylorSeries_cuspFunction, qExpansion_E6_eq_e6Formal]

lemma complexTaylorSeries_chudnovskyDeltaCusp :
    complexTaylorSeries chudnovskyDeltaCusp = deltaFormal := by
  change complexTaylorSeries
    (cuspFunction 1 (CuspForm.discriminant : ModularForm 𝒮ℒ 12)) = _
  rw [complexTaylorSeries_cuspFunction,
    qExpansion_discriminant_eq_deltaFormal]
  rfl

@[simp] lemma chudnovskyE2Cusp_zero : chudnovskyE2Cusp 0 = 1 := by
  change cuspFunction 1 EisensteinSeries.E2 0 = 1
  rw [UpperHalfPlane.cuspFunction_apply_zero one_pos
    analyticAt_cuspFunction_E2 E2_periodic_comp_ofComplex]
  exact tendsto_E2_atImInfty.limUnder_eq

@[simp] lemma chudnovskyE4Cusp_zero : chudnovskyE4Cusp 0 = 1 := by
  have h := congrArg (coeff 0) complexTaylorSeries_chudnovskyE4Cusp
  simpa using h

@[simp] lemma chudnovskyE6Cusp_zero : chudnovskyE6Cusp 0 = 1 := by
  have h := congrArg (coeff 0) complexTaylorSeries_chudnovskyE6Cusp
  simpa using h

@[simp] lemma chudnovskyDeltaCusp_zero : chudnovskyDeltaCusp 0 = 0 := by
  have h := congrArg (coeff 0) complexTaylorSeries_chudnovskyDeltaCusp
  simpa using h

lemma analyticAt_chudnovskyJInvCusp :
    AnalyticAt ℂ chudnovskyJInvCusp 0 := by
  exact analyticAt_chudnovskyDeltaCusp.mul
    ((analyticAt_chudnovskyE4Cusp.inv (by simp)).pow 3)

@[simp] lemma chudnovskyJInvCusp_zero : chudnovskyJInvCusp 0 = 0 := by
  simp [chudnovskyJInvCusp]

lemma complexTaylorSeries_chudnovskyJInvCusp :
    complexTaylorSeries chudnovskyJInvCusp = oneOverJFormal := by
  have hmul := complexTaylorSeries_mul analyticAt_chudnovskyDeltaCusp
    ((analyticAt_chudnovskyE4Cusp.inv (by simp)).pow 3)
  have hpow := complexTaylorSeries_pow
    (analyticAt_chudnovskyE4Cusp.inv (by simp)) 3
  have hpow' : complexTaylorSeries ((chudnovskyE4Cusp⁻¹) ^ 3) =
      complexTaylorSeries chudnovskyE4Cusp⁻¹ ^ 3 := by
    rw [show (chudnovskyE4Cusp⁻¹) ^ 3 =
      (fun z => chudnovskyE4Cusp⁻¹ z ^ 3) by rfl]
    exact hpow
  have hinv := complexTaylorSeries_inv analyticAt_chudnovskyE4Cusp (by simp)
  change complexTaylorSeries (fun q =>
    chudnovskyDeltaCusp q * (chudnovskyE4Cusp q)⁻¹ ^ 3) = _
  calc
    _ = complexTaylorSeries chudnovskyDeltaCusp *
        complexTaylorSeries ((chudnovskyE4Cusp⁻¹) ^ 3) := by
      simpa only [Pi.inv_apply, Pi.pow_apply] using hmul
    _ = complexTaylorSeries chudnovskyDeltaCusp *
        complexTaylorSeries chudnovskyE4Cusp⁻¹ ^ 3 := by rw [hpow']
    _ = deltaFormal * e4Formal⁻¹ ^ 3 := by
      rw [hinv, complexTaylorSeries_chudnovskyDeltaCusp,
        complexTaylorSeries_chudnovskyE4Cusp]
    _ = oneOverJFormal := rfl

noncomputable abbrev chudnovskyGaussFormalMultilinearSeries :
    FormalMultilinearSeries ℂ ℂ ℂ :=
  FormalMultilinearSeries.ofScalars ℂ fun n =>
    (chudnovskyGaussCoeff n : ℂ)

lemma summable_chudnovskyGaussFormal_norm :
    Summable fun n : ℕ =>
      ‖chudnovskyGaussFormalMultilinearSeries n‖ *
        ((1 / 3456 : ℝ≥0) : ℝ) ^ n := by
  refine Summable.of_nonneg_of_le
    (f := fun n : ℕ => ((1 : ℝ) / 2) ^ n)
    (g := fun n : ℕ =>
      ‖chudnovskyGaussFormalMultilinearSeries n‖ *
        ((1 / 3456 : ℝ≥0) : ℝ) ^ n)
    (fun n => by positivity) ?_ ?_
  · intro n
    rw [FormalMultilinearSeries.ofScalars_norm]
    rw [Complex.norm_real,
      Real.norm_of_nonneg (chudnovskyGaussCoeff_nonneg n)]
    calc
      chudnovskyGaussCoeff n * ((1 / 3456 : ℝ≥0) : ℝ) ^ n ≤
          (1728 : ℝ) ^ n * ((1 / 3456 : ℝ≥0) : ℝ) ^ n := by
        gcongr
        exact chudnovskyGaussCoeff_le_pow n
      _ = ((1 : ℝ) / 2) ^ n := by
        rw [← mul_pow]
        norm_num
  · exact summable_geometric_of_lt_one (by norm_num : 0 ≤ (1 : ℝ) / 2)
      (by norm_num : (1 : ℝ) / 2 < 1)

lemma chudnovskyGaussFormal_radius_lower :
    ((1 / 3456 : ℝ≥0) : ENNReal) ≤
      chudnovskyGaussFormalMultilinearSeries.radius := by
  exact FormalMultilinearSeries.le_radius_of_summable_norm
    (r := (1 / 3456 : ℝ≥0)) chudnovskyGaussFormalMultilinearSeries
    summable_chudnovskyGaussFormal_norm

lemma chudnovskyGaussFormal_radius_pos :
    0 < chudnovskyGaussFormalMultilinearSeries.radius := by
  exact lt_of_lt_of_le
    (by norm_num : (0 : ENNReal) < ((1 / 3456 : ℝ≥0) : ENNReal))
    chudnovskyGaussFormal_radius_lower

noncomputable def chudnovskyGaussComplex : ℂ → ℂ :=
  chudnovskyGaussFormalMultilinearSeries.sum

lemma chudnovskyGaussComplex_hasFPowerSeriesOnBall :
    HasFPowerSeriesOnBall chudnovskyGaussComplex
      chudnovskyGaussFormalMultilinearSeries 0
      chudnovskyGaussFormalMultilinearSeries.radius := by
  simpa [chudnovskyGaussComplex] using
    FormalMultilinearSeries.hasFPowerSeriesOnBall
      chudnovskyGaussFormalMultilinearSeries
      chudnovskyGaussFormal_radius_pos

lemma analyticAt_chudnovskyGaussComplex :
    AnalyticAt ℂ chudnovskyGaussComplex 0 :=
  chudnovskyGaussComplex_hasFPowerSeriesOnBall.analyticAt

lemma complexTaylorSeries_chudnovskyGaussComplex :
    complexTaylorSeries chudnovskyGaussComplex =
      chudnovskyGaussSeriesComplex := by
  rw [complexTaylorSeries_eq_of_hasFPowerSeriesAt
    chudnovskyGaussComplex_hasFPowerSeriesOnBall.hasFPowerSeriesAt]
  ext n
  simp [chudnovskyGaussSeriesComplex, chudnovskyGaussSeries]

@[simp] lemma chudnovskyGaussComplex_zero : chudnovskyGaussComplex 0 = 1 := by
  have h := congrArg (coeff 0) complexTaylorSeries_chudnovskyGaussComplex
  simpa [chudnovskyGaussSeriesComplex, chudnovskyGaussSeries,
    chudnovskyGaussCoeff, ascPochhammer_zero] using h

noncomputable def chudnovskyAnalyticEuler (f : ℂ → ℂ) : ℂ → ℂ := fun z =>
  z * deriv f z

lemma analyticAt_chudnovskyAnalyticEuler {f : ℂ → ℂ}
    (hf : AnalyticAt ℂ f 0) :
    AnalyticAt ℂ (chudnovskyAnalyticEuler f) 0 := by
  exact analyticAt_id.mul hf.deriv

lemma complexTaylorSeries_chudnovskyAnalyticEuler {f : ℂ → ℂ}
    (hf : AnalyticAt ℂ f 0) :
    complexTaylorSeries (chudnovskyAnalyticEuler f) =
      qEulerDeriv (complexTaylorSeries f) := by
  exact complexTaylorSeries_eulerDeriv hf

noncomputable def chudnovskyGaussEuler : ℂ → ℂ :=
  chudnovskyAnalyticEuler chudnovskyGaussComplex

noncomputable def chudnovskyGaussEulerTwo : ℂ → ℂ :=
  chudnovskyAnalyticEuler chudnovskyGaussEuler

lemma analyticAt_chudnovskyGaussEuler :
    AnalyticAt ℂ chudnovskyGaussEuler 0 :=
  analyticAt_chudnovskyAnalyticEuler analyticAt_chudnovskyGaussComplex

lemma analyticAt_chudnovskyGaussEulerTwo :
    AnalyticAt ℂ chudnovskyGaussEulerTwo 0 :=
  analyticAt_chudnovskyAnalyticEuler analyticAt_chudnovskyGaussEuler

lemma complexTaylorSeries_chudnovskyGaussEuler :
    complexTaylorSeries chudnovskyGaussEuler =
      qEulerDeriv chudnovskyGaussSeriesComplex := by
  rw [chudnovskyGaussEuler,
    complexTaylorSeries_chudnovskyAnalyticEuler
      analyticAt_chudnovskyGaussComplex,
    complexTaylorSeries_chudnovskyGaussComplex]

lemma complexTaylorSeries_chudnovskyGaussEulerTwo :
    complexTaylorSeries chudnovskyGaussEulerTwo =
      qEulerDeriv (qEulerDeriv chudnovskyGaussSeriesComplex) := by
  rw [chudnovskyGaussEulerTwo,
    complexTaylorSeries_chudnovskyAnalyticEuler
      analyticAt_chudnovskyGaussEuler,
    complexTaylorSeries_chudnovskyGaussEuler]

noncomputable def chudnovskyGaussODEError : ℂ → ℂ := fun w =>
  chudnovskyGaussEulerTwo w -
    w * (1728 * chudnovskyGaussEulerTwo w +
      864 * chudnovskyGaussEuler w +
      60 * chudnovskyGaussComplex w)

lemma analyticAt_chudnovskyGaussODEError :
    AnalyticAt ℂ chudnovskyGaussODEError 0 := by
  apply analyticAt_chudnovskyGaussEulerTwo.sub
  apply analyticAt_id.mul
  exact ((analyticAt_const.mul analyticAt_chudnovskyGaussEulerTwo).add
    (analyticAt_const.mul analyticAt_chudnovskyGaussEuler)).add
    (analyticAt_const.mul analyticAt_chudnovskyGaussComplex)

lemma complexTaylorSeries_chudnovskyGaussODEError :
    complexTaylorSeries chudnovskyGaussODEError = 0 := by
  let U := chudnovskyGaussEuler
  let V := chudnovskyGaussEulerTwo
  let G := chudnovskyGaussComplex
  let A : ℂ → ℂ := fun w => 1728 * V w
  let B : ℂ → ℂ := fun w => 864 * U w
  let Cc : ℂ → ℂ := fun w => 60 * G w
  let R : ℂ → ℂ := fun w => A w + B w + Cc w
  let P : ℂ → ℂ := fun w => w * R w
  have hU : AnalyticAt ℂ U 0 := analyticAt_chudnovskyGaussEuler
  have hV : AnalyticAt ℂ V 0 := analyticAt_chudnovskyGaussEulerTwo
  have hG : AnalyticAt ℂ G 0 := analyticAt_chudnovskyGaussComplex
  have hA : AnalyticAt ℂ A 0 := analyticAt_const.mul hV
  have hB : AnalyticAt ℂ B 0 := analyticAt_const.mul hU
  have hCc : AnalyticAt ℂ Cc 0 := analyticAt_const.mul hG
  have hR : AnalyticAt ℂ R 0 := (hA.add hB).add hCc
  have hP : AnalyticAt ℂ P 0 := analyticAt_id.mul hR
  have hAseries : complexTaylorSeries A = C 1728 * complexTaylorSeries V := by
    exact complexTaylorSeries_const_mul hV 1728
  have hBseries : complexTaylorSeries B = C 864 * complexTaylorSeries U := by
    exact complexTaylorSeries_const_mul hU 864
  have hCcseries : complexTaylorSeries Cc = C 60 * complexTaylorSeries G := by
    exact complexTaylorSeries_const_mul hG 60
  have hABseries : complexTaylorSeries (A + B) =
      complexTaylorSeries A + complexTaylorSeries B := by
    rw [show A + B = (fun z => A z + B z) by rfl]
    exact complexTaylorSeries_add hA hB
  have hRseries : complexTaylorSeries R =
      C 1728 * complexTaylorSeries V +
        C 864 * complexTaylorSeries U + C 60 * complexTaylorSeries G := by
    change complexTaylorSeries ((A + B) + Cc) = _
    calc
      _ = complexTaylorSeries (A + B) + complexTaylorSeries Cc := by
        rw [show (A + B) + Cc =
          (fun z => (A + B) z + Cc z) by rfl]
        exact complexTaylorSeries_add (hA.add hB) hCc
      _ = _ := by rw [hABseries, hAseries, hBseries, hCcseries]
  have hPseries : complexTaylorSeries P = X *
      (C 1728 * complexTaylorSeries V +
        C 864 * complexTaylorSeries U + C 60 * complexTaylorSeries G) := by
    change complexTaylorSeries ((fun w : ℂ => w) * R) = _
    calc
      _ = complexTaylorSeries (fun w : ℂ => w) * complexTaylorSeries R := by
        rw [show (fun w : ℂ => w) * R =
          (fun z => z * R z) by rfl]
        exact complexTaylorSeries_mul analyticAt_id hR
      _ = _ := by rw [complexTaylorSeries_id, hRseries]
  change complexTaylorSeries (fun w => V w - P w) = 0
  rw [complexTaylorSeries_sub hV hP, hPseries,
    complexTaylorSeries_chudnovskyGaussEulerTwo,
    complexTaylorSeries_chudnovskyGaussEuler,
    complexTaylorSeries_chudnovskyGaussComplex]
  exact sub_eq_zero.mpr chudnovskyGaussSeriesComplex_ode

lemma chudnovskyGaussODE_eventually :
    ∀ᶠ w in 𝓝 0,
      chudnovskyGaussEulerTwo w =
        w * (1728 * chudnovskyGaussEulerTwo w +
          864 * chudnovskyGaussEuler w +
          60 * chudnovskyGaussComplex w) := by
  have h := complexTaylorSeries_eventuallyEq
    analyticAt_chudnovskyGaussODEError analyticAt_const
    (complexTaylorSeries_chudnovskyGaussODEError.trans
      complexTaylorSeries_zero.symm)
  filter_upwards [h] with w hw
  exact sub_eq_zero.mp hw

noncomputable def chudnovskyJInvDerivativeRatioCusp : ℂ → ℂ := fun q =>
  chudnovskyE6Cusp q * (chudnovskyE4Cusp q)⁻¹

noncomputable def chudnovskyJInvComplementCusp : ℂ → ℂ := fun q =>
  1 - 1728 * chudnovskyJInvCusp q

lemma analyticAt_chudnovskyJInvDerivativeRatioCusp :
    AnalyticAt ℂ chudnovskyJInvDerivativeRatioCusp 0 := by
  exact analyticAt_chudnovskyE6Cusp.mul
    (analyticAt_chudnovskyE4Cusp.inv (by simp))

lemma analyticAt_chudnovskyJInvComplementCusp :
    AnalyticAt ℂ chudnovskyJInvComplementCusp 0 := by
  exact analyticAt_const.sub
    (analyticAt_const.mul analyticAt_chudnovskyJInvCusp)

@[simp] lemma chudnovskyJInvDerivativeRatioCusp_zero :
    chudnovskyJInvDerivativeRatioCusp 0 = 1 := by
  simp [chudnovskyJInvDerivativeRatioCusp]

@[simp] lemma chudnovskyJInvComplementCusp_zero :
    chudnovskyJInvComplementCusp 0 = 1 := by
  simp [chudnovskyJInvComplementCusp]

lemma complexTaylorSeries_chudnovskyJInvDerivativeRatioCusp :
    complexTaylorSeries chudnovskyJInvDerivativeRatioCusp =
      chudnovskyJInvDerivativeRatio := by
  have hmul := complexTaylorSeries_mul analyticAt_chudnovskyE6Cusp
    (analyticAt_chudnovskyE4Cusp.inv (by simp))
  have hinv := complexTaylorSeries_inv analyticAt_chudnovskyE4Cusp (by simp)
  change complexTaylorSeries (fun q =>
    chudnovskyE6Cusp q * (chudnovskyE4Cusp q)⁻¹) = _
  calc
    _ = complexTaylorSeries chudnovskyE6Cusp *
        complexTaylorSeries chudnovskyE4Cusp⁻¹ := by
      simpa only [Pi.inv_apply] using hmul
    _ = e6Formal * e4Formal⁻¹ := by
      rw [hinv, complexTaylorSeries_chudnovskyE6Cusp,
        complexTaylorSeries_chudnovskyE4Cusp]
    _ = chudnovskyJInvDerivativeRatio := rfl

lemma complexTaylorSeries_chudnovskyJInvComplementCusp :
    complexTaylorSeries chudnovskyJInvComplementCusp =
      chudnovskyJInvComplement := by
  let T : ℂ → ℂ := fun q => 1728 * chudnovskyJInvCusp q
  have hT : AnalyticAt ℂ T 0 :=
    analyticAt_const.mul analyticAt_chudnovskyJInvCusp
  have hTseries : complexTaylorSeries T =
      C 1728 * complexTaylorSeries chudnovskyJInvCusp := by
    exact complexTaylorSeries_const_mul analyticAt_chudnovskyJInvCusp 1728
  change complexTaylorSeries (fun q => 1 - T q) = _
  rw [complexTaylorSeries_sub analyticAt_const hT,
    complexTaylorSeries_const, hTseries,
    complexTaylorSeries_chudnovskyJInvCusp]
  rfl

lemma chudnovskyJInvEuler_eventually :
    chudnovskyAnalyticEuler chudnovskyJInvCusp =ᶠ[𝓝 0]
      fun q => chudnovskyJInvDerivativeRatioCusp q *
        chudnovskyJInvCusp q := by
  have hright : AnalyticAt ℂ
      (fun q => chudnovskyJInvDerivativeRatioCusp q *
        chudnovskyJInvCusp q) 0 :=
    analyticAt_chudnovskyJInvDerivativeRatioCusp.mul
      analyticAt_chudnovskyJInvCusp
  apply complexTaylorSeries_eventuallyEq
    (analyticAt_chudnovskyAnalyticEuler analyticAt_chudnovskyJInvCusp)
    hright
  rw [complexTaylorSeries_chudnovskyAnalyticEuler
      analyticAt_chudnovskyJInvCusp,
    complexTaylorSeries_mul
      analyticAt_chudnovskyJInvDerivativeRatioCusp
      analyticAt_chudnovskyJInvCusp,
    complexTaylorSeries_chudnovskyJInvCusp,
    complexTaylorSeries_chudnovskyJInvDerivativeRatioCusp,
    qEulerDeriv_oneOverJFormal]
  rw [chudnovskyJInvDerivativeRatio]
  ring

lemma chudnovskyAnalyticEuler_comp_JInv_eventually {f : ℂ → ℂ}
    (hf : AnalyticAt ℂ f 0) :
    chudnovskyAnalyticEuler (f ∘ chudnovskyJInvCusp) =ᶠ[𝓝 0]
      fun q => chudnovskyJInvDerivativeRatioCusp q *
        chudnovskyAnalyticEuler f (chudnovskyJInvCusp q) := by
  have hfAt : ∀ᶠ q in 𝓝 0,
      AnalyticAt ℂ f (chudnovskyJInvCusp q) :=
    by
      have hf0 : AnalyticAt ℂ f (chudnovskyJInvCusp 0) := by simpa using hf
      exact analyticAt_chudnovskyJInvCusp.continuousAt.eventually
        hf0.eventually_analyticAt
  filter_upwards [hfAt,
    analyticAt_chudnovskyJInvCusp.eventually_analyticAt,
    chudnovskyJInvEuler_eventually] with q hfq hwq htheta
  rw [chudnovskyAnalyticEuler, chudnovskyAnalyticEuler]
  rw [deriv_comp q hfq.differentiableAt hwq.differentiableAt]
  change q * (deriv f (chudnovskyJInvCusp q) *
      deriv chudnovskyJInvCusp q) =
    chudnovskyJInvDerivativeRatioCusp q *
      (chudnovskyJInvCusp q * deriv f (chudnovskyJInvCusp q))
  change q * deriv chudnovskyJInvCusp q =
    chudnovskyJInvDerivativeRatioCusp q * chudnovskyJInvCusp q at htheta
  rw [show q * (deriv f (chudnovskyJInvCusp q) *
      deriv chudnovskyJInvCusp q) =
    (q * deriv chudnovskyJInvCusp q) *
      deriv f (chudnovskyJInvCusp q) by ring, htheta]
  ring

noncomputable def chudnovskyGaussAtJInv : ℂ → ℂ :=
  chudnovskyGaussComplex ∘ chudnovskyJInvCusp

noncomputable def chudnovskyGaussEulerAtJInv : ℂ → ℂ :=
  chudnovskyGaussEuler ∘ chudnovskyJInvCusp

noncomputable def chudnovskyGaussEulerTwoAtJInv : ℂ → ℂ :=
  chudnovskyGaussEulerTwo ∘ chudnovskyJInvCusp

lemma analyticAt_chudnovskyGaussAtJInv :
    AnalyticAt ℂ chudnovskyGaussAtJInv 0 := by
  have houter : AnalyticAt ℂ chudnovskyGaussComplex
      (chudnovskyJInvCusp 0) := by simpa using analyticAt_chudnovskyGaussComplex
  exact houter.comp analyticAt_chudnovskyJInvCusp

lemma analyticAt_chudnovskyGaussEulerAtJInv :
    AnalyticAt ℂ chudnovskyGaussEulerAtJInv 0 := by
  have houter : AnalyticAt ℂ chudnovskyGaussEuler
      (chudnovskyJInvCusp 0) := by simpa using analyticAt_chudnovskyGaussEuler
  exact houter.comp analyticAt_chudnovskyJInvCusp

lemma analyticAt_chudnovskyGaussEulerTwoAtJInv :
    AnalyticAt ℂ chudnovskyGaussEulerTwoAtJInv 0 := by
  have houter : AnalyticAt ℂ chudnovskyGaussEulerTwo
      (chudnovskyJInvCusp 0) := by simpa using analyticAt_chudnovskyGaussEulerTwo
  exact houter.comp analyticAt_chudnovskyJInvCusp

@[simp] lemma chudnovskyGaussAtJInv_zero :
    chudnovskyGaussAtJInv 0 = 1 := by
  simp [chudnovskyGaussAtJInv]

lemma chudnovskyGaussAtJInv_euler_eventually :
    chudnovskyAnalyticEuler chudnovskyGaussAtJInv =ᶠ[𝓝 0]
      fun q => chudnovskyJInvDerivativeRatioCusp q *
        chudnovskyGaussEulerAtJInv q := by
  exact chudnovskyAnalyticEuler_comp_JInv_eventually
    analyticAt_chudnovskyGaussComplex

lemma chudnovskyGaussEulerAtJInv_euler_eventually :
    chudnovskyAnalyticEuler chudnovskyGaussEulerAtJInv =ᶠ[𝓝 0]
      fun q => chudnovskyJInvDerivativeRatioCusp q *
        chudnovskyGaussEulerTwoAtJInv q := by
  exact chudnovskyAnalyticEuler_comp_JInv_eventually
    analyticAt_chudnovskyGaussEuler

lemma chudnovskyGaussAtJInv_euler_two_eventually :
    chudnovskyAnalyticEuler
        (chudnovskyAnalyticEuler chudnovskyGaussAtJInv) =ᶠ[𝓝 0]
      fun q =>
        chudnovskyAnalyticEuler chudnovskyJInvDerivativeRatioCusp q *
            chudnovskyGaussEulerAtJInv q +
          chudnovskyJInvDerivativeRatioCusp q ^ 2 *
            chudnovskyGaussEulerTwoAtJInv q := by
  let a := chudnovskyJInvDerivativeRatioCusp
  let U := chudnovskyGaussEulerAtJInv
  let V := chudnovskyGaussEulerTwoAtJInv
  let K := chudnovskyGaussAtJInv
  have hfirst : chudnovskyAnalyticEuler K =ᶠ[𝓝 0]
      fun q => a q * U q := chudnovskyGaussAtJInv_euler_eventually
  have hUtheta : chudnovskyAnalyticEuler U =ᶠ[𝓝 0]
      fun q => a q * V q := chudnovskyGaussEulerAtJInv_euler_eventually
  have hderiv := hfirst.deriv
  filter_upwards [hderiv, hUtheta,
    analyticAt_chudnovskyJInvDerivativeRatioCusp.eventually_analyticAt,
    analyticAt_chudnovskyGaussEulerAtJInv.eventually_analyticAt] with
      q hder hU ha hUa
  change q * deriv (chudnovskyAnalyticEuler K) q =
    q * deriv a q * U q + a q ^ 2 * V q
  rw [hder, show (fun q => a q * U q) = a * U by rfl,
    deriv_mul ha.differentiableAt hUa.differentiableAt]
  change q * (deriv a q * U q + a q * deriv U q) = _
  change q * deriv U q = a q * V q at hU
  calc
    q * (deriv a q * U q + a q * deriv U q) =
        q * deriv a q * U q + a q * (q * deriv U q) := by ring
    _ = q * deriv a q * U q + a q ^ 2 * V q := by rw [hU]; ring

noncomputable def chudnovskyGaussCompositeOperatorError : ℂ → ℂ := fun q =>
  chudnovskyJInvDerivativeRatioCusp q *
        chudnovskyJInvComplementCusp q *
      chudnovskyAnalyticEuler
        (chudnovskyAnalyticEuler chudnovskyGaussAtJInv) q -
    chudnovskyJInvComplementCusp q *
        chudnovskyAnalyticEuler chudnovskyJInvDerivativeRatioCusp q *
      chudnovskyAnalyticEuler chudnovskyGaussAtJInv q -
    864 * chudnovskyJInvDerivativeRatioCusp q ^ 2 *
        chudnovskyJInvCusp q *
      chudnovskyAnalyticEuler chudnovskyGaussAtJInv q -
    60 * chudnovskyJInvDerivativeRatioCusp q ^ 3 *
      chudnovskyJInvCusp q * chudnovskyGaussAtJInv q

lemma analyticAt_chudnovskyGaussCompositeOperatorError :
    AnalyticAt ℂ chudnovskyGaussCompositeOperatorError 0 := by
  have ha := analyticAt_chudnovskyJInvDerivativeRatioCusp
  have hb := analyticAt_chudnovskyJInvComplementCusp
  have hw := analyticAt_chudnovskyJInvCusp
  have hK := analyticAt_chudnovskyGaussAtJInv
  have hDa := analyticAt_chudnovskyAnalyticEuler ha
  have hDK := analyticAt_chudnovskyAnalyticEuler hK
  have hD2K := analyticAt_chudnovskyAnalyticEuler hDK
  change AnalyticAt ℂ (fun q =>
    chudnovskyJInvDerivativeRatioCusp q *
          chudnovskyJInvComplementCusp q *
        chudnovskyAnalyticEuler
          (chudnovskyAnalyticEuler chudnovskyGaussAtJInv) q -
      chudnovskyJInvComplementCusp q *
          chudnovskyAnalyticEuler chudnovskyJInvDerivativeRatioCusp q *
        chudnovskyAnalyticEuler chudnovskyGaussAtJInv q -
      864 * chudnovskyJInvDerivativeRatioCusp q ^ 2 *
          chudnovskyJInvCusp q *
        chudnovskyAnalyticEuler chudnovskyGaussAtJInv q -
      60 * chudnovskyJInvDerivativeRatioCusp q ^ 3 *
        chudnovskyJInvCusp q * chudnovskyGaussAtJInv q) 0
  fun_prop

lemma chudnovskyGaussCompositeOperatorError_eventually :
    chudnovskyGaussCompositeOperatorError =ᶠ[𝓝 0] 0 := by
  have hWtendsto : Tendsto chudnovskyJInvCusp (𝓝 0) (𝓝 0) := by
    have h := analyticAt_chudnovskyJInvCusp.continuousAt
    change Tendsto chudnovskyJInvCusp (𝓝 0)
      (𝓝 (chudnovskyJInvCusp 0)) at h
    simpa using h
  have hgauss' := Filter.EventuallyEq.comp_tendsto
    (g := chudnovskyJInvCusp) (lc := 𝓝 0)
    chudnovskyGaussODE_eventually
    hWtendsto
  have hgauss : ∀ᶠ q in 𝓝 0,
      chudnovskyGaussEulerTwoAtJInv q =
        chudnovskyJInvCusp q *
          (1728 * chudnovskyGaussEulerTwoAtJInv q +
            864 * chudnovskyGaussEulerAtJInv q +
            60 * chudnovskyGaussAtJInv q) := by
    change (fun q => chudnovskyGaussEulerTwo (chudnovskyJInvCusp q)) =ᶠ[𝓝 0]
      fun q => chudnovskyJInvCusp q *
        (1728 * chudnovskyGaussEulerTwo (chudnovskyJInvCusp q) +
          864 * chudnovskyGaussEuler (chudnovskyJInvCusp q) +
          60 * chudnovskyGaussComplex (chudnovskyJInvCusp q))
    exact hgauss'
  filter_upwards [chudnovskyGaussAtJInv_euler_eventually,
    chudnovskyGaussAtJInv_euler_two_eventually, hgauss] with q hD hD2 hgauss
  let a := chudnovskyJInvDerivativeRatioCusp q
  let b := chudnovskyJInvComplementCusp q
  let w := chudnovskyJInvCusp q
  let K := chudnovskyGaussAtJInv q
  let U := chudnovskyGaussEulerAtJInv q
  let V := chudnovskyGaussEulerTwoAtJInv q
  let Da := chudnovskyAnalyticEuler chudnovskyJInvDerivativeRatioCusp q
  change chudnovskyAnalyticEuler chudnovskyGaussAtJInv q = a * U at hD
  change chudnovskyAnalyticEuler
      (chudnovskyAnalyticEuler chudnovskyGaussAtJInv) q =
    Da * U + a ^ 2 * V at hD2
  change V = w * (1728 * V + 864 * U + 60 * K) at hgauss
  change a * b *
      chudnovskyAnalyticEuler
        (chudnovskyAnalyticEuler chudnovskyGaussAtJInv) q -
    b * Da * chudnovskyAnalyticEuler chudnovskyGaussAtJInv q -
    864 * a ^ 2 * w * chudnovskyAnalyticEuler chudnovskyGaussAtJInv q -
    60 * a ^ 3 * w * K = 0
  rw [hD, hD2]
  have hb : b = 1 - 1728 * w := rfl
  rw [hb]
  linear_combination a ^ 3 * hgauss

lemma complexTaylorSeries_chudnovskyGaussCompositeOperatorError :
    complexTaylorSeries chudnovskyGaussCompositeOperatorError =
      chudnovskyGaussModularOperator
        (complexTaylorSeries chudnovskyGaussAtJInv) := by
  let a := chudnovskyJInvDerivativeRatioCusp
  let b := chudnovskyJInvComplementCusp
  let w := chudnovskyJInvCusp
  let K := chudnovskyGaussAtJInv
  let Da := chudnovskyAnalyticEuler a
  let DK := chudnovskyAnalyticEuler K
  let D2K := chudnovskyAnalyticEuler DK
  let T1 : ℂ → ℂ := fun q => a q * b q * D2K q
  let T2 : ℂ → ℂ := fun q => b q * Da q * DK q
  let T3 : ℂ → ℂ := fun q => 864 * a q ^ 2 * w q * DK q
  let T4 : ℂ → ℂ := fun q => 60 * a q ^ 3 * w q * K q
  have ha : AnalyticAt ℂ a 0 := analyticAt_chudnovskyJInvDerivativeRatioCusp
  have hb : AnalyticAt ℂ b 0 := analyticAt_chudnovskyJInvComplementCusp
  have hw : AnalyticAt ℂ w 0 := analyticAt_chudnovskyJInvCusp
  have hK : AnalyticAt ℂ K 0 := analyticAt_chudnovskyGaussAtJInv
  have hDa : AnalyticAt ℂ Da 0 := analyticAt_chudnovskyAnalyticEuler ha
  have hDK : AnalyticAt ℂ DK 0 := analyticAt_chudnovskyAnalyticEuler hK
  have hD2K : AnalyticAt ℂ D2K 0 := analyticAt_chudnovskyAnalyticEuler hDK
  have hT1 : AnalyticAt ℂ T1 0 := (ha.mul hb).mul hD2K
  have hT2 : AnalyticAt ℂ T2 0 := (hb.mul hDa).mul hDK
  have hT3 : AnalyticAt ℂ T3 0 :=
    (((analyticAt_const.mul (ha.pow 2)).mul hw).mul hDK)
  have hT4 : AnalyticAt ℂ T4 0 :=
    (((analyticAt_const.mul (ha.pow 3)).mul hw).mul hK)
  have ha2 : AnalyticAt ℂ (fun q => a q ^ 2) 0 := by fun_prop
  have ha3 : AnalyticAt ℂ (fun q => a q ^ 3) 0 := by fun_prop
  have sa : complexTaylorSeries a = chudnovskyJInvDerivativeRatio :=
    complexTaylorSeries_chudnovskyJInvDerivativeRatioCusp
  have sb : complexTaylorSeries b = chudnovskyJInvComplement :=
    complexTaylorSeries_chudnovskyJInvComplementCusp
  have sw : complexTaylorSeries w = oneOverJFormal :=
    complexTaylorSeries_chudnovskyJInvCusp
  have sDa : complexTaylorSeries Da =
      qEulerDeriv chudnovskyJInvDerivativeRatio := by
    rw [complexTaylorSeries_chudnovskyAnalyticEuler ha, sa]
  have sDK : complexTaylorSeries DK =
      qEulerDeriv (complexTaylorSeries K) :=
    complexTaylorSeries_chudnovskyAnalyticEuler hK
  have sD2K : complexTaylorSeries D2K =
      qEulerDeriv (qEulerDeriv (complexTaylorSeries K)) := by
    rw [complexTaylorSeries_chudnovskyAnalyticEuler hDK, sDK]
  have sT1 : complexTaylorSeries T1 =
      chudnovskyJInvDerivativeRatio * chudnovskyJInvComplement *
        qEulerDeriv (qEulerDeriv (complexTaylorSeries K)) := by
    change complexTaylorSeries (fun q => a q * b q * D2K q) = _
    rw [complexTaylorSeries_mul_three ha hb hD2K, sa, sb, sD2K]
  have sT2 : complexTaylorSeries T2 =
      chudnovskyJInvComplement *
          qEulerDeriv chudnovskyJInvDerivativeRatio *
        qEulerDeriv (complexTaylorSeries K) := by
    change complexTaylorSeries (fun q => b q * Da q * DK q) = _
    rw [complexTaylorSeries_mul_three hb hDa hDK, sb, sDa, sDK]
  have sT3 : complexTaylorSeries T3 =
      864 * chudnovskyJInvDerivativeRatio ^ 2 * oneOverJFormal *
        qEulerDeriv (complexTaylorSeries K) := by
    have h864 : C (864 : ℂ) = (864 : ℂ⟦X⟧) := map_ofNat C 864
    have hmul := complexTaylorSeries_mul_four
      (f := fun _ : ℂ => 864) (g := fun q => a q ^ 2)
      (h := w) (i := DK) analyticAt_const ha2 hw hDK
    change complexTaylorSeries (fun q =>
      (fun _ : ℂ => 864) q * (fun z => a z ^ 2) q * w q * DK q) = _
    rw [hmul,
      complexTaylorSeries_const,
      complexTaylorSeries_pow ha,
      sa, sw, sDK]
    rw [h864]
  have sT4 : complexTaylorSeries T4 =
      60 * chudnovskyJInvDerivativeRatio ^ 3 * oneOverJFormal *
        complexTaylorSeries K := by
    have h60 : C (60 : ℂ) = (60 : ℂ⟦X⟧) := map_ofNat C 60
    have hmul := complexTaylorSeries_mul_four
      (f := fun _ : ℂ => 60) (g := fun q => a q ^ 3)
      (h := w) (i := K) analyticAt_const ha3 hw hK
    change complexTaylorSeries (fun q =>
      (fun _ : ℂ => 60) q * (fun z => a z ^ 3) q * w q * K q) = _
    rw [hmul,
      complexTaylorSeries_const,
      complexTaylorSeries_pow ha,
      sa, sw]
    rw [h60]
  change complexTaylorSeries (fun q => T1 q - T2 q - T3 q - T4 q) = _
  rw [complexTaylorSeries_sub_four hT1 hT2 hT3 hT4,
    sT1, sT2, sT3, sT4]
  rfl

lemma chudnovskyGaussAtJInv_operator :
    chudnovskyGaussModularOperator
      (complexTaylorSeries chudnovskyGaussAtJInv) = 0 := by
  rw [← complexTaylorSeries_chudnovskyGaussCompositeOperatorError]
  rw [complexTaylorSeries_congr
    chudnovskyGaussCompositeOperatorError_eventually]
  exact complexTaylorSeries_zero

lemma complexTaylorSeries_chudnovskyGaussAtJInv :
    complexTaylorSeries chudnovskyGaussAtJInv =
      chudnovskyE4FourthRoot := by
  apply chudnovskyGaussModularOperator_unique
  · exact chudnovskyGaussAtJInv_operator
  · exact chudnovskyE4FourthRoot_operator
  · rw [← coeff_zero_eq_constantCoeff, coeff_complexTaylorSeries]
    simp

lemma chudnovskyGaussAtJInv_pow_four_eventually :
    (fun q => chudnovskyGaussAtJInv q ^ 4) =ᶠ[𝓝 0]
      chudnovskyE4Cusp := by
  apply complexTaylorSeries_eventuallyEq
    (analyticAt_chudnovskyGaussAtJInv.pow 4)
    analyticAt_chudnovskyE4Cusp
  rw [show chudnovskyGaussAtJInv ^ 4 =
    (fun q => chudnovskyGaussAtJInv q ^ 4) by rfl]
  rw [complexTaylorSeries_pow analyticAt_chudnovskyGaussAtJInv,
    complexTaylorSeries_chudnovskyGaussAtJInv,
    chudnovskyE4FourthRoot_pow_four,
    complexTaylorSeries_chudnovskyE4Cusp]

end Submission.Helpers
