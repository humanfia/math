import Submission.OnsagerSeries

open Filter
open scoped Topology

namespace Submission.OnsagerFormula

open OnsagerSeries

/-- The self-dual coordinate.  Its square complement is Onsager's elliptic
modulus squared. -/
noncomputable def selfDualCoord (β : ℝ) : ℝ :=
  (Real.sinh (2 * β) ^ 2 - 1) / (Real.sinh (2 * β) ^ 2 + 1)

/-- A convenient analytic parametrization through the self-dual point. -/
noncomputable def betaCurve (x : ℝ) : ℝ :=
  Real.arsinh (Real.exp x) / 2

noncomputable def betaCritical : ℝ := betaCurve 0

/-- Onsager's pressure, written as a uniformly convergent series. -/
noncomputable def onsagerPressure (β : ℝ) : ℝ :=
  Real.log (2 * Real.cosh (2 * β)) -
    criticalSeries (selfDualCoord β) / 4

theorem betaCritical_pos : 0 < betaCritical := by
  rw [betaCritical, betaCurve]
  exact div_pos (Real.arsinh_pos_iff.mpr (Real.exp_pos 0)) (by norm_num)

theorem betaCurve_pos (x : ℝ) : 0 < betaCurve x := by
  rw [betaCurve]
  exact div_pos (Real.arsinh_pos_iff.mpr (Real.exp_pos x)) (by norm_num)

theorem betaCurve_lt_critical {x : ℝ} (hx : x < 0) :
    betaCurve x < betaCritical := by
  simp only [betaCritical, betaCurve]
  exact (div_lt_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 2)).2
    (Real.arsinh_lt_arsinh.mpr (Real.exp_lt_exp.mpr hx))

@[simp]
theorem betaCurve_zero : betaCurve 0 = betaCritical := rfl

theorem analyticAt_betaCurve (x : ℝ) : AnalyticAt ℝ betaCurve x := by
  unfold betaCurve
  fun_prop

theorem selfDualCoord_betaCurve (x : ℝ) :
    selfDualCoord (betaCurve x) = Real.tanh x := by
  rw [selfDualCoord, betaCurve]
  have hexp : Real.sinh (2 * (Real.arsinh (Real.exp x) / 2)) = Real.exp x := by
    rw [show 2 * (Real.arsinh (Real.exp x) / 2) = Real.arsinh (Real.exp x) by ring]
    exact Real.sinh_arsinh _
  rw [hexp, Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
  have hex : Real.exp x ≠ 0 := (Real.exp_pos x).ne'
  have hneg : Real.exp (-x) = (Real.exp x)⁻¹ := by rw [Real.exp_neg]
  rw [hneg]
  field_simp

theorem cosh_betaCurve_eq (x : ℝ) :
    Real.cosh (2 * betaCurve x) =
      Real.exp x * Real.cosh (2 * betaCurve (-x)) := by
  apply (sq_eq_sq₀ (Real.cosh_pos _).le
    (mul_nonneg (Real.exp_pos x).le (Real.cosh_pos _).le)).mp
  have hx : Real.sinh (2 * betaCurve x) = Real.exp x := by
    rw [betaCurve, show 2 * (Real.arsinh (Real.exp x) / 2) =
      Real.arsinh (Real.exp x) by ring, Real.sinh_arsinh]
  have hneg : Real.sinh (2 * betaCurve (-x)) = Real.exp (-x) := by
    rw [betaCurve, show 2 * (Real.arsinh (Real.exp (-x)) / 2) =
      Real.arsinh (Real.exp (-x)) by ring, Real.sinh_arsinh]
  have hcancel : Real.exp x ^ 2 * Real.exp (-x) ^ 2 = 1 := by
    rw [← mul_pow, ← Real.exp_add]
    norm_num
  rw [show Real.cosh (2 * betaCurve x) ^ 2 =
      1 + Real.sinh (2 * betaCurve x) ^ 2 by
        nlinarith [Real.cosh_sq_sub_sinh_sq (2 * betaCurve x)],
    mul_pow,
    show Real.cosh (2 * betaCurve (-x)) ^ 2 =
      1 + Real.sinh (2 * betaCurve (-x)) ^ 2 by
        nlinarith [Real.cosh_sq_sub_sinh_sq (2 * betaCurve (-x))],
    hx, hneg]
  nlinarith

theorem regularPart_betaCurve_sub_neg (x : ℝ) :
    Real.log (2 * Real.cosh (2 * betaCurve x)) -
      Real.log (2 * Real.cosh (2 * betaCurve (-x))) = x := by
  rw [cosh_betaCurve_eq]
  have hrewrite :
      2 * (Real.exp x * Real.cosh (2 * betaCurve (-x))) =
        Real.exp x * (2 * Real.cosh (2 * betaCurve (-x))) := by ring
  rw [hrewrite, Real.log_mul (Real.exp_ne_zero x)
    (by positivity : 2 * Real.cosh (2 * betaCurve (-x)) ≠ 0), Real.log_exp]
  ring

theorem onsagerPressure_betaCurve_sub_neg (x : ℝ) :
    onsagerPressure (betaCurve x) - onsagerPressure (betaCurve (-x)) = x := by
  rw [onsagerPressure, onsagerPressure, selfDualCoord_betaCurve,
    selfDualCoord_betaCurve, Real.tanh_neg, criticalSeries_neg]
  linarith [regularPart_betaCurve_sub_neg x]

theorem analyticAt_tanh (x : ℝ) : AnalyticAt ℝ Real.tanh x := by
  have h : AnalyticAt ℝ (fun y : ℝ => Real.sinh y / Real.cosh y) x :=
    Real.analyticAt_sinh.div Real.analyticAt_cosh (Real.cosh_pos x).ne'
  apply h.congr
  exact Filter.Eventually.of_forall fun y => (Real.tanh_eq_sinh_div_cosh y).symm

theorem analyticAt_selfDualCoord (β : ℝ) : AnalyticAt ℝ selfDualCoord β := by
  have hinner : AnalyticAt ℝ (fun γ : ℝ => 2 * γ) β := by fun_prop
  have hsinh : AnalyticAt ℝ (fun γ : ℝ => Real.sinh (2 * γ)) β := by
    simpa only [Function.comp_def] using Real.analyticAt_sinh.comp hinner
  have hsq : AnalyticAt ℝ (fun γ : ℝ => Real.sinh (2 * γ) ^ 2) β := hsinh.pow 2
  exact (hsq.sub analyticAt_const).div (hsq.add analyticAt_const) (by positivity)

theorem selfDualCoord_mem_Ioo_of_pos {β : ℝ} (hβ : 0 < β) :
    selfDualCoord β ∈ Set.Ioo (-1 : ℝ) 1 := by
  have hs : 0 < Real.sinh (2 * β) := by positivity
  rw [selfDualCoord]
  constructor
  · rw [lt_div_iff₀ (by positivity : 0 < Real.sinh (2 * β) ^ 2 + 1)]
    nlinarith [sq_pos_of_pos hs]
  · rw [div_lt_iff₀ (by positivity : 0 < Real.sinh (2 * β) ^ 2 + 1)]
    nlinarith [sq_pos_of_pos hs]

theorem selfDualCoord_neg_of_lt_critical {β : ℝ}
    (hβ : 0 < β) (hcrit : β < betaCritical) :
    selfDualCoord β < 0 := by
  have htwo : 2 * β < Real.arsinh 1 := by
    rw [betaCritical, betaCurve] at hcrit
    norm_num at hcrit
    linarith
  have hslt : Real.sinh (2 * β) < 1 := by
    rw [← Real.sinh_arsinh 1]
    exact Real.sinh_lt_sinh.mpr htwo
  have hspos : 0 < Real.sinh (2 * β) := by positivity
  rw [selfDualCoord]
  exact div_neg_of_neg_of_pos (by nlinarith [sq_nonneg (Real.sinh (2 * β))]) (by positivity)

theorem analyticAt_onsagerPressure_of_lt_critical
    {β : ℝ} (hβ : 0 < β) (hcrit : β < betaCritical) :
    AnalyticAt ℝ onsagerPressure β := by
  have hcoordMem := selfDualCoord_mem_Ioo_of_pos hβ
  have hcoordNeg := selfDualCoord_neg_of_lt_critical hβ hcrit
  have hcoordSqPos : 0 < selfDualCoord β ^ 2 := sq_pos_of_neg hcoordNeg
  have hcoordSqLt : selfDualCoord β ^ 2 < 1 := by
    nlinarith [hcoordMem.1, hcoordMem.2]
  have hz : |1 - selfDualCoord β ^ 2| < 1 := by
    rw [abs_of_pos (by linarith)]
    linarith
  have hsingular : AnalyticAt ℝ
      (fun γ : ℝ => criticalSeries (selfDualCoord γ)) β := by
    simpa only [Function.comp_def] using
      AnalyticAt.comp (g := criticalSeries) (f := selfDualCoord) (x := β)
        (analyticAt_criticalSeries hz) (analyticAt_selfDualCoord β)
  have hinner : AnalyticAt ℝ (fun γ : ℝ => 2 * γ) β := by fun_prop
  have hcosh : AnalyticAt ℝ (fun γ : ℝ => Real.cosh (2 * γ)) β := by
    simpa only [Function.comp_def] using Real.analyticAt_cosh.comp hinner
  have hregular : AnalyticAt ℝ
      (fun γ : ℝ => Real.log (2 * Real.cosh (2 * γ))) β := by
    have harg : 0 < 2 * Real.cosh (2 * β) :=
      mul_pos (by norm_num) (Real.cosh_pos _)
    exact (analyticAt_const.mul hcosh).log harg
  unfold onsagerPressure
  exact hregular.sub hsingular.div_const

/-- A local analytic inverse to `tanh`, expressed without needing a global
analyticity theorem for `Real.artanh`. -/
noncomputable def inverseTanh (u : ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.log ((1 + u) / (1 - u))

theorem analyticAt_inverseTanh : AnalyticAt ℝ inverseTanh 0 := by
  unfold inverseTanh
  have hid : AnalyticAt ℝ (fun u : ℝ => u) 0 := analyticAt_id
  have hnum : AnalyticAt ℝ (fun u : ℝ => 1 + u) 0 := analyticAt_const.add hid
  have hden : AnalyticAt ℝ (fun u : ℝ => 1 - u) 0 := analyticAt_const.sub hid
  have hquot : AnalyticAt ℝ (fun u : ℝ => (1 + u) / (1 - u)) 0 :=
    hnum.div hden (by norm_num)
  exact analyticAt_const.mul (hquot.log (by norm_num))

@[simp]
theorem inverseTanh_zero : inverseTanh 0 = 0 := by
  simp [inverseTanh]

theorem tanh_inverseTanh_eventually :
    ∀ᶠ u in 𝓝 (0 : ℝ), Real.tanh (inverseTanh u) = u := by
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with u hu
  have huIoo : u ∈ Set.Ioo (-1 : ℝ) 1 := by
    simpa [Real.dist_eq, abs_lt] using hu
  rw [inverseTanh, ← Real.artanh_eq_half_log ⟨huIoo.1.le, huIoo.2.le⟩]
  exact Real.tanh_artanh huIoo

theorem not_analyticAt_criticalSeries_tanh :
    ¬ AnalyticAt ℝ (fun x : ℝ => criticalSeries (Real.tanh x)) 0 := by
  intro h
  have hcomp : AnalyticAt ℝ
      (fun u : ℝ => criticalSeries (Real.tanh (inverseTanh u))) 0 := by
    simpa only [Function.comp_def] using
      h.comp_of_eq analyticAt_inverseTanh inverseTanh_zero
  apply not_analyticAt_criticalSeries
  apply hcomp.congr
  filter_upwards [tanh_inverseTanh_eventually] with u hu
  rw [hu]

theorem analyticAt_regularPart_betaCurve : AnalyticAt ℝ
    (fun x : ℝ => Real.log (2 * Real.cosh (2 * betaCurve x))) 0 := by
  have hinner : AnalyticAt ℝ (fun x : ℝ => 2 * betaCurve x) 0 :=
    analyticAt_const.mul (analyticAt_betaCurve 0)
  have hcosh : AnalyticAt ℝ (fun x : ℝ => Real.cosh (2 * betaCurve x)) 0 := by
    simpa only [Function.comp_def] using Real.analyticAt_cosh.comp hinner
  have harg : AnalyticAt ℝ (fun x : ℝ => 2 * Real.cosh (2 * betaCurve x)) 0 := by
    exact analyticAt_const.mul hcosh
  exact harg.log (by positivity)

theorem continuousAt_onsagerPressure_betaCurve :
    ContinuousAt (fun x : ℝ => onsagerPressure (betaCurve x)) 0 := by
  have hcritical :
      ContinuousAt (fun x : ℝ => criticalSeries (Real.tanh x)) 0 :=
    by simpa only [Function.comp_def] using
      continuousAt_criticalSeries_zero.comp_of_eq
        (analyticAt_tanh 0).continuousAt (by simp)
  apply (analyticAt_regularPart_betaCurve.continuousAt.sub
    (hcritical.div_const 4)).congr
  filter_upwards [] with x
  simp only [Pi.sub_apply, onsagerPressure, selfDualCoord_betaCurve]

theorem not_analyticAt_onsagerPressure_betaCurve :
    ¬ AnalyticAt ℝ (fun x : ℝ => onsagerPressure (betaCurve x)) 0 := by
  intro hcomp
  have hseries : AnalyticAt ℝ
      (fun x : ℝ => criticalSeries (Real.tanh x)) 0 := by
    have hrewrite : (fun x : ℝ => criticalSeries (Real.tanh x)) =
        fun x : ℝ => 4 *
          (Real.log (2 * Real.cosh (2 * betaCurve x)) -
            onsagerPressure (betaCurve x)) := by
      funext x
      rw [onsagerPressure, selfDualCoord_betaCurve]
      ring
    rw [hrewrite]
    exact analyticAt_const.mul (analyticAt_regularPart_betaCurve.sub hcomp)
  exact not_analyticAt_criticalSeries_tanh hseries

theorem not_analyticAt_onsagerPressure :
    ¬ AnalyticAt ℝ onsagerPressure betaCritical := by
  intro hpressure
  apply not_analyticAt_onsagerPressure_betaCurve
  simpa only [Function.comp_def] using
    hpressure.comp_of_eq (analyticAt_betaCurve 0) betaCurve_zero

end Submission.OnsagerFormula
