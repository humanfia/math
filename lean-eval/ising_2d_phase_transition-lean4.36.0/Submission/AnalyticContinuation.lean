import Submission.OnsagerFormula

open Filter
open scoped Topology

namespace Submission.AnalyticContinuation

open OnsagerFormula
open OnsagerSeries

/-- A high-temperature identification on any nonempty interval already forces
a singularity at some positive inverse temperature.  The proof analytically
continues the identity up to the self-dual point.  There, the continued germ
would have zero derivative and hence a quadratic Taylor bound, contradicting
the logarithmically divergent quadratic quotient of `criticalSeries`. -/
theorem exists_positive_not_analyticAt_of_local_eq
    (F : ℝ → ℝ)
    (hlocal : ∃ x₀ : ℝ, x₀ < 0 ∧
      (fun x : ℝ => F (betaCurve x)) =ᶠ[𝓝 x₀]
        (fun x : ℝ => onsagerPressure (betaCurve x))) :
    ∃ β : ℝ, 0 < β ∧ ¬ AnalyticAt ℝ F β := by
  by_contra hnone
  push Not at hnone
  have hFcurve : AnalyticOnNhd ℝ (fun x : ℝ => F (betaCurve x)) Set.univ := by
    intro x _
    simpa only [Function.comp_def] using
      (hnone (betaCurve x) (betaCurve_pos x)).comp (analyticAt_betaCurve x)
  have hPcurveNeg : AnalyticOnNhd ℝ
      (fun x : ℝ => onsagerPressure (betaCurve x)) (Set.Iio 0) := by
    intro x hx
    simpa only [Function.comp_def] using
      (analyticAt_onsagerPressure_of_lt_critical (betaCurve_pos x)
        (betaCurve_lt_critical hx)).comp (analyticAt_betaCurve x)
  obtain ⟨x₀, hx₀, heqLocal⟩ := hlocal
  have heqNeg : Set.EqOn
      (fun x : ℝ => F (betaCurve x))
      (fun x : ℝ => onsagerPressure (betaCurve x)) (Set.Iio 0) :=
    (hFcurve.mono (Set.subset_univ _)).eqOn_of_preconnected_of_eventuallyEq
      hPcurveNeg isPreconnected_Iio hx₀ heqLocal
  let H : ℝ → ℝ := fun u => 4 *
    (Real.log (2 * Real.cosh (2 * betaCurve (inverseTanh u))) -
      F (betaCurve (inverseTanh u)))
  have hH : AnalyticAt ℝ H 0 := by
    have hregular : AnalyticAt ℝ
        (fun u : ℝ => Real.log
          (2 * Real.cosh (2 * betaCurve (inverseTanh u)))) 0 := by
      simpa only [Function.comp_def] using
        analyticAt_regularPart_betaCurve.comp_of_eq
          analyticAt_inverseTanh inverseTanh_zero
    have hF : AnalyticAt ℝ
        (fun u : ℝ => F (betaCurve (inverseTanh u))) 0 := by
      simpa only [Function.comp_def] using
        (hFcurve 0 (Set.mem_univ 0)).comp_of_eq
          analyticAt_inverseTanh inverseTanh_zero
    exact analyticAt_const.mul (hregular.sub hF)
  have heqLeft : H =ᶠ[𝓝[<] (0 : ℝ)] criticalSeries := by
    have hball : ∀ᶠ u in 𝓝[<] (0 : ℝ), u ∈ Metric.ball (0 : ℝ) 1 :=
      Filter.Eventually.filter_mono nhdsWithin_le_nhds
        (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one)
    filter_upwards [hball, self_mem_nhdsWithin] with u huBall huNeg
    have huIoo : u ∈ Set.Ioo (-1 : ℝ) 0 := by
      have huAbs : |u| < 1 := by
        simpa [Real.dist_eq] using huBall
      exact ⟨(abs_lt.mp huAbs).1, huNeg⟩
    have huIcc : u ∈ Set.Icc (-1 : ℝ) 1 :=
      ⟨huIoo.1.le, (huIoo.2.trans zero_lt_one).le⟩
    have hinverse : inverseTanh u = Real.artanh u := by
      rw [inverseTanh, ← Real.artanh_eq_half_log huIcc]
    have hinverseNeg : inverseTanh u < 0 := by
      rw [hinverse]
      exact Real.artanh_neg huIoo
    have htanh : Real.tanh (inverseTanh u) = u := by
      rw [hinverse]
      exact Real.tanh_artanh ⟨huIoo.1, huIoo.2.trans zero_lt_one⟩
    have heq := heqNeg hinverseNeg
    change F (betaCurve (inverseTanh u)) =
      onsagerPressure (betaCurve (inverseTanh u)) at heq
    dsimp [H]
    rw [heq, onsagerPressure, selfDualCoord_betaCurve, htanh]
    ring
  have heqZero : H 0 = criticalSeries 0 := by
    have hHlim : Tendsto H (𝓝[<] (0 : ℝ)) (𝓝 (H 0)) :=
      hH.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hCritLim : Tendsto criticalSeries (𝓝[<] (0 : ℝ))
        (𝓝 (criticalSeries 0)) :=
      continuousAt_criticalSeries_zero.tendsto.mono_left nhdsWithin_le_nhds
    exact tendsto_nhds_unique (hHlim.congr' heqLeft) hCritLim
  have hHWithin : HasDerivWithinAt H 0 (Set.Iio 0) 0 :=
    hasDerivAt_criticalSeries_zero.hasDerivWithinAt.congr_of_eventuallyEq
      heqLeft heqZero
  obtain ⟨pH, hpH⟩ := hH
  have hHDeriv : HasDerivAt H (deriv H 0) 0 :=
    hpH.hasDerivAt.congr_deriv hpH.deriv.symm
  have hderivZero : deriv H 0 = 0 := by
    have hlimDeriv : Tendsto (slope H 0) (𝓝[<] (0 : ℝ))
        (𝓝 (deriv H 0)) :=
      hHDeriv.tendsto_slope.mono_left (nhdsLT_le_nhdsNE 0)
    have hlimZero : Tendsto (slope H 0) (𝓝[<] (0 : ℝ)) (𝓝 0) :=
      (hasDerivWithinAt_iff_tendsto_slope' (by simp)).mp hHWithin
    exact tendsto_nhds_unique hlimDeriv hlimZero
  have hHDerivZero : HasDerivAt H 0 0 := hHDeriv.congr_deriv hderivZero
  obtain ⟨C, hC⟩ :=
    analyticAt_quadratic_bound_of_hasDerivAt_zero ⟨pH, hpH⟩ hHDerivZero
  have hlarge : ∀ᶠ u in 𝓝[Set.compl {0}] (0 : ℝ),
      C + 1 ≤ (criticalSeries 0 - criticalSeries u) / u ^ 2 :=
    tendsto_differenceQuotient_atTop.eventually (eventually_ge_atTop (C + 1))
  have hsub : Set.Iio (0 : ℝ) ⊆ Set.compl {0} := by
    intro u hu
    change u ≠ 0
    exact ne_of_lt hu
  have hlargeLeft : ∀ᶠ u in 𝓝[<] (0 : ℝ),
      C + 1 ≤ (criticalSeries 0 - criticalSeries u) / u ^ 2 :=
    hlarge.filter_mono (nhdsWithin_mono 0 hsub)
  have hCLeft : ∀ᶠ u in 𝓝[<] (0 : ℝ),
      |H u - H 0| ≤ C * u ^ 2 :=
    hC.filter_mono nhdsWithin_le_nhds
  have hfalse : ∀ᶠ u in 𝓝[<] (0 : ℝ), False := by
    filter_upwards [hlargeLeft, hCLeft, heqLeft,
      self_mem_nhdsWithin] with u huLarge huBound huEq huNeg
    rw [huEq, heqZero] at huBound
    have hu2 : 0 < u ^ 2 := sq_pos_of_ne_zero (ne_of_lt huNeg)
    have hupper : (criticalSeries 0 - criticalSeries u) / u ^ 2 ≤ C := by
      rw [div_le_iff₀ hu2]
      calc
        criticalSeries 0 - criticalSeries u ≤
            |criticalSeries 0 - criticalSeries u| := le_abs_self _
        _ = |criticalSeries u - criticalSeries 0| := abs_sub_comm _ _
        _ ≤ C * u ^ 2 := huBound
    linarith
  rcases hfalse.exists with ⟨u, hu⟩
  exact hu.elim

/-- A local high-temperature identification and the exact self-duality equation
force a singularity somewhere on the positive-temperature axis. -/
theorem exists_positive_not_analyticAt_of_local_eq_of_duality
    (F : ℝ → ℝ)
    (hlocal : ∃ x₀ : ℝ, x₀ < 0 ∧
      (fun x : ℝ => F (betaCurve x)) =ᶠ[𝓝 x₀]
        (fun x : ℝ => onsagerPressure (betaCurve x)))
    (hdual : ∀ x : ℝ,
      F (betaCurve x) - F (betaCurve (-x)) = x) :
    ∃ β : ℝ, 0 < β ∧ ¬ AnalyticAt ℝ F β := by
  by_contra hnone
  push Not at hnone
  have hFcurve : AnalyticOnNhd ℝ (fun x : ℝ => F (betaCurve x)) Set.univ := by
    intro x _
    simpa only [Function.comp_def] using
      (hnone (betaCurve x) (betaCurve_pos x)).comp (analyticAt_betaCurve x)
  have hPcurveNeg : AnalyticOnNhd ℝ
      (fun x : ℝ => onsagerPressure (betaCurve x)) (Set.Iio 0) := by
    intro x hx
    simpa only [Function.comp_def] using
      (analyticAt_onsagerPressure_of_lt_critical (betaCurve_pos x)
        (betaCurve_lt_critical hx)).comp (analyticAt_betaCurve x)
  obtain ⟨x₀, hx₀, heqLocal⟩ := hlocal
  have heqNeg : Set.EqOn
      (fun x : ℝ => F (betaCurve x))
      (fun x : ℝ => onsagerPressure (betaCurve x)) (Set.Iio 0) :=
    (hFcurve.mono (Set.subset_univ _)).eqOn_of_preconnected_of_eventuallyEq
      hPcurveNeg isPreconnected_Iio hx₀ heqLocal
  have hseq : Tendsto (fun n : ℕ => -(1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) := by
    have hinv : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    simpa only [neg_div, neg_zero] using hinv.neg
  have hseqNeg (n : ℕ) : -(1 : ℝ) / ((n : ℝ) + 1) < 0 := by
    exact div_neg_of_neg_of_pos (by norm_num) (by positivity)
  have heqZero : F (betaCurve 0) = onsagerPressure (betaCurve 0) := by
    have hlimF : Tendsto
        (fun n : ℕ => F (betaCurve (-(1 : ℝ) / ((n : ℝ) + 1))))
        atTop (𝓝 (F (betaCurve 0))) :=
      (hFcurve 0 (Set.mem_univ 0)).continuousAt.tendsto.comp hseq
    have hlimP : Tendsto
        (fun n : ℕ => onsagerPressure (betaCurve (-(1 : ℝ) / ((n : ℝ) + 1))))
        atTop (𝓝 (onsagerPressure (betaCurve 0))) :=
      continuousAt_onsagerPressure_betaCurve.tendsto.comp hseq
    have heqSeq :
        (fun n : ℕ => F (betaCurve (-(1 : ℝ) / ((n : ℝ) + 1)))) =
          fun n : ℕ => onsagerPressure
            (betaCurve (-(1 : ℝ) / ((n : ℝ) + 1))) := by
      funext n
      exact heqNeg (hseqNeg n)
    rw [heqSeq] at hlimF
    exact tendsto_nhds_unique hlimF hlimP
  have heqAll (x : ℝ) :
      F (betaCurve x) = onsagerPressure (betaCurve x) := by
    rcases lt_trichotomy x 0 with hx | hx | hx
    · exact heqNeg hx
    · simpa [hx] using heqZero
    · have hneg : -x < 0 := neg_lt_zero.mpr hx
      have heqAtNeg : F (betaCurve (-x)) = onsagerPressure (betaCurve (-x)) :=
        heqNeg hneg
      linarith [hdual x, onsagerPressure_betaCurve_sub_neg x]
  apply not_analyticAt_onsagerPressure_betaCurve
  apply (hFcurve 0 (Set.mem_univ 0)).congr
  exact Filter.Eventually.of_forall heqAll

/-- Once the high-temperature pressure germ has been identified, the selected
thermodynamic limit supplies the exact witness required by the benchmark. -/
theorem phaseTransition_of_thermodynamic_local_eq
    (hlocal : ∃ x₀ : ℝ, x₀ < 0 ∧
      (fun x : ℝ => ThermodynamicLimit.thermodynamicFreeEnergy (betaCurve x)) =ᶠ[𝓝 x₀]
        (fun x : ℝ => onsagerPressure (betaCurve x))) :
    ∃ (F : ℝ → ℝ) (βc : ℝ),
      0 < βc ∧
        (∀ β : ℝ,
          Tendsto (fun n : ℕ =>
            LeanEval.Analysis.IsingPhaseTransition.finiteIsingFreeEnergySeq n β)
            atTop (𝓝 (F β))) ∧
        ¬ AnalyticAt ℝ F βc := by
  obtain ⟨βc, hβc, hsingular⟩ :=
    exists_positive_not_analyticAt_of_local_eq
      ThermodynamicLimit.thermodynamicFreeEnergy hlocal
  exact ⟨ThermodynamicLimit.thermodynamicFreeEnergy, βc, hβc,
    ThermodynamicLimit.tendsto_thermodynamicFreeEnergy, hsingular⟩

end Submission.AnalyticContinuation
