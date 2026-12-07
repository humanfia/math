import Submission.TerminalSectorIdentity

open Filter
open scoped BigOperators Pointwise Topology

namespace Submission.TerminalLimit

open Submission.Helpers Submission.KacWardLimit
open Submission.OnsagerFormula Submission.PressureFormula
open Submission.ShiftedSymbolLimit Submission.SymbolLimit
open Submission.TerminalCentralForm Submission.TerminalCentralPfaffian
open Submission.TerminalCoefficientSquare
open Submission.TerminalDividedExpansion
open Submission.TerminalSectorBounds Submission.TerminalSectorIdentity

noncomputable def centralCoefficient
    (L : ℕ) [NeZero L] (i : Fin 4) (t : ℝ) : ℝ :=
  centralTopCoefficient (L := L)
    (normalizedPower (2 * L ^ 2)
      (centralTerminalForm (L := L) i t))

noncomputable def centralMax
    (L : ℕ) [NeZero L] (t : ℝ) : ℝ :=
  max |centralCoefficient L 0 t|
    (max |centralCoefficient L 1 t|
      (max |centralCoefficient L 2 t|
        |centralCoefficient L 3 t|))

theorem centralCoefficient_sq
    (L : ℕ) [NeZero L] (i : Fin 4) (t : ℝ) :
    centralCoefficient L i t ^ 2 =
      frequencyProduct L (sectorShiftX i) (sectorShiftY i) t := by
  exact centralTerminalCoefficient_sq_eq_frequencyProduct L i t

theorem centralCoefficient_ne_zero
    {t : ℝ} (ht : |t| ≤ 1 / 8)
    (L : ℕ) [NeZero L] (i : Fin 4) :
    centralCoefficient L i t ≠ 0 := by
  intro hzero
  have hsq := centralCoefficient_sq L i t
  rw [hzero] at hsq
  norm_num at hsq
  exact (frequencyProduct_pos L
    (sectorShiftX i) (sectorShiftY i) ht).ne' hsq.symm

theorem centralLog_eq_shifted
    {t : ℝ} (ht : |t| ≤ 1 / 8)
    (L : ℕ) [NeZero L] (i : Fin 4) :
    Real.log |centralCoefficient L i t| / (L : ℝ) ^ 2 =
      shiftedLatticeLogSymbol L
        (sectorShiftX i) (sectorShiftY i) t / 2 := by
  have hsq := centralCoefficient_sq L i t
  have habsSq :
      |centralCoefficient L i t| ^ 2 =
        frequencyProduct L (sectorShiftX i) (sectorShiftY i) t := by
    rw [sq_abs]
    exact hsq
  calc
    Real.log |centralCoefficient L i t| / (L : ℝ) ^ 2 =
        (Real.log (|centralCoefficient L i t| ^ 2) /
          (L : ℝ) ^ 2) / 2 := by
      rw [Real.log_pow]
      norm_num
      ring
    _ = (Real.log
          (frequencyProduct L (sectorShiftX i)
            (sectorShiftY i) t) /
          (L : ℝ) ^ 2) / 2 := by rw [habsSq]
    _ = shiftedLatticeLogSymbol L
          (sectorShiftX i) (sectorShiftY i) t / 2 := by
      rw [log_frequencyProduct_div L _ _ ht]

theorem tendsto_centralLog
    {t : ℝ} (ht : |t| ≤ 1 / 8) (i : Fin 4) :
    Tendsto
      (fun n : ℕ =>
        Real.log |centralCoefficient (n + 1) i t| /
          ((n + 1 : ℕ) : ℝ) ^ 2)
      atTop (𝓝 (integralLogSymbol t / 2)) := by
  have hshift : Tendsto
      (fun n : ℕ => shiftedLatticeLogSymbol (n + 1)
        (sectorShiftX i) (sectorShiftY i) t)
      atTop (𝓝 (integralLogSymbol t)) :=
    (tendsto_add_atTop_iff_nat 1).2
      (tendsto_shiftedLatticeLogSymbol
        (sectorShiftX i) (sectorShiftY i) ht)
  have hhalf := hshift.div_const 2
  apply hhalf.congr'
  exact Filter.Eventually.of_forall fun n =>
    (centralLog_eq_shifted ht (n + 1) i).symm

theorem centralMax_eq_transform
    (L : ℕ) [NeZero L] (t : ℝ) (hL : 3 ≤ L) :
    centralMax L t =
      maxTransformAbs (signedSectorWeight L t) := by
  rw [centralMax,
    maxTransformAbs_signedSectorWeight_eq t hL]
  rfl

theorem centralMax_pos
    {t : ℝ} (ht : |t| ≤ 1 / 8)
    (L : ℕ) [NeZero L] :
    0 < centralMax L t := by
  rw [centralMax]
  exact lt_max_of_lt_left
    (abs_pos.mpr (centralCoefficient_ne_zero ht L 0))

theorem log_centralMax_div_eq
    {t : ℝ} (ht : |t| ≤ 1 / 8)
    (L : ℕ) [NeZero L] :
    Real.log (centralMax L t) / (L : ℝ) ^ 2 =
      max (Real.log |centralCoefficient L 0 t| / (L : ℝ) ^ 2)
        (max (Real.log |centralCoefficient L 1 t| / (L : ℝ) ^ 2)
          (max
            (Real.log |centralCoefficient L 2 t| / (L : ℝ) ^ 2)
            (Real.log |centralCoefficient L 3 t| / (L : ℝ) ^ 2))) := by
  have h0 : 0 < |centralCoefficient L 0 t| :=
    abs_pos.mpr (centralCoefficient_ne_zero ht L 0)
  have h1 : 0 < |centralCoefficient L 1 t| :=
    abs_pos.mpr (centralCoefficient_ne_zero ht L 1)
  have h2 : 0 < |centralCoefficient L 2 t| :=
    abs_pos.mpr (centralCoefficient_ne_zero ht L 2)
  have h3 : 0 < |centralCoefficient L 3 t| :=
    abs_pos.mpr (centralCoefficient_ne_zero ht L 3)
  rw [centralMax, log_max_of_pos h0
    (lt_max_of_lt_right (lt_max_of_lt_right h3)),
    log_max_of_pos h1 (lt_max_of_lt_right h3),
    log_max_of_pos h2 h3]
  have hL : 0 ≤ (L : ℝ) ^ 2 := sq_nonneg _
  rw [← max_div_div_right hL, ← max_div_div_right hL,
    ← max_div_div_right hL]

theorem tendsto_log_centralMax
    {t : ℝ} (ht : |t| ≤ 1 / 8) :
    Tendsto
      (fun n : ℕ =>
        Real.log (centralMax (n + 1) t) /
          ((n + 1 : ℕ) : ℝ) ^ 2)
      atTop (𝓝 (integralLogSymbol t / 2)) := by
  have hmax := (tendsto_centralLog ht 0).max
    ((tendsto_centralLog ht 1).max
      ((tendsto_centralLog ht 2).max
        (tendsto_centralLog ht 3)))
  simp only [max_self] at hmax
  apply hmax.congr'
  exact Filter.Eventually.of_forall fun n =>
    (log_centralMax_div_eq ht (n + 1)).symm

theorem central_sandwich
    (L : ℕ) [NeZero L] {t : ℝ}
    (ht0 : 0 ≤ t) (hL : 3 ≤ L) :
    centralMax L t ≤ evenSubgraphPolynomial L t ∧
      evenSubgraphPolynomial L t ≤ 4 * centralMax L t := by
  have hlower :=
    maxTransformAbs_le_sum_abs (signedSectorWeight L t)
  have hupper :=
    sum_abs_sector_le_four_mul_max (signedSectorWeight L t)
  rw [sum_abs_signedSectorWeight ht0,
    ← centralMax_eq_transform L t hL] at hlower hupper
  exact ⟨hlower, hupper⟩

theorem correction_sub_centralMaxLog_bounds
    {t : ℝ} (ht0 : 0 ≤ t) (ht : |t| ≤ 1 / 8)
    (L : ℕ) [NeZero L] (hL : 3 ≤ L) :
    0 ≤ Real.log (evenSubgraphPolynomial L t) / (L : ℝ) ^ 2 -
        Real.log (centralMax L t) / (L : ℝ) ^ 2 ∧
      Real.log (evenSubgraphPolynomial L t) / (L : ℝ) ^ 2 -
          Real.log (centralMax L t) / (L : ℝ) ^ 2 ≤
        Real.log 4 / (L : ℝ) ^ 2 := by
  have hsandwich := central_sandwich L ht0 hL
  have hMpos := centralMax_pos ht L
  have hEpos := evenSubgraphPolynomial_pos L ht0
  have hlogLower :
      Real.log (centralMax L t) ≤
        Real.log (evenSubgraphPolynomial L t) :=
    Real.log_le_log hMpos hsandwich.1
  have hlogUpper :
      Real.log (evenSubgraphPolynomial L t) ≤
        Real.log 4 + Real.log (centralMax L t) := by
    calc
      _ ≤ Real.log (4 * centralMax L t) :=
        Real.log_le_log hEpos hsandwich.2
      _ = _ := Real.log_mul (by norm_num) hMpos.ne'
  have hLcast : 0 < (L : ℝ) := by
    exact_mod_cast NeZero.pos L
  have hLsq : 0 < (L : ℝ) ^ 2 :=
    sq_pos_of_pos hLcast
  constructor
  · rw [← sub_div]
    exact div_nonneg (sub_nonneg.mpr hlogLower) hLsq.le
  · rw [← sub_div]
    apply (div_le_div_iff_of_pos_right hLsq).2
    linarith

theorem tendsto_evenSubgraph_correction
    {t : ℝ} (ht0 : 0 ≤ t) (ht : |t| ≤ 1 / 8) :
    Tendsto
      (fun n : ℕ =>
        Real.log (evenSubgraphPolynomial (n + 1) t) /
          ((n + 1 : ℕ) : ℝ) ^ 2)
      atTop (𝓝 (integralLogSymbol t / 2)) := by
  let d : ℕ → ℝ := fun n =>
    if 2 ≤ n then
      Real.log (evenSubgraphPolynomial (n + 1) t) /
          ((n + 1 : ℕ) : ℝ) ^ 2 -
        Real.log (centralMax (n + 1) t) /
          ((n + 1 : ℕ) : ℝ) ^ 2
    else 0
  have hbound (n : ℕ) :
      0 ≤ d n ∧
        d n ≤ Real.log 4 / ((n + 1 : ℕ) : ℝ) ^ 2 := by
    by_cases hn : 2 ≤ n
    · simpa [d, hn] using
        correction_sub_centralMaxLog_bounds
          ht0 ht (n + 1) (by omega)
    · simp only [d, if_neg hn, le_refl, true_and]
      exact div_nonneg (Real.log_nonneg (by norm_num)) (sq_nonneg _)
  have hzero : Tendsto d atTop (𝓝 0) := by
    apply squeeze_zero
      (fun n => (hbound n).1) (fun n => (hbound n).2)
    have hinv :
        Tendsto
          (fun n : ℕ =>
            (1 : ℝ) / (((n + 1 : ℕ) : ℝ) ^ 2))
          atTop (𝓝 0) := by
      have hbase :
          Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ))
            atTop atTop :=
        (tendsto_add_atTop_iff_nat 1).2
          tendsto_natCast_atTop_atTop
      have hpow :
          Tendsto (fun n : ℕ =>
            (((n + 1 : ℕ) : ℝ) ^ 2)) atTop atTop := by
        simpa only [pow_two] using
          hbase.atTop_mul_atTop₀ hbase
      simpa only [one_div, Function.comp_def] using
        tendsto_inv_atTop_zero.comp hpow
    simpa only [div_eq_mul_inv, mul_zero, one_mul] using
      (tendsto_const_nhds (x := Real.log 4)).mul hinv
  have hadd := hzero.add (tendsto_log_centralMax ht)
  have heq :
      (fun n =>
        d n + Real.log (centralMax (n + 1) t) /
          ((n + 1 : ℕ) : ℝ) ^ 2) =ᶠ[atTop]
      (fun n =>
        Real.log (evenSubgraphPolynomial (n + 1) t) /
          ((n + 1 : ℕ) : ℝ) ^ 2) := by
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
    simp [d, hn]
  simpa only [zero_add] using hadd.congr' heq

theorem thermodynamicFreeEnergy_eq_onsagerPressure
    {β : ℝ} (hβ : 0 ≤ β)
    (ht : |Real.tanh β| ≤ 1 / 8) :
    ThermodynamicLimit.thermodynamicFreeEnergy β =
      onsagerPressure β := by
  exact
    thermodynamicFreeEnergy_eq_onsagerPressure_of_correction_limit
      hβ ht
      (tendsto_evenSubgraph_correction
        (by
          rw [Real.tanh_eq_sinh_div_cosh]
          exact div_nonneg
            (Real.sinh_nonneg_iff.mpr hβ)
            (Real.cosh_pos β).le)
        ht)

theorem phaseTransition :
    ∃ (F : ℝ → ℝ) (βc : ℝ),
      0 < βc ∧
        (∀ β : ℝ,
          Tendsto (fun n : ℕ =>
            LeanEval.Analysis.IsingPhaseTransition.finiteIsingFreeEnergySeq n β)
            atTop (𝓝 (F β))) ∧
        ¬ AnalyticAt ℝ F βc := by
  have hcurve : Tendsto betaCurve atBot (𝓝 0) := by
    have harsinh :
        Tendsto (fun x : ℝ => Real.arsinh (Real.exp x))
          atBot (𝓝 0) := by
      simpa only [Real.arsinh_zero, Function.comp_def] using
        Real.continuous_arsinh.continuousAt.tendsto.comp
          Real.tendsto_exp_atBot
    change Tendsto
      (fun x : ℝ => Real.arsinh (Real.exp x) / 2)
      atBot (𝓝 0)
    simpa only [zero_div] using harsinh.div_const 2
  have htanhCurve :
      Tendsto (fun x : ℝ => Real.tanh (betaCurve x))
        atBot (𝓝 0) := by
    simpa only [Real.tanh_zero, Function.comp_def] using
      continuous_tanh.continuousAt.tendsto.comp hcurve
  have hsmall : ∀ᶠ x : ℝ in atBot,
      Real.tanh (betaCurve x) ∈
        Metric.ball 0 (1 / 8 : ℝ) :=
    htanhCurve.eventually
      (Metric.ball_mem_nhds 0 (by norm_num : (0 : ℝ) < 1 / 8))
  have hnegative : ∀ᶠ x : ℝ in atBot, x < 0 :=
    eventually_lt_atBot 0
  obtain ⟨x₀, hx₀Small, hx₀Neg⟩ :=
    (hsmall.and hnegative).exists
  have hsmallNhd : ∀ᶠ x : ℝ in 𝓝 x₀,
      |Real.tanh (betaCurve x)| ≤ 1 / 8 := by
    have hcontinuous : ContinuousAt
        (fun x : ℝ => Real.tanh (betaCurve x)) x₀ :=
      continuous_tanh.continuousAt.comp
        (analyticAt_betaCurve x₀).continuousAt
    have hopen : Metric.ball (0 : ℝ) (1 / 8) ∈
        𝓝 (Real.tanh (betaCurve x₀)) :=
      Metric.isOpen_ball.mem_nhds hx₀Small
    filter_upwards [hcontinuous.tendsto.eventually hopen] with x hx
    exact le_of_lt (by simpa [Real.dist_eq] using hx)
  apply AnalyticContinuation.phaseTransition_of_thermodynamic_local_eq
  refine ⟨x₀, hx₀Neg, ?_⟩
  filter_upwards [hsmallNhd] with x hx
  exact thermodynamicFreeEnergy_eq_onsagerPressure
    (betaCurve_pos x).le hx

end Submission.TerminalLimit
