import Submission.ShiftedSymbolLimit
import Submission.PressureFormula

open Filter
open scoped BigOperators Pointwise Topology

namespace Submission.KacWardLimit

open Helpers ShiftedSymbolLimit SymbolLimit TorusSectors

theorem continuous_tanh : Continuous Real.tanh := by
  rw [show Real.tanh = fun x : ℝ => Real.sinh x / Real.cosh x by
    funext x
    exact Real.tanh_eq_sinh_div_cosh x]
  exact Real.continuous_sinh.div Real.continuous_cosh fun x =>
    (Real.cosh_pos x).ne'

noncomputable def sectorShiftX : Fin 4 → ℝ
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 1 / 2
  | ⟨2, _⟩ => 0
  | ⟨3, _⟩ => 1 / 2

noncomputable def sectorShiftY : Fin 4 → ℝ
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 0
  | ⟨2, _⟩ => 1 / 2
  | ⟨3, _⟩ => 1 / 2

noncomputable def frequencyProduct
    (L : ℕ) [NeZero L] (a b t : ℝ) : ℝ := by
  letI : Fintype ↑(unitBox ∩ (L : ℝ)⁻¹ • integerLattice) :=
    (latticePoints_finite L).fintype
  exact ∏ p : ↑(unitBox ∩ (L : ℝ)⁻¹ • integerLattice),
    squareSymbol t (p.1 0 + a / L) (p.1 1 + b / L)

theorem frequencyProduct_pos
    (L : ℕ) [NeZero L] (a b : ℝ) {t : ℝ} (ht : |t| ≤ 1 / 8) :
    0 < frequencyProduct L a b t := by
  classical
  letI : Fintype ↑(unitBox ∩ (L : ℝ)⁻¹ • integerLattice) :=
    (latticePoints_finite L).fintype
  rw [frequencyProduct]
  apply Finset.prod_pos
  intro p _
  exact squareSymbol_pos_of_abs_le_eighth ht

theorem log_frequencyProduct_div
    (L : ℕ) [NeZero L] (a b : ℝ) {t : ℝ} (ht : |t| ≤ 1 / 8) :
    Real.log (frequencyProduct L a b t) / (L : ℝ) ^ 2 =
      shiftedLatticeLogSymbol L a b t := by
  classical
  letI : Fintype ↑(unitBox ∩ (L : ℝ)⁻¹ • integerLattice) :=
    (latticePoints_finite L).fintype
  rw [frequencyProduct, Real.log_prod]
  · rw [shiftedLatticeLogSymbol, tsum_fintype]
  · intro p _
    exact (squareSymbol_pos_of_abs_le_eighth ht).ne'

/-- The finite algebraic identity required from the Kac--Ward calculation. -/
def KacWardSquareIdentity (t : ℝ) : Prop :=
  ∀ (L : ℕ) [NeZero L], 3 ≤ L → ∀ i : Fin 4,
      torusSignedPolynomial L t i ^ 2 =
        frequencyProduct L (sectorShiftX i) (sectorShiftY i) t

theorem torusSignedPolynomial_ne_zero
    {t : ℝ} (ht : |t| ≤ 1 / 8) (hKW : KacWardSquareIdentity t)
    (L : ℕ) [NeZero L] (hL : 3 ≤ L) (i : Fin 4) :
    torusSignedPolynomial L t i ≠ 0 := by
  intro hzero
  have hsq := hKW L hL i
  rw [hzero] at hsq
  norm_num at hsq
  exact (frequencyProduct_pos L (sectorShiftX i) (sectorShiftY i) ht).ne' hsq.symm

theorem sectorLog_eq_shifted
    {t : ℝ} (ht : |t| ≤ 1 / 8) (hKW : KacWardSquareIdentity t)
    (L : ℕ) [NeZero L] (hL : 3 ≤ L) (i : Fin 4) :
    Real.log |torusSignedPolynomial L t i| / (L : ℝ) ^ 2 =
      shiftedLatticeLogSymbol L (sectorShiftX i) (sectorShiftY i) t / 2 := by
  have hsq := hKW L hL i
  have habsSq : |torusSignedPolynomial L t i| ^ 2 =
      frequencyProduct L (sectorShiftX i) (sectorShiftY i) t := by
    rw [sq_abs]
    exact hsq
  calc
    Real.log |torusSignedPolynomial L t i| / (L : ℝ) ^ 2 =
        (Real.log (|torusSignedPolynomial L t i| ^ 2) / (L : ℝ) ^ 2) / 2 := by
      rw [Real.log_pow]
      norm_num
      ring
    _ = (Real.log (frequencyProduct L (sectorShiftX i) (sectorShiftY i) t) /
          (L : ℝ) ^ 2) / 2 := by rw [habsSq]
    _ = shiftedLatticeLogSymbol L (sectorShiftX i) (sectorShiftY i) t / 2 := by
      rw [log_frequencyProduct_div L _ _ ht]

theorem tendsto_sectorLog
    {t : ℝ} (ht : |t| ≤ 1 / 8) (hKW : KacWardSquareIdentity t)
    (i : Fin 4) :
    Tendsto
      (fun n : ℕ =>
        Real.log |torusSignedPolynomial (n + 1) t i| / ((n + 1 : ℕ) : ℝ) ^ 2)
      atTop (𝓝 (integralLogSymbol t / 2)) := by
  have hshift : Tendsto
      (fun n : ℕ => shiftedLatticeLogSymbol (n + 1)
        (sectorShiftX i) (sectorShiftY i) t)
      atTop (𝓝 (integralLogSymbol t)) :=
    (tendsto_add_atTop_iff_nat 1).2
      (tendsto_shiftedLatticeLogSymbol (sectorShiftX i) (sectorShiftY i) ht)
  have hhalf := hshift.div_const 2
  apply hhalf.congr'
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
  exact (sectorLog_eq_shifted ht hKW (n + 1) (by omega) i).symm

theorem log_max_of_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Real.log (max a b) = max (Real.log a) (Real.log b) := by
  rcases le_total a b with hab | hba
  · rw [max_eq_right hab, max_eq_right (Real.log_le_log ha hab)]
  · rw [max_eq_left hba, max_eq_left (Real.log_le_log hb hba)]

theorem maxTorusSignedAbs_eq (L : ℕ) [NeZero L] (t : ℝ) :
    maxTorusSignedAbs L t =
      max |torusSignedPolynomial L t 0|
        (max |torusSignedPolynomial L t 1|
          (max |torusSignedPolynomial L t 2|
            |torusSignedPolynomial L t 3|)) := rfl

theorem log_maxTorusSignedAbs_div_eq
    {t : ℝ} (ht : |t| ≤ 1 / 8) (hKW : KacWardSquareIdentity t)
    (L : ℕ) [NeZero L] (hL : 3 ≤ L) :
    Real.log (maxTorusSignedAbs L t) / (L : ℝ) ^ 2 =
      max (Real.log |torusSignedPolynomial L t 0| / (L : ℝ) ^ 2)
        (max (Real.log |torusSignedPolynomial L t 1| / (L : ℝ) ^ 2)
          (max (Real.log |torusSignedPolynomial L t 2| / (L : ℝ) ^ 2)
            (Real.log |torusSignedPolynomial L t 3| / (L : ℝ) ^ 2))) := by
  have h0 : 0 < |torusSignedPolynomial L t 0| :=
    abs_pos.mpr (torusSignedPolynomial_ne_zero ht hKW L hL 0)
  have h1 : 0 < |torusSignedPolynomial L t 1| :=
    abs_pos.mpr (torusSignedPolynomial_ne_zero ht hKW L hL 1)
  have h2 : 0 < |torusSignedPolynomial L t 2| :=
    abs_pos.mpr (torusSignedPolynomial_ne_zero ht hKW L hL 2)
  have h3 : 0 < |torusSignedPolynomial L t 3| :=
    abs_pos.mpr (torusSignedPolynomial_ne_zero ht hKW L hL 3)
  rw [maxTorusSignedAbs_eq, log_max_of_pos h0
    (lt_max_of_lt_right (lt_max_of_lt_right h3)),
    log_max_of_pos h1 (lt_max_of_lt_right h3), log_max_of_pos h2 h3]
  have hL : 0 ≤ (L : ℝ) ^ 2 := sq_nonneg _
  rw [← max_div_div_right hL, ← max_div_div_right hL,
    ← max_div_div_right hL]

theorem tendsto_log_maxTorusSignedAbs
    {t : ℝ} (ht : |t| ≤ 1 / 8) (hKW : KacWardSquareIdentity t) :
    Tendsto
      (fun n : ℕ =>
        Real.log (maxTorusSignedAbs (n + 1) t) / ((n + 1 : ℕ) : ℝ) ^ 2)
      atTop (𝓝 (integralLogSymbol t / 2)) := by
  have hmax := (tendsto_sectorLog ht hKW 0).max
    ((tendsto_sectorLog ht hKW 1).max
      ((tendsto_sectorLog ht hKW 2).max (tendsto_sectorLog ht hKW 3)))
  simp only [max_self] at hmax
  apply hmax.congr'
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
  exact (log_maxTorusSignedAbs_div_eq ht hKW (n + 1) (by omega)).symm

theorem correction_sub_maxLog_bounds
    {t : ℝ} (ht0 : 0 ≤ t) (ht : |t| ≤ 1 / 8)
    (hKW : KacWardSquareIdentity t) (L : ℕ) [NeZero L] (hL : 3 ≤ L) :
    0 ≤ Real.log (evenSubgraphPolynomial L t) / (L : ℝ) ^ 2 -
        Real.log (maxTorusSignedAbs L t) / (L : ℝ) ^ 2 ∧
      Real.log (evenSubgraphPolynomial L t) / (L : ℝ) ^ 2 -
          Real.log (maxTorusSignedAbs L t) / (L : ℝ) ^ 2 ≤
        Real.log 2 / (L : ℝ) ^ 2 := by
  have hsandwich := max_signed_sandwich L ht0
  have hMpos : 0 < maxTorusSignedAbs L t := by
    rw [maxTorusSignedAbs_eq]
    exact lt_max_of_lt_left
      (abs_pos.mpr (torusSignedPolynomial_ne_zero ht hKW L hL 0))
  have hEpos := evenSubgraphPolynomial_pos L ht0
  have hlogLower : Real.log (maxTorusSignedAbs L t) ≤
      Real.log (evenSubgraphPolynomial L t) :=
    Real.log_le_log hMpos hsandwich.1
  have hlogUpper : Real.log (evenSubgraphPolynomial L t) ≤
      Real.log 2 + Real.log (maxTorusSignedAbs L t) := by
    calc
      _ ≤ Real.log (2 * maxTorusSignedAbs L t) :=
        Real.log_le_log hEpos hsandwich.2
      _ = _ := Real.log_mul (by norm_num) hMpos.ne'
  have hLcast : 0 < (L : ℝ) := by exact_mod_cast NeZero.pos L
  have hL : 0 < (L : ℝ) ^ 2 := sq_pos_of_pos hLcast
  constructor
  · rw [← sub_div]
    exact div_nonneg (sub_nonneg.mpr hlogLower) hL.le
  · rw [← sub_div]
    apply (div_le_div_iff_of_pos_right hL).2
    linarith

theorem tendsto_evenSubgraph_correction
    {t : ℝ} (ht0 : 0 ≤ t) (ht : |t| ≤ 1 / 8)
    (hKW : KacWardSquareIdentity t) :
    Tendsto
      (fun n : ℕ => Real.log (evenSubgraphPolynomial (n + 1) t) /
        ((n + 1 : ℕ) : ℝ) ^ 2)
      atTop (𝓝 (integralLogSymbol t / 2)) := by
  let d : ℕ → ℝ := fun n =>
    if 2 ≤ n then
      Real.log (evenSubgraphPolynomial (n + 1) t) / ((n + 1 : ℕ) : ℝ) ^ 2 -
        Real.log (maxTorusSignedAbs (n + 1) t) / ((n + 1 : ℕ) : ℝ) ^ 2
    else 0
  have hbound (n : ℕ) : 0 ≤ d n ∧
      d n ≤ Real.log 2 / ((n + 1 : ℕ) : ℝ) ^ 2 := by
    by_cases hn : 2 ≤ n
    · simpa [d, hn] using
        correction_sub_maxLog_bounds ht0 ht hKW (n + 1) (by omega)
    · simp only [d, if_neg hn, le_refl, true_and]
      exact div_nonneg (Real.log_nonneg (by norm_num)) (sq_nonneg _)
  have hzero : Tendsto d atTop (𝓝 0) := by
    apply squeeze_zero (fun n => (hbound n).1) (fun n => (hbound n).2)
    have hinv : Tendsto (fun n : ℕ => (1 : ℝ) / (((n + 1 : ℕ) : ℝ) ^ 2))
        atTop (𝓝 0) := by
      have hbase : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ)) atTop atTop := by
        exact (tendsto_add_atTop_iff_nat 1).2 tendsto_natCast_atTop_atTop
      have hpow : Tendsto (fun n : ℕ => (((n + 1 : ℕ) : ℝ) ^ 2))
          atTop atTop := by
        simpa only [pow_two] using hbase.atTop_mul_atTop₀ hbase
      simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hpow
    simpa only [div_eq_mul_inv, mul_zero, one_mul] using
      (tendsto_const_nhds (x := Real.log 2)).mul hinv
  have hadd := hzero.add (tendsto_log_maxTorusSignedAbs ht hKW)
  have heq :
      (fun n => d n + Real.log (maxTorusSignedAbs (n + 1) t) /
        ((n + 1 : ℕ) : ℝ) ^ 2) =ᶠ[atTop]
      (fun n => Real.log (evenSubgraphPolynomial (n + 1) t) /
        ((n + 1 : ℕ) : ℝ) ^ 2) := by
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
    simp [d, hn]
  simpa only [zero_add] using hadd.congr' heq

theorem thermodynamicFreeEnergy_eq_onsagerPressure
    {β : ℝ} (hβ : 0 ≤ β) (ht : |Real.tanh β| ≤ 1 / 8)
    (hKW : KacWardSquareIdentity (Real.tanh β)) :
    ThermodynamicLimit.thermodynamicFreeEnergy β =
      OnsagerFormula.onsagerPressure β := by
  exact PressureFormula.thermodynamicFreeEnergy_eq_onsagerPressure_of_correction_limit
    hβ ht (tendsto_evenSubgraph_correction
      (by
        rw [Real.tanh_eq_sinh_div_cosh]
        exact div_nonneg (Real.sinh_nonneg_iff.mpr hβ) (Real.cosh_pos β).le)
      ht hKW)

theorem phaseTransition_of_kacWard
    (hKW : ∀ t : ℝ, |t| ≤ 1 / 8 → KacWardSquareIdentity t) :
    ∃ (F : ℝ → ℝ) (βc : ℝ),
      0 < βc ∧
        (∀ β : ℝ,
          Tendsto (fun n : ℕ =>
            LeanEval.Analysis.IsingPhaseTransition.finiteIsingFreeEnergySeq n β)
            atTop (𝓝 (F β))) ∧
        ¬ AnalyticAt ℝ F βc := by
  have hcurve : Tendsto OnsagerFormula.betaCurve atBot (𝓝 0) := by
    have harsinh : Tendsto (fun x : ℝ => Real.arsinh (Real.exp x)) atBot (𝓝 0) := by
      simpa only [Real.arsinh_zero, Function.comp_def] using
        Real.continuous_arsinh.continuousAt.tendsto.comp Real.tendsto_exp_atBot
    change Tendsto (fun x : ℝ => Real.arsinh (Real.exp x) / 2) atBot (𝓝 0)
    simpa only [zero_div] using harsinh.div_const 2
  have htanhCurve : Tendsto
      (fun x : ℝ => Real.tanh (OnsagerFormula.betaCurve x)) atBot (𝓝 0) := by
    simpa only [Real.tanh_zero, Function.comp_def] using
      continuous_tanh.continuousAt.tendsto.comp hcurve
  have hsmall : ∀ᶠ x : ℝ in atBot,
      Real.tanh (OnsagerFormula.betaCurve x) ∈ Metric.ball 0 (1 / 8 : ℝ) :=
    htanhCurve.eventually (Metric.ball_mem_nhds 0 (by norm_num : (0 : ℝ) < 1 / 8))
  have hnegative : ∀ᶠ x : ℝ in atBot, x < 0 := eventually_lt_atBot 0
  obtain ⟨x₀, hx₀Small, hx₀Neg⟩ := (hsmall.and hnegative).exists
  have hsmallNhd : ∀ᶠ x : ℝ in 𝓝 x₀,
      |Real.tanh (OnsagerFormula.betaCurve x)| ≤ 1 / 8 := by
    have hcontinuous : ContinuousAt
        (fun x : ℝ => Real.tanh (OnsagerFormula.betaCurve x)) x₀ :=
      continuous_tanh.continuousAt.comp
        (OnsagerFormula.analyticAt_betaCurve x₀).continuousAt
    have hopen : Metric.ball (0 : ℝ) (1 / 8) ∈
        𝓝 (Real.tanh (OnsagerFormula.betaCurve x₀)) :=
      Metric.isOpen_ball.mem_nhds hx₀Small
    filter_upwards [hcontinuous.tendsto.eventually hopen] with x hx
    exact (le_of_lt (by simpa [Real.dist_eq] using hx))
  apply AnalyticContinuation.phaseTransition_of_thermodynamic_local_eq
  refine ⟨x₀, hx₀Neg, ?_⟩
  filter_upwards [hsmallNhd] with x hx
  exact thermodynamicFreeEnergy_eq_onsagerPressure
    (OnsagerFormula.betaCurve_pos x).le hx (hKW _ hx)

end Submission.KacWardLimit
