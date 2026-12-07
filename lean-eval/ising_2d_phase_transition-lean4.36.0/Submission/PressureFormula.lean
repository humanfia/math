import Submission.SymbolIntegral
import Submission.AnalyticContinuation

open Filter
open scoped Topology

namespace Submission.PressureFormula

open Helpers OnsagerFormula OnsagerSeries SymbolIntegral

theorem ellipticModulus_tanh (β : ℝ) :
    ellipticModulus (Real.tanh β) =
      2 * Real.sinh (2 * β) / (Real.sinh (2 * β) ^ 2 + 1) := by
  have hc : Real.cosh β ≠ 0 := (Real.cosh_pos β).ne'
  have hfund : Real.cosh β ^ 2 - Real.sinh β ^ 2 = 1 :=
    Real.cosh_sq_sub_sinh_sq β
  have hsum : Real.cosh β ^ 2 + Real.sinh β ^ 2 ≠ 0 := by positivity
  have hsub : 1 - (Real.sinh β / Real.cosh β) ^ 2 =
      1 / Real.cosh β ^ 2 := by
    field_simp
    nlinarith
  have hadd : 1 + (Real.sinh β / Real.cosh β) ^ 2 =
      (Real.cosh β ^ 2 + Real.sinh β ^ 2) / Real.cosh β ^ 2 := by
    field_simp
  have hden : (2 * Real.sinh β * Real.cosh β) ^ 2 + 1 =
      (Real.cosh β ^ 2 + Real.sinh β ^ 2) ^ 2 := by
    nlinarith [sq_nonneg (Real.cosh β ^ 2 - Real.sinh β ^ 2)]
  rw [ellipticModulus, Real.tanh_eq_sinh_div_cosh, hsub, hadd,
    Real.sinh_two_mul, hden]
  field_simp
  ring

theorem ellipticModulus_tanh_sq (β : ℝ) :
    ellipticModulus (Real.tanh β) ^ 2 = 1 - selfDualCoord β ^ 2 := by
  rw [ellipticModulus_tanh, selfDualCoord]
  have hden : Real.sinh (2 * β) ^ 2 + 1 ≠ 0 := by positivity
  field_simp
  ring

theorem regularPart_tanh (β : ℝ) :
    Real.log 2 + 2 * Real.log (Real.cosh β) +
        Real.log (1 + Real.tanh β ^ 2) =
      Real.log (2 * Real.cosh (2 * β)) := by
  have hc : Real.cosh β ≠ 0 := (Real.cosh_pos β).ne'
  have hsum : 1 + Real.tanh β ^ 2 ≠ 0 := by positivity
  have hdouble : Real.cosh β ^ 2 * (1 + Real.tanh β ^ 2) =
      Real.cosh (2 * β) := by
    rw [Real.tanh_eq_sinh_div_cosh, Real.cosh_two_mul]
    field_simp
  calc
    Real.log 2 + 2 * Real.log (Real.cosh β) +
          Real.log (1 + Real.tanh β ^ 2) =
        Real.log 2 + Real.log (Real.cosh β ^ 2) +
          Real.log (1 + Real.tanh β ^ 2) := by
      rw [Real.log_pow]
      norm_num
    _ = Real.log 2 +
        Real.log (Real.cosh β ^ 2 * (1 + Real.tanh β ^ 2)) := by
      rw [Real.log_mul (pow_ne_zero 2 hc) hsum]
      ring
    _ = Real.log 2 + Real.log (Real.cosh (2 * β)) := by rw [hdouble]
    _ = Real.log (2 * Real.cosh (2 * β)) := by
      rw [Real.log_mul (by norm_num) (Real.cosh_pos (2 * β)).ne']

theorem regular_add_integral_eq_onsagerPressure
    {β : ℝ} (ht : |Real.tanh β| ≤ 1 / 8) :
    Real.log 2 + 2 * Real.log (Real.cosh β) +
        SymbolLimit.integralLogSymbol (Real.tanh β) / 2 =
      onsagerPressure β := by
  rw [integralLogSymbol_eq_criticalSeries ht (ellipticModulus_tanh_sq β)]
  rw [onsagerPressure]
  linarith [regularPart_tanh β]

theorem thermodynamicFreeEnergy_eq_onsagerPressure_of_correction_limit
    {β : ℝ} (hβ : 0 ≤ β) (ht : |Real.tanh β| ≤ 1 / 8)
    (hcorr : Tendsto
      (fun n : ℕ =>
        Real.log (evenSubgraphPolynomial (n + 1) (Real.tanh β)) /
          ((n + 1 : ℕ) : ℝ) ^ 2)
      atTop (𝓝 (SymbolLimit.integralLogSymbol (Real.tanh β) / 2))) :
    ThermodynamicLimit.thermodynamicFreeEnergy β = onsagerPressure β := by
  have hfinite : (fun n : ℕ =>
      LeanEval.Analysis.IsingPhaseTransition.finiteIsingFreeEnergySeq n β) =
      fun n : ℕ => Real.log 2 + 2 * Real.log (Real.cosh β) +
        Real.log (evenSubgraphPolynomial (n + 1) (Real.tanh β)) /
          ((n + 1 : ℕ) : ℝ) ^ 2 := by
    funext n
    simpa [LeanEval.Analysis.IsingPhaseTransition.finiteIsingFreeEnergySeq] using
      finiteIsingFreeEnergy_eq_evenSubgraphs (n + 1) hβ
  have htarget : Tendsto
      (fun n : ℕ => Real.log 2 + 2 * Real.log (Real.cosh β) +
        Real.log (evenSubgraphPolynomial (n + 1) (Real.tanh β)) /
          ((n + 1 : ℕ) : ℝ) ^ 2)
      atTop (𝓝 (Real.log 2 + 2 * Real.log (Real.cosh β) +
        SymbolLimit.integralLogSymbol (Real.tanh β) / 2)) := by
    simpa only [add_assoc] using
      (tendsto_const_nhds.add (tendsto_const_nhds.add hcorr))
  have hselected := ThermodynamicLimit.tendsto_thermodynamicFreeEnergy β
  rw [hfinite] at hselected
  rw [← regular_add_integral_eq_onsagerPressure ht]
  exact tendsto_nhds_unique hselected htarget

end Submission.PressureFormula
