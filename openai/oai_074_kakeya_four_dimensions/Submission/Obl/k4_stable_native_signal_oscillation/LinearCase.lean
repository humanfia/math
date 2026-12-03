import Submission.Obl.k4_stable_native_signal_oscillation.LinearAlgebra
import Submission.Obl.k4_stable_native_signal_oscillation.PolynomialControl
import Submission.Obl.k4_stable_native_signal_oscillation.WitnessVolume

namespace Submission.Obl.k4_stable_native_signal_oscillation
open MvPolynomial MeasureTheory Set Metric
open Submission.Obl.k4_quadratic_atlas_normalization

lemma linear_baseSlope_value (P : MvPolynomial (Fin 4) ℝ) (hP : P.totalDegree ≤ 2)
    (hc : curvature P 3 = 0) (p : NativePoint) :
    baseValue (baseSlope P) (nativeBase p) = value (pderiv 3 P) p := by
  have hh := eval_baseSlope P hP (fun i => nativeBase p i) (p 3)
  rw [snoc_nativeBase_self, hc, zero_mul, add_zero] at hh
  exact hh.symm

lemma linear_numerator_value (P S : MvPolynomial (Fin 4) ℝ)
    (hP : P.totalDegree ≤ 2) (hS : S.totalDegree ≤ 2)
    (hc : curvature P 3 = 0) (p : NativePoint) (hz : value P p = 0) :
    baseValue (linearSignalNumerator P S) (nativeBase p) =
      (baseValue (baseSlope P) (nativeBase p)) ^ 2 * value S p := by
  have hz' : eval (Fin.snoc (fun i => nativeBase p i) (p 3)) P = 0 := by
    rw [snoc_nativeBase_self]
    exact hz
  have hh := eval_linearSignalNumerator P S hP hS hc _ _ hz'
  rw [snoc_nativeBase_self] at hh
  exact hh

/-- On a bounded-density exact-root law with affine hidden equation, the native signal
is globally Lipschitz on its good set with a uniform reciprocal-polynomial constant. -/
lemma exists_linear_exact_signal_lipschitz :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ K : ℝ, 2 ≤ K →
      ∀ (P S : MvPolynomial (Fin 4) ℝ), P.totalDegree ≤ 2 → S.totalDegree ≤ 2 →
      curvature P 3 = 0 → ∀ μ : Measure NativePoint, IsProbabilityMeasure μ →
      μ.map nativeBase ≤ ENNReal.ofReal K • volume →
      ∀ G : Set NativePoint, (∀ᵐ p ∂μ, p ∈ G) →
      (∀ p ∈ G, ‖nativeBase p‖ ≤ K ∧ value P p = 0 ∧
        K⁻¹ ≤ |value (pderiv 3 P) p| ∧ |value (pderiv 3 P) p| ≤ K ∧ |value S p| ≤ K) →
      ∀ p ∈ G, ∀ q ∈ G,
        |value S p - value S q| ≤ K ^ C * ‖nativeBase p - nativeBase q‖ := by
  obtain ⟨N, hN, hcontrol⟩ := exists_polynomial_control 4 1
  refine ⟨N + 7, by omega, ?_⟩
  intro K hK P S hP hS hc μ hμ hd G hfull hgood
  letI : IsProbabilityMeasure μ := hμ
  have hK0 : 0 < K := by linarith
  let B := baseSlope P
  let R := linearSignalNumerator P S
  let T : Set BasePoint := {x | ‖x‖ ≤ K ∧ |baseValue B x| ≤ K ∧ |baseValue R x| ≤ K ^ 3}
  have hT : MeasurableSet T :=
    (measurableSet_le continuous_norm.measurable measurable_const).inter
      ((measurableSet_le (continuous_baseValue B).abs.measurable measurable_const).inter
        (measurableSet_le (continuous_baseValue R).abs.measurable measurable_const))
  have hsub : T ⊆ closedBall 0 K := by
    intro x hx
    simpa only [mem_closedBall, dist_zero_right] using hx.1
  have hTfull : ∀ᵐ p ∂μ, nativeBase p ∈ T := by
    filter_upwards [hfull] with p hp
    obtain ⟨hnorm, hz, hder0, hder1, hs⟩ := hgood p hp
    have hb : |baseValue B (nativeBase p)| ≤ K := by
      rw [linear_baseSlope_value P hP hc]
      exact hder1
    refine ⟨hnorm, hb, ?_⟩
    change |baseValue (linearSignalNumerator P S) (nativeBase p)| ≤ K ^ 3
    rw [linear_numerator_value P S hP hS hc p hz, abs_mul, abs_pow]
    calc
      _ ≤ K ^ 2 * K := mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hb 2) hs
        (abs_nonneg _) (sq_nonneg K)
      _ = K ^ 3 := by ring
  have hmass := witness_volume μ hK0 hd T hT hTfull
  have hbdeg : B.totalDegree ≤ 4 := (baseSlope_degree P hP).trans (by decide)
  have hrdeg : R.totalDegree ≤ 4 := linearSignalNumerator_degree P S hP hS
  have hbLip := (hcontrol K hK B hbdeg T K hK0.le hsub
    (by simpa only [pow_one] using hmass) (fun x hx => hx.2.1)).2
  have hrLip := (hcontrol K hK R hrdeg T (K ^ 3) (by positivity) hsub
    (by simpa only [pow_one] using hmass) (fun x hx => hx.2.2)).2
  intro p hp q hq
  obtain ⟨hpnorm, hpz, hpder0, hpder1, hps⟩ := hgood p hp
  obtain ⟨hqnorm, hqz, hqder0, hqder1, hqs⟩ := hgood q hq
  have hpB := linear_baseSlope_value P hP hc p
  have hqB := linear_baseSlope_value P hP hc q
  have hpair := linear_quotient_bound hK0 (norm_nonneg (nativeBase p - nativeBase q))
    (by positivity : 0 ≤ K ^ N * K)
    (linear_numerator_value P S hP hS hc p hpz)
    (linear_numerator_value P S hP hS hc q hqz)
    (by rw [hpB]; exact hpder0) (by rw [hpB]; exact hpder1)
    (by rw [hqB]; exact hqder1) hqs
    (hrLip (nativeBase p) (nativeBase q) (by linarith) (by linarith))
    (hbLip (nativeBase p) (nativeBase q) (by linarith) (by linarith))
  apply hpair.trans
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  calc
    K ^ 2 * (K ^ N * K ^ 3 + 2 * K ^ 2 * (K ^ N * K)) = 3 * K ^ (N + 5) := by
      rw [pow_add]
      ring
    _ ≤ K ^ 2 * K ^ (N + 5) := mul_le_mul_of_nonneg_right (by nlinarith : (3 : ℝ) ≤ K ^ 2)
      (by positivity)
    _ = K ^ (N + 7) := by
      rw [show N + 7 = (N + 5) + 2 by omega, pow_add]
      ring

end Submission.Obl.k4_stable_native_signal_oscillation
