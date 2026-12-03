import Submission.Obl.k4_stable_native_signal_oscillation.LinearCase

namespace Submission.Obl.k4_stable_native_signal_oscillation
open MvPolynomial MeasureTheory Set
open Submission.Obl.k4_quadratic_atlas_normalization

/-- The affine hidden case of the exact-root partition, with no exceptional mass. -/
lemma exists_linear_exact_partition :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ (K : ℝ) (P S : MvPolynomial (Fin 4) ℝ)
      (μ : Measure NativePoint), 2 ≤ K → P.totalDegree ≤ 2 → S.totalDegree ≤ 2 →
      curvature P 3 = 0 → IsProbabilityMeasure μ →
      μ.map nativeBase ≤ ENNReal.ofReal K • volume →
      (∀ᵐ p ∂μ, ‖nativeBase p‖ ≤ K ∧ value P p = 0 ∧
        K⁻¹ ≤ |value (pderiv 3 P) p| ∧ |value (pderiv 3 P) p| ≤ K ∧ |value S p| ≤ K) →
      ∃ E : Fin 1 → Set NativePoint,
        (1 : ℝ) ≤ K ^ C ∧ (∀ i, MeasurableSet (E i)) ∧
        (∀ i j, i ≠ j → Disjoint (E i) (E j)) ∧ μ (⋃ i, E i)ᶜ = 0 ∧
        ∀ i p, p ∈ E i → ∀ q, q ∈ E i →
          |value S p - value S q| ≤ K ^ C * ‖nativeBase p - nativeBase q‖ := by
  obtain ⟨C, hC, hLip⟩ := exists_linear_exact_signal_lipschitz
  refine ⟨C, hC, ?_⟩
  intro K P S μ hK hP hS hc hμ hd hae
  let G : Set NativePoint := {p | ‖nativeBase p‖ ≤ K ∧ value P p = 0 ∧
    K⁻¹ ≤ |value (pderiv 3 P) p| ∧ |value (pderiv 3 P) p| ≤ K ∧ |value S p| ≤ K}
  have hGm : MeasurableSet G :=
    (measurableSet_le measurable_nativeBase.norm measurable_const).inter
      ((measurableSet_eq_fun (continuous_value P).measurable measurable_const).inter
      ((measurableSet_le measurable_const (continuous_value (pderiv 3 P)).abs.measurable).inter
      ((measurableSet_le (continuous_value (pderiv 3 P)).abs.measurable measurable_const).inter
        (measurableSet_le (continuous_value S).abs.measurable measurable_const))))
  have hG : ∀ᵐ p ∂μ, p ∈ G := hae
  refine ⟨fun _ => G, one_le_pow₀ (by linarith), fun _ => hGm, ?_, ?_, ?_⟩
  · intro i j hij
    exact False.elim (hij (Subsingleton.elim i j))
  · rw [Set.iUnion_const]
    exact ae_iff.mp hG
  · intro i p hp q hq
    exact hLip K hK P S hP hS hc μ hμ hd G hG (fun _ hp => hp) p hp q hq

end Submission.Obl.k4_stable_native_signal_oscillation
