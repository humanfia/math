import Submission.Obl.k4_critical_derivative_evaluation_lists.ScalarWeightedCover

namespace Submission.Obl.k4_critical_derivative_evaluation_lists

open MeasureTheory Set
open scoped ENNReal
open Submission.Obl.k4_scalar_coefficient_clustering

noncomputable section

theorem normalized_measure_apply {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {W : ℝ} (hW : 0 < W) (E : Set Ω) :
    (ENNReal.ofReal W)⁻¹ • μ E = ENNReal.ofReal (μ.real E / W) := by
  rw [measureReal_def, ENNReal.ofReal_div_of_pos hW, ENNReal.ofReal_toReal (measure_ne_top μ E),
    div_eq_mul_inv, smul_eq_mul, mul_comm]

/-- Scalar clustering is applied after division by the unchanged group
reference W. Its omitted mass is restored to original units before summation. -/
theorem scalar_weighted_cover_with_reference (d c ε : ℝ)
    (hd : 0 ≤ d) (hd1 : d < 1) (hc : 0 < c) (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ η ≤ ε ∧ ∃ N₀ : ℝ, 2 ≤ N₀ ∧ ∀ N : ℝ, N₀ ≤ N →
      ∀ (α : Type) [MeasurableSpace α] (ν : Measure α) [IsFiniteMeasure ν]
        (μ : Measure (α × ℝ)) [IsFiniteMeasure μ]
        (a : α → Coeff) (D : Set (α × ℝ)) (F : Finset (ℤ × ℤ)) (W : ℝ),
      0 < W → Measurable a → MeasurableSet D → D ⊆ univ ×ˢ Icc (0 : ℝ) 1 → μ Dᶜ = 0 →
      μ ≤ ENNReal.ofReal (N ^ η) • (ν.prod volume) →
      (∀ l, ‖a l‖ ≤ N ^ η) → ν.real univ ≤ W * N ^ η → μ.real univ ≤ W * N ^ η →
      (F.card : ℝ) ≤ N ^ η * (N ^ (-c)) ^ (-1 - d) →
      (∀ l t, (l, t) ∈ D → (⌊t / N ^ (-c)⌋, ⌊quadratic (a l) t / N ^ (-c)⌋) ∈ F) →
      (∀ (b : Coeff) (r : ℝ), N ^ (-c) ≤ r → (∃ l, a l ∈ Metric.ball b r) →
        μ.real {p | |quadratic (a p.1) p.2 - quadratic b p.2| ≤ 3 * r} ≤ W * N ^ η * r ^ d) →
      ∃ C : Finset (Fin 3 → ℤ),
        (C.card : ℝ) ≤ N ^ (η + c * d + ε) ∧
        μ.real {p | coefficientCode (N ^ (-c)) (a p.1) ∉ C} ≤ W * N ^ (-η) := by
  obtain ⟨η₀, hη₀, N₀, hN₀, hcover⟩ := scalar_weighted_heavy_coefficient_cover d c ε hd hd1 hc hε
  let η := min η₀ ε
  have hη : 0 < η := lt_min hη₀ hε
  have hη₀le : η ≤ η₀ := min_le_left _ _
  have hηε : η ≤ ε := min_le_right _ _
  refine ⟨η, hη, hηε, N₀, hN₀, ?_⟩
  intro N hN α _ ν _ μ _ a D F W hW ha hD hunit hfull hdom hnorm hν hμ hcard hsupport hband
  have hNpos : 0 < N := by linarith [hN₀.trans hN]
  have hN1 : 1 ≤ N := by linarith [hN₀.trans hN]
  let w : ℝ≥0∞ := ENNReal.ofReal W
  have hw0 : w ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hW
  have hwt : w ≠ ⊤ := ENNReal.ofReal_ne_top
  let ν' : Measure α := w⁻¹ • ν
  let μ' : Measure (α × ℝ) := w⁻¹ • μ
  letI : IsFiniteMeasure ν' := ⟨by
    change w⁻¹ * ν univ < ⊤
    exact ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr (ENNReal.ofReal_pos.mpr hW)) (measure_lt_top ν univ)⟩
  letI : IsFiniteMeasure μ' := ⟨by
    change w⁻¹ * μ univ < ⊤
    exact ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr (ENNReal.ofReal_pos.mpr hW)) (measure_lt_top μ univ)⟩
  have hnormalized (m : Measure (α × ℝ)) [IsFiniteMeasure m] (E : Set (α × ℝ)) :
      (w⁻¹ • m).real E = m.real E / W := by
    change (w⁻¹ • m E).toReal = _
    rw [normalized_measure_apply m hW]
    exact ENNReal.toReal_ofReal (div_nonneg (measureReal_nonneg) hW.le)
  have hν' : ν' univ ≤ ENNReal.ofReal (N ^ η) := by
    change w⁻¹ • ν univ ≤ _
    rw [normalized_measure_apply ν hW]
    exact ENNReal.ofReal_le_ofReal ((div_le_iff₀ hW).mpr (by nlinarith only [hν]))
  have hdom' : μ' ≤ ENNReal.ofReal (N ^ η) • (ν'.prod volume) := by
    calc
      _ ≤ w⁻¹ • (ENNReal.ofReal (N ^ η) • (ν.prod volume)) := smul_le_smul_left _ hdom
      _ = _ := by rw [Measure.prod_smul_left]; exact smul_comm _ _ _
  have hband' : ∀ (b : Coeff) (r : ℝ), N ^ (-c) ≤ r → (∃ l, a l ∈ Metric.ball b r) →
      μ' {p | |quadratic (a p.1) p.2 - quadratic b p.2| ≤ 3 * r} ≤
        ENNReal.ofReal (N ^ η * r ^ d) := by
    intro b r hr hex
    change w⁻¹ • μ _ ≤ _
    rw [normalized_measure_apply μ hW]
    apply ENNReal.ofReal_le_ofReal
    apply (div_le_iff₀ hW).mpr
    nlinarith only [hband b r hr hex]
  have hpow : N ^ η ≤ N ^ η₀ := Real.rpow_le_rpow_of_exponent_le hN1 hη₀le
  have hdom₀ : μ' ≤ ENNReal.ofReal (N ^ η₀) • (ν'.prod volume) := by
    refine hdom'.trans (Measure.le_iff.mpr ?_)
    intro U hU
    simp only [Measure.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hpow) (zero_le : (0 : ℝ≥0∞) ≤ _)
  obtain ⟨C, _, hC, hbad⟩ := hcover N hN α ν' μ' a D F ha hD hunit
    (by change w⁻¹ • μ Dᶜ = 0; simp only [hfull, smul_zero]) hdom₀
    (fun l => (hnorm l).trans hpow) (hν'.trans (ENNReal.ofReal_le_ofReal hpow))
    (hcard.trans (mul_le_mul_of_nonneg_right hpow (by positivity))) hsupport (by
      intro b r hr hex
      exact (hband' b r hr hex).trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg
          ((Real.rpow_nonneg hNpos.le _).trans hr) _))))
  refine ⟨C, ?_, ?_⟩
  · have hμ' : μ'.real univ ≤ N ^ η := by
      rw [hnormalized]
      exact (div_le_iff₀ hW).mpr (by nlinarith only [hμ])
    calc
      _ ≤ N ^ η / N ^ (-c * d - ε) :=
        hC.trans (div_le_div_of_nonneg_right hμ' (Real.rpow_nonneg hNpos.le _))
      _ = _ := by rw [← Real.rpow_sub hNpos]; congr 1; ring
  · have hbad' := hbad.le.trans (ENNReal.ofReal_le_ofReal
      (Real.rpow_le_rpow_of_exponent_le hN1 (neg_le_neg hη₀le)))
    have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top hbad' 
    have hbadreal : μ'.real {p | coefficientCode (N ^ (-c)) (a p.1) ∉ C} ≤ N ^ (-η) := by
      simpa only [measureReal_def, ENNReal.toReal_ofReal (Real.rpow_nonneg hNpos.le _)] using hh
    rw [hnormalized] at hbadreal
    exact (div_le_iff₀ hW).mp hbadreal |>.trans_eq (mul_comm _ _)

end
end Submission.Obl.k4_critical_derivative_evaluation_lists
