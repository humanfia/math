import Mathlib

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.unusedSectionVars false

namespace Submission.Obl.br3_plane_mixed_measures_of_smooth_traces

open Filter MeasureTheory Set Topology
open scoped CompactlySupported

/-- One common refinement of the sequence filter is used for every mixed entry and test. -/
noncomputable def traceUltrafilter : Ultrafilter ℕ := Ultrafilter.of atTop

lemma traceUltrafilter_le : (traceUltrafilter : Filter ℕ) ≤ atTop :=
  Ultrafilter.of_le atTop

/-- Every eventually bounded real sequence converges along the common ultrafilter. -/
lemma tendsto_traceUltrafilter {a : ℕ → ℝ}
    (ha : ∃ C : ℝ, ∀ᶠ l in atTop, |a l| ≤ C) :
    Tendsto a traceUltrafilter (𝓝 (limUnder traceUltrafilter a)) := by
  obtain ⟨C, hC⟩ := ha
  have hmem : Icc (-C) C ∈ traceUltrafilter.map a := by
    change ∀ᶠ l in traceUltrafilter, a l ∈ Icc (-C) C
    exact (hC.mono (fun l hl => abs_le.mp hl)).filter_mono traceUltrafilter_le
  obtain ⟨x, _, hx⟩ := isCompact_Icc.ultrafilter_le_nhds' (traceUltrafilter.map a) hmem
  exact tendsto_nhds_limUnder ⟨x, hx⟩

variable {X : Type*} [TopologicalSpace X]

/-- The common limit preserves positivity and linearity. -/
noncomputable def limitPositiveLinearMap
    (L : ℕ → C_c(X, ℝ) →ₚ[ℝ] ℝ)
    (hL : ∀ φ, ∃ C : ℝ, ∀ᶠ l in atTop, |L l φ| ≤ C) :
    C_c(X, ℝ) →ₚ[ℝ] ℝ where
  toFun φ := limUnder traceUltrafilter (fun l => L l φ)
  map_add' φ ψ := by
    apply tendsto_nhds_unique (tendsto_traceUltrafilter (hL (φ + ψ)))
    simpa only [map_add] using
      (tendsto_traceUltrafilter (hL φ)).add (tendsto_traceUltrafilter (hL ψ))
  map_smul' c φ := by
    apply tendsto_nhds_unique (tendsto_traceUltrafilter (hL (c • φ)))
    simpa only [map_smul, RingHom.id_apply] using
      (tendsto_traceUltrafilter (hL φ)).const_smul c
  monotone' φ ψ hφψ := by
    apply le_of_tendsto_of_tendsto (tendsto_traceUltrafilter (hL φ))
      (tendsto_traceUltrafilter (hL ψ))
    exact Eventually.of_forall (fun l => (L l).monotone hφψ)

lemma tendsto_limitPositiveLinearMap
    (L : ℕ → C_c(X, ℝ) →ₚ[ℝ] ℝ)
    (hL : ∀ φ, ∃ C : ℝ, ∀ᶠ l in atTop, |L l φ| ≤ C) (φ : C_c(X, ℝ)) :
    Tendsto (fun l => L l φ) traceUltrafilter (𝓝 (limitPositiveLinearMap L hL φ)) :=
  tendsto_traceUltrafilter (hL φ)

variable [T2Space X] [LocallyCompactSpace X] [MeasurableSpace X] [BorelSpace X]

/-- Riesz--Markov represents all common limits by a positive locally finite measure. -/
lemma exists_measure_limit
    (L : ℕ → C_c(X, ℝ) →ₚ[ℝ] ℝ)
    (hL : ∀ φ, ∃ C : ℝ, ∀ᶠ l in atTop, |L l φ| ≤ C) :
    ∃ μ : Measure X, IsFiniteMeasureOnCompacts μ ∧
      ∀ φ : C_c(X, ℝ), Tendsto (fun l => L l φ) traceUltrafilter (𝓝 (∫ x, φ x ∂μ)) := by
  refine ⟨RealRMK.rieszMeasure (limitPositiveLinearMap L hL), inferInstance, ?_⟩
  intro φ
  rw [RealRMK.integral_rieszMeasure]
  exact tendsto_limitPositiveLinearMap L hL φ

end Submission.Obl.br3_plane_mixed_measures_of_smooth_traces

namespace Submission.Obl.br3_plane_mixed_measures_of_smooth_traces

open Filter MeasureTheory Set Topology
open scoped CompactlySupported

variable {X : Type*} [TopologicalSpace X] [T2Space X] [MeasurableSpace X]
  [BorelSpace X] {μ : Measure X} [IsFiniteMeasureOnCompacts μ]

lemma integrable_test_density {a : X → ℝ} (ha : Continuous a) (φ : C_c(X, ℝ)) :
    Integrable (fun x => φ x * a x) μ :=
  (φ.continuous.mul ha).integrable_of_hasCompactSupport φ.hasCompactSupport.mul_right

/-- A continuous nonnegative density defines a positive functional on compact tests. -/
noncomputable def densityPositiveLinearMap (μ : Measure X) [IsFiniteMeasureOnCompacts μ]
    (a : X → ℝ) (ha : Continuous a) (hpos : ∀ x, 0 ≤ a x) : C_c(X, ℝ) →ₚ[ℝ] ℝ where
  toFun φ := ∫ x, φ x * a x ∂μ
  map_add' φ ψ := by
    simp only [CompactlySupportedContinuousMap.add_apply, add_mul]
    exact integral_add (integrable_test_density ha φ) (integrable_test_density ha ψ)
  map_smul' c φ := by
    simp only [CompactlySupportedContinuousMap.smul_apply, smul_eq_mul,
      RingHom.id_apply, mul_assoc]
    exact integral_const_mul _ _
  monotone' φ ψ hφψ :=
    integral_mono (integrable_test_density ha φ) (integrable_test_density ha ψ)
      (fun x => mul_le_mul_of_nonneg_right (hφψ x) (hpos x))

lemma densityPositiveLinearMap_bound (a : ℕ → X → ℝ)
    (ha : ∀ l, Continuous (a l)) (hpos : ∀ l x, 0 ≤ a l x)
    (hmass : ∀ K : Set X, IsCompact K →
      ∃ C : ℝ, ∀ᶠ l in atTop, (∫ x in K, a l x ∂μ) ≤ C)
    (φ : C_c(X, ℝ)) :
    ∃ C : ℝ, ∀ᶠ l in atTop,
      |densityPositiveLinearMap μ (a l) (ha l) (hpos l) φ| ≤ C := by
  let B : ℝ := ‖φ.toBoundedContinuousFunction‖
  obtain ⟨C, hC⟩ := hmass (tsupport φ) φ.hasCompactSupport
  refine ⟨B * C, hC.mono (fun l hl => ?_)⟩
  have hi := integrable_test_density (μ := μ) (ha l) φ
  have hia : IntegrableOn (a l) (tsupport φ) μ :=
    (ha l).continuousOn.integrableOn_compact φ.hasCompactSupport
  change |∫ x, φ x * a l x ∂μ| ≤ B * C
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
    (s := tsupport φ) (fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport hx, zero_mul])]
  calc
    _ ≤ ∫ x in tsupport φ, |φ x * a l x| ∂μ := by
      simpa only [Real.norm_eq_abs] using
        norm_integral_le_integral_norm (fun x => φ x * a l x)
    _ ≤ ∫ x in tsupport φ, B * a l x ∂μ := by
      apply integral_mono (by simpa only [IntegrableOn, Real.norm_eq_abs] using hi.norm.integrableOn (s := tsupport φ))
        (hia.const_mul B)
      intro x
      change |φ x * a l x| ≤ B * a l x
      rw [abs_mul, abs_of_nonneg (hpos l x)]
      exact mul_le_mul_of_nonneg_right
        (by simpa only [B, CompactlySupportedContinuousMap.toBoundedContinuousFunction_apply, Real.norm_eq_abs] using φ.toBoundedContinuousFunction.norm_coe_le_norm x)
        (hpos l x)
    _ = B * ∫ x in tsupport φ, a l x ∂μ := integral_const_mul _ _
    _ ≤ B * C := mul_le_mul_of_nonneg_left hl (norm_nonneg _)

/-- Locally bounded masses suffice to represent the common weak limits of positive densities. -/
lemma exists_density_measure_limit [LocallyCompactSpace X]
    (a : ℕ → X → ℝ) (ha : ∀ l, Continuous (a l)) (hpos : ∀ l x, 0 ≤ a l x)
    (hmass : ∀ K : Set X, IsCompact K →
      ∃ C : ℝ, ∀ᶠ l in atTop, (∫ x in K, a l x ∂μ) ≤ C) :
    ∃ ν : Measure X, IsFiniteMeasureOnCompacts ν ∧ ∀ φ : C_c(X, ℝ),
      Tendsto (fun l => ∫ x, φ x * a l x ∂μ) traceUltrafilter (𝓝 (∫ x, φ x ∂ν)) := by
  exact exists_measure_limit
    (fun l => densityPositiveLinearMap μ (a l) (ha l) (hpos l))
    (densityPositiveLinearMap_bound a ha hpos hmass)

end Submission.Obl.br3_plane_mixed_measures_of_smooth_traces
