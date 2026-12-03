import Submission.Obl.br3_directional_bv_transverse_curve_traces.Traces.OneDim
import Submission.Obl.br3_directional_bv_transverse_curve_traces.Traces.Slice
import Submission.Obl.br3_directional_bv_transverse_curve_traces.Traces.Cylinder

/-!
# Cylinder traces along the graph of a continuous function inside an open domain

Written by session x0380 (o104 branch x0380) for o126.
-/

noncomputable section

namespace Submission.Obl.br3_directional_bv_transverse_curve_traces.Traces

open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal

/-- On a rectangle with an order-zero bound, inside which the graph of `H` stays at distance
`δ` from the horizontal edges, almost every `t₀` has cylinder traces. -/
private theorem cover_box {F : ℝ × ℝ → ℝ} (hF : Measurable F) {C : ℝ}
    (hC : ∀ p, |F p| ≤ C) {H : ℝ → ℝ} (hH : Continuous H) {t₁ t₂ τ₁ τ₂ δ M : ℝ}
    (hδ : 0 < δ) (hM : RectBound F t₁ t₂ τ₁ τ₂ M)
    (hHbox : ∀ t ∈ Ioo t₁ t₂, H t ∈ Ioo (τ₁ + δ) (τ₂ - δ)) :
    ∀ᵐ t₀, t₀ ∈ Ioo t₁ t₂ → ∃ T₁ T₂,
      Tendsto (cylDevUp F H t₀ T₁) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (cylDevDown F H t₀ T₂) (𝓝[>] 0) (𝓝 0) := by
  have hslice : ∀ᵐ t ∂(volume.restrict (Ioo t₁ t₂)),
      (∃ ℓ, RightLim (fun τ => F (t, τ)) (H t) ℓ) ∧
        (∃ ℓ, LeftLim (fun τ => F (t, τ)) (H t) ℓ) := by
    filter_upwards [ae_slice_bv hF hC hδ hM, ae_restrict_mem measurableSet_Ioo]
      with t ⟨S, hS, hnull, hbv⟩ ht
    exact ⟨exists_rightLim_of_bv hS hnull hbv (hHbox t ht),
      exists_leftLim_of_bv hS hnull hbv (hHbox t ht)⟩
  exact (ae_restrict_iff' measurableSet_Ioo).1 (ae_cylinder_traces hF hC hH.measurable hslice)

/-- Around a point of the graph of `H` inside `Ω` there is a rational rectangle in `Ω` inside
which the graph stays at a rational distance `δ > 0` from the horizontal edges. -/
private theorem cover_exists_good {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {H : ℝ → ℝ}
    (hH : Continuous H) {t₀ : ℝ} (h : (t₀, H t₀) ∈ Ω) :
    ∃ t₁ t₂ τ₁ τ₂ δ : ℚ, (t₁ : ℝ) < t₂ ∧ (τ₁ : ℝ) < τ₂ ∧ (0 : ℝ) < δ ∧
      Icc (t₁ : ℝ) t₂ ×ˢ Icc (τ₁ : ℝ) τ₂ ⊆ Ω ∧
      (∀ t ∈ Ioo (t₁ : ℝ) t₂, H t ∈ Ioo ((τ₁ : ℝ) + δ) ((τ₂ : ℝ) - δ)) ∧
      t₀ ∈ Ioo (t₁ : ℝ) t₂ := by
  obtain ⟨ε', hε', hball⟩ := Metric.isOpen_iff.1 hΩ _ h
  set ε := ε' / 3 with hε_def
  have hε : 0 < ε := by positivity
  obtain ⟨η', hη', hcont⟩ := Metric.continuous_iff.1 hH t₀ (ε / 2) (by positivity)
  set η := min η' ε with hη_def
  have hη : 0 < η := lt_min hη' hε
  have hηη' : η ≤ η' := min_le_left _ _
  have hηε : η ≤ ε := min_le_right _ _
  obtain ⟨t₁, ht₁l, ht₁r⟩ := exists_rat_btwn (show t₀ - η < t₀ by linarith)
  obtain ⟨t₂, ht₂l, ht₂r⟩ := exists_rat_btwn (show t₀ < t₀ + η by linarith)
  obtain ⟨τ₁, hτ₁l, hτ₁r⟩ := exists_rat_btwn (show H t₀ - 2 * ε < H t₀ - ε by linarith)
  obtain ⟨τ₂, hτ₂l, hτ₂r⟩ := exists_rat_btwn (show H t₀ + ε < H t₀ + 2 * ε by linarith)
  obtain ⟨δ, hδl, hδr⟩ := exists_rat_btwn (show (0 : ℝ) < ε / 2 by positivity)
  refine ⟨t₁, t₂, τ₁, τ₂, δ, by linarith, by linarith, hδl, ?_, ?_, ⟨ht₁r, ht₂l⟩⟩
  · rintro ⟨a, b⟩ ⟨⟨ha₁, ha₂⟩, ⟨hb₁, hb₂⟩⟩
    apply hball
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, abs_lt, abs_lt]
    refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  · intro t ht
    have hd : dist t t₀ < η' := by
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [ht.1, ht.2]
    have h2 := hcont t hd
    rw [Real.dist_eq, abs_lt] at h2
    constructor <;> linarith [h2.1, h2.2]

theorem ae_cylinder_traces_of_open {F : ℝ × ℝ → ℝ} (hF : Measurable F) {C : ℝ}
    (hC : ∀ p, |F p| ≤ C) {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    (hRect : ∀ t₁ t₂ τ₁ τ₂ : ℝ, t₁ < t₂ → τ₁ < τ₂ → Icc t₁ t₂ ×ˢ Icc τ₁ τ₂ ⊆ Ω →
      ∃ M, RectBound F t₁ t₂ τ₁ τ₂ M)
    {H : ℝ → ℝ} (hH : Continuous H) :
    ∀ᵐ t₀, (t₀, H t₀) ∈ Ω → ∃ T₁ T₂,
      Tendsto (cylDevUp F H t₀ T₁) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (cylDevDown F H t₀ T₂) (𝓝[>] 0) (𝓝 0) := by
  -- for each rational tuple `(t₁, t₂, τ₁, τ₂, δ)` that is good, `cover_box` applies
  have key : ∀ q : ℚ × ℚ × ℚ × ℚ × ℚ, ∀ᵐ t₀,
      ((q.1 : ℝ) < q.2.1 ∧ (q.2.2.1 : ℝ) < q.2.2.2.1 ∧ (0 : ℝ) < q.2.2.2.2 ∧
        Icc (q.1 : ℝ) q.2.1 ×ˢ Icc (q.2.2.1 : ℝ) q.2.2.2.1 ⊆ Ω ∧
        ∀ t ∈ Ioo (q.1 : ℝ) q.2.1,
          H t ∈ Ioo ((q.2.2.1 : ℝ) + q.2.2.2.2) ((q.2.2.2.1 : ℝ) - q.2.2.2.2)) →
      t₀ ∈ Ioo (q.1 : ℝ) q.2.1 → ∃ T₁ T₂,
        Tendsto (cylDevUp F H t₀ T₁) (𝓝[>] 0) (𝓝 0) ∧
        Tendsto (cylDevDown F H t₀ T₂) (𝓝[>] 0) (𝓝 0) := by
    rintro ⟨t₁, t₂, τ₁, τ₂, δ⟩
    by_cases hg : (t₁ : ℝ) < t₂ ∧ (τ₁ : ℝ) < τ₂ ∧ (0 : ℝ) < δ ∧
        Icc (t₁ : ℝ) t₂ ×ˢ Icc (τ₁ : ℝ) τ₂ ⊆ Ω ∧
        ∀ t ∈ Ioo (t₁ : ℝ) t₂, H t ∈ Ioo ((τ₁ : ℝ) + δ) ((τ₂ : ℝ) - δ)
    · obtain ⟨h12, hτ, hδ, hsub, hHbox⟩ := hg
      obtain ⟨M, hM⟩ := hRect _ _ _ _ h12 hτ hsub
      filter_upwards [cover_box hF hC hH hδ hM hHbox] with t₀ ht₀ _ hmem using ht₀ hmem
    · exact Eventually.of_forall fun t₀ hg' => absurd hg' hg
  -- countably many null sets; every point of the graph in `Ω` lies in a good rational box
  filter_upwards [ae_all_iff.2 key] with t₀ ht₀ hΩt₀
  obtain ⟨t₁, t₂, τ₁, τ₂, δ, h12, hτ, hδ, hsub, hHbox, hmem⟩ := cover_exists_good hΩ hH hΩt₀
  exact ht₀ (t₁, t₂, τ₁, τ₂, δ) ⟨h12, hτ, hδ, hsub, hHbox⟩ hmem

end Submission.Obl.br3_directional_bv_transverse_curve_traces.Traces
