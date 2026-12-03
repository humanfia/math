import Submission.Obl.br3_directional_bv_transverse_curve_traces.Traces.Grid
import Submission.Obl.br3_directional_bv_transverse_curve_traces.Traces.Telescope

/-!
# Almost every slice of a field with an order-zero `τ`-bound has bounded variation

Written by session x0380 (o104 branch x0380) for o126.
-/

noncomputable section

namespace Submission.Obl.br3_directional_bv_transverse_curve_traces.Traces

open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal

/-- The bump of outer radius `δ / (n + 1)` and inner radius half of it. -/
private def slice_bump {δ : ℝ} (hδ : 0 < δ) (n : ℕ) : ContDiffBump (0 : ℝ) where
  rIn := δ / (n + 1) / 2
  rOut := δ / (n + 1)
  rIn_pos := by positivity
  rIn_lt_rOut := half_lt_self (by positivity)

private lemma slice_bump_rOut {δ : ℝ} (hδ : 0 < δ) (n : ℕ) :
    (slice_bump hδ n).rOut = δ / (n + 1) := rfl

private lemma slice_bump_rIn {δ : ℝ} (hδ : 0 < δ) (n : ℕ) :
    (slice_bump hδ n).rIn = δ / (n + 1) / 2 := rfl

private lemma slice_bump_rOut_le {δ : ℝ} (hδ : 0 < δ) (n : ℕ) :
    (slice_bump hδ n).rOut ≤ δ := by
  rw [slice_bump_rOut]
  exact div_le_self hδ.le (by linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)])

/-- `sliceMollify` along a slice is a convolution. -/
private lemma slice_mollify_eq_conv (φ : ContDiffBump (0 : ℝ)) (F : ℝ × ℝ → ℝ) (t : ℝ) :
    (fun τ => sliceMollify φ F (t, τ)) =
      convolution (φ.normed volume) (fun s => F (t, s)) (ContinuousLinearMap.lsmul ℝ ℝ) volume := by
  funext τ
  rw [convolution_lsmul_swap]
  rfl

private lemma slice_locallyIntegrable {F : ℝ × ℝ → ℝ} (hF : Measurable F) {C : ℝ}
    (hC : ∀ p, |F p| ≤ C) (t : ℝ) : LocallyIntegrable (fun s => F (t, s)) volume := by
  refine (locallyIntegrable_const C).mono
    (hF.comp measurable_prodMk_left).aestronglyMeasurable ?_
  filter_upwards with s
  simp only [Real.norm_eq_abs]
  exact (hC _).trans (le_abs_self C)

private lemma slice_continuous {F : ℝ × ℝ → ℝ} (hF : Measurable F) {C : ℝ}
    (hC : ∀ p, |F p| ≤ C) (φ : ContDiffBump (0 : ℝ)) (t : ℝ) :
    Continuous (fun τ => sliceMollify φ F (t, τ)) := by
  rw [slice_mollify_eq_conv]
  exact φ.hasCompactSupport_normed.continuous_convolution_left _ φ.continuous_normed
    (slice_locallyIntegrable hF hC t)

private lemma slice_measurable {F : ℝ × ℝ → ℝ} (hF : Measurable F)
    (φ : ContDiffBump (0 : ℝ)) (τ : ℝ) :
    Measurable (fun t => sliceMollify φ F (t, τ)) := by
  have h : StronglyMeasurable (fun p : ℝ × ℝ => φ.normed volume (τ - p.2) * F p) :=
    ((φ.continuous_normed.measurable.comp (measurable_const.sub measurable_snd)).mul
      hF).stronglyMeasurable
  exact (h.integral_prod_right' (ν := volume)).measurable

private lemma slice_abs_le {F : ℝ × ℝ → ℝ} {C : ℝ}
    (hC : ∀ p, |F p| ≤ C) (φ : ContDiffBump (0 : ℝ)) (p : ℝ × ℝ) :
    |sliceMollify φ F p| ≤ C := by
  have hint : Integrable (fun s => φ.normed volume (p.2 - s) * C) volume :=
    (φ.integrable_normed.comp_sub_left p.2).mul_const C
  calc |sliceMollify φ F p| = ‖∫ s, φ.normed volume (p.2 - s) * F (p.1, s)‖ := rfl
    _ ≤ ∫ s, φ.normed volume (p.2 - s) * C := by
        apply norm_integral_le_of_norm_le hint
        filter_upwards with s
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (φ.nonneg_normed _)]
        exact mul_le_mul_of_nonneg_left (hC _) (φ.nonneg_normed _)
    _ = C := by
        rw [integral_mul_const,
          integral_sub_left_eq_self (fun s => φ.normed volume s) volume p.2,
          φ.integral_normed, one_mul]

private lemma slice_gridSum_nonneg (g : ℝ → ℝ) (α β : ℝ) (N : ℕ) : 0 ≤ gridSum g α β N :=
  Finset.sum_nonneg (fun _ _ => abs_nonneg _)

private lemma slice_gridSum_measurable {F : ℝ × ℝ → ℝ} (hF : Measurable F)
    (φ : ContDiffBump (0 : ℝ)) (α β : ℝ) (N : ℕ) :
    Measurable (fun t => gridSum (fun τ => sliceMollify φ F (t, τ)) α β N) := by
  unfold gridSum
  exact Finset.measurable_sum _ (fun k _ =>
    ((slice_measurable hF φ _).sub (slice_measurable hF φ _)).abs)

private lemma slice_gridSum_le {F : ℝ × ℝ → ℝ} {C : ℝ}
    (hC : ∀ p, |F p| ≤ C) (φ : ContDiffBump (0 : ℝ)) (t α β : ℝ) (N : ℕ) :
    gridSum (fun τ => sliceMollify φ F (t, τ)) α β N ≤ 2 ^ N * (2 * C) := by
  unfold gridSum
  calc _ ≤ ∑ k ∈ Finset.range (2 ^ N), 2 * C := by
          apply Finset.sum_le_sum
          intro k _
          refine (abs_sub _ _).trans ?_
          linarith [slice_abs_le hC φ (t, α + (k + 1) * (β - α) / 2 ^ N),
            slice_abs_le hC φ (t, α + k * (β - α) / 2 ^ N)]
    _ = 2 ^ N * (2 * C) := by simp

private lemma slice_lintegral_gridSum_le {F : ℝ × ℝ → ℝ} (hF : Measurable F) {C : ℝ}
    (hC : ∀ p, |F p| ≤ C) {t₁ t₂ τ₁ τ₂ M δ : ℝ} (hM : RectBound F t₁ t₂ τ₁ τ₂ M)
    (φ : ContDiffBump (0 : ℝ)) (hφ : φ.rOut ≤ δ) (hαβ : τ₁ + δ ≤ τ₂ - δ) (N : ℕ) :
    ∫⁻ t in Ioo t₁ t₂,
        ENNReal.ofReal (gridSum (fun τ => sliceMollify φ F (t, τ)) (τ₁ + δ) (τ₂ - δ) N)
      ≤ ENNReal.ofReal M := by
  have hmeas := slice_gridSum_measurable hF φ (τ₁ + δ) (τ₂ - δ) N
  have hint : Integrable (fun t => gridSum (fun τ => sliceMollify φ F (t, τ)) (τ₁ + δ) (τ₂ - δ) N)
      (volume.restrict (Ioo t₁ t₂)) := by
    refine Measure.integrableOn_of_bounded (M := 2 ^ N * (2 * C)) ?_
      hmeas.aestronglyMeasurable ?_
    · simp [Real.volume_Ioo]
    · filter_upwards with t
      rw [Real.norm_eq_abs, abs_of_nonneg (slice_gridSum_nonneg _ _ _ _)]
      exact slice_gridSum_le hC φ t _ _ N
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (Eventually.of_forall (fun t => slice_gridSum_nonneg _ _ _ _))]
  apply ENNReal.ofReal_le_ofReal
  have h2 : (0:ℝ) < 2 ^ N := by positivity
  let τs : ℕ → ℝ := fun k => (τ₁ + δ) + k * ((τ₂ - δ) - (τ₁ + δ)) / 2 ^ N
  have hmono : Monotone τs := by
    intro a b hab
    have hab' : (a:ℝ) ≤ b := by exact_mod_cast hab
    have : (0:ℝ) ≤ (τ₂ - δ) - (τ₁ + δ) := by linarith
    simp only [τs]
    gcongr
  have h0 : τ₁ + δ ≤ τs 0 := by simp [τs]
  have hm : τs (2 ^ N) ≤ τ₂ - δ := by
    simp only [τs]
    push_cast
    rw [mul_div_cancel_left₀ _ h2.ne']
    linarith
  have hEq : (fun t => gridSum (fun τ => sliceMollify φ F (t, τ)) (τ₁ + δ) (τ₂ - δ) N) =
      fun t => ∑ k ∈ Finset.range (2 ^ N),
        |sliceMollify φ F (t, τs (k + 1)) - sliceMollify φ F (t, τs k)| := by
    funext t
    simp only [gridSum, τs, Nat.cast_add, Nat.cast_one]
  rw [hEq]
  exact integral_partition_sum_le hF hC hM φ hφ τs hmono h0 hm

/-- The supremum of the dyadic grid sums of the mollified slice at `t`. -/
private def slice_V (F : ℝ × ℝ → ℝ) (φ : ContDiffBump (0 : ℝ)) (α β t : ℝ) : ℝ≥0∞ :=
  ⨆ N, ENNReal.ofReal (gridSum (fun τ => sliceMollify φ F (t, τ)) α β N)

private lemma slice_V_measurable {F : ℝ × ℝ → ℝ} (hF : Measurable F)
    (φ : ContDiffBump (0 : ℝ)) (α β : ℝ) : Measurable (fun t => slice_V F φ α β t) :=
  Measurable.iSup (fun N => (slice_gridSum_measurable hF φ α β N).ennreal_ofReal)

private lemma slice_lintegral_V_le {F : ℝ × ℝ → ℝ} (hF : Measurable F) {C : ℝ}
    (hC : ∀ p, |F p| ≤ C) {t₁ t₂ τ₁ τ₂ M δ : ℝ} (hM : RectBound F t₁ t₂ τ₁ τ₂ M)
    (φ : ContDiffBump (0 : ℝ)) (hφ : φ.rOut ≤ δ) (hαβ : τ₁ + δ ≤ τ₂ - δ) :
    ∫⁻ t in Ioo t₁ t₂, slice_V F φ (τ₁ + δ) (τ₂ - δ) t ≤ ENNReal.ofReal M := by
  unfold slice_V
  rw [lintegral_iSup
    (fun N => (slice_gridSum_measurable hF φ _ _ N).ennreal_ofReal)
    (fun N N' hNN' t => ENNReal.ofReal_le_ofReal (gridSum_mono _ _ _ hNN'))]
  exact iSup_le (fun N => slice_lintegral_gridSum_le hF hC hM φ hφ hαβ N)

private lemma slice_ae_tendsto {F : ℝ × ℝ → ℝ} (hF : Measurable F) {C : ℝ}
    (hC : ∀ p, |F p| ≤ C) {δ : ℝ} (hδ : 0 < δ) (t : ℝ) :
    ∀ᵐ τ ∂volume,
      Tendsto (fun n => sliceMollify (slice_bump hδ n) F (t, τ)) atTop (𝓝 (F (t, τ))) := by
  have hφ : Tendsto (fun n => (slice_bump hδ n).rOut) atTop (𝓝 0) := by
    simp only [slice_bump_rOut]
    exact tendsto_const_nhds.div_atTop
      (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have h'φ : ∀ᶠ n in atTop, (slice_bump hδ n).rOut ≤ 2 * (slice_bump hδ n).rIn :=
    Eventually.of_forall (fun n => by simp only [slice_bump_rOut, slice_bump_rIn]; linarith)
  have := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable (μ := volume) hφ h'φ
    (slice_locallyIntegrable hF hC t)
  filter_upwards [this] with τ hτ
  refine hτ.congr (fun n => ?_)
  exact (congrFun (slice_mollify_eq_conv (slice_bump hδ n) F t) τ).symm

theorem ae_slice_bv {F : ℝ × ℝ → ℝ} (hF : Measurable F) {C : ℝ} (hC : ∀ p, |F p| ≤ C)
    {t₁ t₂ τ₁ τ₂ M δ : ℝ} (hδ : 0 < δ) (hM : RectBound F t₁ t₂ τ₁ τ₂ M) :
    ∀ᵐ t ∂(volume.restrict (Ioo t₁ t₂)), ∃ S ⊆ Icc (τ₁ + δ) (τ₂ - δ),
      volume (Icc (τ₁ + δ) (τ₂ - δ) \ S) = 0 ∧ eVariationOn (fun τ => F (t, τ)) S ≠ ∞ := by
  rcases lt_or_ge (τ₂ - δ) (τ₁ + δ) with hlt | hαβ
  · filter_upwards with t
    refine ⟨∅, empty_subset _, ?_, ?_⟩
    · simp [Icc_eq_empty_of_lt hlt]
    · simp
  -- Fatou's lemma for the grid suprema of the mollified slices
  have hfatou : ∫⁻ t in Ioo t₁ t₂,
      liminf (fun n => slice_V F (slice_bump hδ n) (τ₁ + δ) (τ₂ - δ) t) atTop
        ≤ ENNReal.ofReal M := by
    calc _ ≤ liminf (fun n => ∫⁻ t in Ioo t₁ t₂,
          slice_V F (slice_bump hδ n) (τ₁ + δ) (τ₂ - δ) t) atTop :=
          lintegral_liminf_le (fun n => slice_V_measurable hF (slice_bump hδ n) _ _)
      _ ≤ ENNReal.ofReal M := liminf_le_of_frequently_le' (Frequently.of_forall (fun n =>
          slice_lintegral_V_le hF hC hM (slice_bump hδ n) (slice_bump_rOut_le hδ n) hαβ))
  have hae : ∀ᵐ t ∂(volume.restrict (Ioo t₁ t₂)),
      liminf (fun n => slice_V F (slice_bump hδ n) (τ₁ + δ) (τ₂ - δ) t) atTop < ∞ :=
    ae_lt_top (Measurable.liminf (fun n => slice_V_measurable hF (slice_bump hδ n) _ _))
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hfatou)
  filter_upwards [hae] with t ht
  refine ⟨Icc (τ₁ + δ) (τ₂ - δ) ∩ {τ | Tendsto (fun n => sliceMollify (slice_bump hδ n) F (t, τ))
    atTop (𝓝 (F (t, τ)))}, inter_subset_left, ?_, ?_⟩
  · have h5 := slice_ae_tendsto hF hC hδ t
    rw [ae_iff] at h5
    exact measure_mono_null (fun τ hτ h => hτ.2 ⟨hτ.1, h⟩) h5
  · apply ne_top_of_le_ne_top ht.ne
    apply le_of_forall_lt_imp_le_of_dense
    intro v hv
    have hev := eVariationOn.lowerSemicontinuous_aux
      (F := fun n τ => sliceMollify (slice_bump hδ n) F (t, τ)) (fun τ hτ => hτ.2) hv
    refine le_liminf_of_le (by isBoundedDefault) ?_
    filter_upwards [hev] with n hn
    calc v ≤ eVariationOn (fun τ => sliceMollify (slice_bump hδ n) F (t, τ))
          (Icc (τ₁ + δ) (τ₂ - δ) ∩ {τ | Tendsto (fun n => sliceMollify (slice_bump hδ n) F (t, τ))
            atTop (𝓝 (F (t, τ)))}) := hn.le
      _ ≤ eVariationOn (fun τ => sliceMollify (slice_bump hδ n) F (t, τ))
          (Icc (τ₁ + δ) (τ₂ - δ)) := eVariationOn.mono _ inter_subset_left
      _ ≤ slice_V F (slice_bump hδ n) (τ₁ + δ) (τ₂ - δ) t :=
          eVariationOn_le_iSup_gridSum hαβ (slice_continuous hF hC (slice_bump hδ n) t).continuousOn

end Submission.Obl.br3_directional_bv_transverse_curve_traces.Traces
