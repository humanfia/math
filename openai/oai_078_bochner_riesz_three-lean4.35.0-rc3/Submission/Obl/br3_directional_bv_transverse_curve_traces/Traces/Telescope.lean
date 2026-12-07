import Submission.Obl.br3_directional_bv_transverse_curve_traces.Traces.Defs

/-!
# Partition sums of slice mollifications are bounded by the order-zero constant

Written by session x0380 (o104 branch x0380) for o126.
-/

noncomputable section

namespace Submission.Obl.br3_directional_bv_transverse_curve_traces.Traces

open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal

/-- Mollification of the slices `τ ↦ F (t, τ)` by the normalized bump `φ`. -/
def sliceMollify (φ : ContDiffBump (0 : ℝ)) (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  ∫ s, φ.normed volume (p.2 - s) * F (p.1, s)

/-! ### Normalized bumps and convolutions on `ℝ` -/

/-- A normalized bump vanishes outside its outer radius. -/
private lemma tele_normed_eq_zero (φ : ContDiffBump (0 : ℝ)) {x : ℝ} (hx : φ.rOut ≤ |x|) :
    φ.normed volume x = 0 := by
  have : x ∉ Function.support (φ.normed volume) := by
    rw [φ.support_normed_eq]
    simpa [Metric.mem_ball, Real.dist_eq] using hx
  exact Function.notMem_support.1 this

private lemma tele_conv_apply (φ : ContDiffBump (0 : ℝ)) (g : ℝ → ℝ) (t : ℝ) :
    convolution (φ.normed volume) g (ContinuousLinearMap.lsmul ℝ ℝ) volume t =
      ∫ s, φ.normed volume (t - s) * g s := by
  rw [convolution_lsmul_swap]; rfl

private lemma tele_integral_normed_sub (φ : ContDiffBump (0 : ℝ)) (t : ℝ) :
    ∫ s, φ.normed volume (t - s) = 1 := by
  rw [integral_sub_left_eq_self (fun s => φ.normed volume s) volume t]
  exact φ.integral_normed

private lemma tele_conv_abs_le (φ : ContDiffBump (0 : ℝ)) {g : ℝ → ℝ} (hg : ∀ s, |g s| ≤ 1)
    (t : ℝ) : |∫ s, φ.normed volume (t - s) * g s| ≤ 1 := by
  have hint : Integrable (fun s => φ.normed volume (t - s)) volume :=
    φ.integrable_normed.comp_sub_left t
  calc |∫ s, φ.normed volume (t - s) * g s| = ‖∫ s, φ.normed volume (t - s) * g s‖ := rfl
    _ ≤ ∫ s, φ.normed volume (t - s) := by
        apply norm_integral_le_of_norm_le hint
        refine Eventually.of_forall fun s => ?_
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (φ.nonneg_normed _)]
        exact mul_le_of_le_one_right (φ.nonneg_normed _) (hg s)
    _ = 1 := tele_integral_normed_sub φ t

/-- The mollification at `t` only sees the values on the ball of radius `rOut` around `t`. -/
private lemma tele_conv_congr (φ : ContDiffBump (0 : ℝ)) {g h : ℝ → ℝ} {t : ℝ}
    (hgh : ∀ s, |t - s| < φ.rOut → g s = h s) :
    ∫ s, φ.normed volume (t - s) * g s = ∫ s, φ.normed volume (t - s) * h s := by
  congr 1; funext s
  by_cases hs : |t - s| < φ.rOut
  · rw [hgh s hs]
  · rw [tele_normed_eq_zero φ (not_lt.1 hs)]; simp

/-- Bounded measurable functions are a.e. limits of `C¹` functions with the same bound and
support in a given closed interval. -/
theorem exists_smooth_approx {χ : ℝ → ℝ} (hχ : Measurable χ) (hχ1 : ∀ t, |χ t| ≤ 1)
    (t₁ t₂ : ℝ) :
    ∃ ψ : ℕ → ℝ → ℝ, (∀ j, ContDiff ℝ 1 (ψ j)) ∧ (∀ j, tsupport (ψ j) ⊆ Icc t₁ t₂) ∧
      (∀ j t, |ψ j t| ≤ 1) ∧
      ∀ᵐ t ∂(volume.restrict (Ioo t₁ t₂)), Tendsto (fun j => ψ j t) atTop (𝓝 (χ t)) := by
  -- bumps of radius `r j = 1 / (j + 1)`, mollifying `χ` cut off `2 r j` inside `[t₁, t₂]`
  let r : ℕ → ℝ := fun j => 1 / ((j : ℝ) + 1)
  have hr : ∀ j, 0 < r j := fun j => by positivity
  let b : ℕ → ContDiffBump (0 : ℝ) := fun j =>
    ⟨r j / 2, r j, half_pos (hr j), half_lt_self (hr j)⟩
  have hbr : ∀ j, (b j).rOut = r j := fun j => rfl
  let g : ℕ → ℝ → ℝ := fun j => indicator (Icc (t₁ + 2 * r j) (t₂ - 2 * r j)) χ
  have hloc : LocallyIntegrable χ volume :=
    (locallyIntegrable_const (1 : ℝ)).mono hχ.aestronglyMeasurable
      (Eventually.of_forall fun t => by simpa using hχ1 t)
  have hg1 : ∀ j s, |g j s| ≤ 1 := by
    intro j s
    by_cases hs : s ∈ Icc (t₁ + 2 * r j) (t₂ - 2 * r j)
    · simp only [g, indicator_of_mem hs]; exact hχ1 s
    · simp only [g, indicator_of_notMem hs, abs_zero]; exact zero_le_one
  refine ⟨fun j => convolution ((b j).normed volume) (g j) (ContinuousLinearMap.lsmul ℝ ℝ)
    volume, ?_, ?_, ?_, ?_⟩
  · intro j
    exact (b j).hasCompactSupport_normed.contDiff_convolution_left _ (b j).contDiff_normed
      (hloc.indicator measurableSet_Icc)
  · intro j
    apply closure_minimal _ isClosed_Icc
    intro t ht
    by_contra hnot
    apply ht
    simp only
    rw [tele_conv_apply]
    have : ∀ s, (b j).normed volume (t - s) * g j s = 0 := by
      intro s
      by_cases hs : s ∈ Icc (t₁ + 2 * r j) (t₂ - 2 * r j)
      · rw [tele_normed_eq_zero (b j), zero_mul]
        rw [hbr]
        rcases hs with ⟨hs1, hs2⟩
        rw [mem_Icc, not_and_or, not_le, not_le] at hnot
        have := hr j
        rcases hnot with h | h
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith
      · simp only [g, indicator_of_notMem hs, mul_zero]
    simp [this]
  · intro j t
    simp only
    rw [tele_conv_apply]
    exact tele_conv_abs_le _ (hg1 j) t
  · have hr0 : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have hlim := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable (φ := b)
      (l := atTop) (K := 2) (μ := volume) hr0
      (Eventually.of_forall fun j => by simp only [b]; linarith) hloc
    filter_upwards [ae_restrict_of_ae hlim, ae_restrict_mem measurableSet_Ioo] with t ht hmem
    apply ht.congr'
    have hε : 0 < min (t - t₁) (t₂ - t) / 3 := by
      rcases hmem with ⟨h1, h2⟩
      have : 0 < min (t - t₁) (t₂ - t) := lt_min (by linarith) (by linarith)
      positivity
    filter_upwards [(tendsto_order.1 hr0).2 _ hε] with j hj
    rw [tele_conv_apply, tele_conv_apply]
    apply tele_conv_congr
    intro s hs
    rw [hbr] at hs
    have h1 := min_le_left (t - t₁) (t₂ - t)
    have h2 := min_le_right (t - t₁) (t₂ - t)
    have hs' := abs_lt.1 hs
    have hmem' : s ∈ Icc (t₁ + 2 * r j) (t₂ - 2 * r j) := by
      constructor <;> linarith [hs'.1, hs'.2]
    simp only [g, indicator_of_mem hmem']

/-! ### The smoothed indicators `Θ` of the partition intervals -/

/-- The primitive of the normalized bump. -/
private def tele_P (φ : ContDiffBump (0 : ℝ)) (x : ℝ) : ℝ :=
  ∫ y in (0 : ℝ)..x, φ.normed volume y

/-- The smoothed indicator of `[a, b]`: `P (s - a) - P (s - b)`. -/
private def tele_Θ (φ : ContDiffBump (0 : ℝ)) (a b s : ℝ) : ℝ :=
  tele_P φ (s - a) - tele_P φ (s - b)

private lemma tele_P_hasDerivAt (φ : ContDiffBump (0 : ℝ)) (x : ℝ) :
    HasDerivAt (tele_P φ) (φ.normed volume x) x :=
  (φ.continuous_normed.integral_hasStrictDerivAt 0 x).hasDerivAt

private lemma tele_Θ_hasDerivAt (φ : ContDiffBump (0 : ℝ)) (a b s : ℝ) :
    HasDerivAt (tele_Θ φ a b) (φ.normed volume (s - a) - φ.normed volume (s - b)) s :=
  ((tele_P_hasDerivAt φ (s - a)).comp_sub_const s a).sub
    ((tele_P_hasDerivAt φ (s - b)).comp_sub_const s b)

private lemma tele_Θ_deriv (φ : ContDiffBump (0 : ℝ)) (a b : ℝ) :
    deriv (tele_Θ φ a b) = fun s => φ.normed volume (s - a) - φ.normed volume (s - b) :=
  funext fun s => (tele_Θ_hasDerivAt φ a b s).deriv

private lemma tele_Θ_contDiff (φ : ContDiffBump (0 : ℝ)) (a b : ℝ) :
    ContDiff ℝ 1 (tele_Θ φ a b) := by
  rw [contDiff_one_iff_deriv, tele_Θ_deriv]
  refine ⟨fun s => (tele_Θ_hasDerivAt φ a b s).differentiableAt, ?_⟩
  exact (φ.continuous_normed.comp (continuous_id.sub continuous_const)).sub
    (φ.continuous_normed.comp (continuous_id.sub continuous_const))

private lemma tele_Θ_eq (φ : ContDiffBump (0 : ℝ)) (a b s : ℝ) :
    tele_Θ φ a b s = ∫ y in (s - b)..(s - a), φ.normed volume y :=
  intervalIntegral.integral_interval_sub_left (φ.continuous_normed.intervalIntegrable _ _)
    (φ.continuous_normed.intervalIntegrable _ _)

private lemma tele_Θ_nonneg (φ : ContDiffBump (0 : ℝ)) {a b : ℝ} (hab : a ≤ b) (s : ℝ) :
    0 ≤ tele_Θ φ a b s := by
  rw [tele_Θ_eq]
  exact intervalIntegral.integral_nonneg (by linarith) (fun u _ => φ.nonneg_normed u)

private lemma tele_Θ_le_one (φ : ContDiffBump (0 : ℝ)) {a b : ℝ} (hab : a ≤ b) (s : ℝ) :
    tele_Θ φ a b s ≤ 1 := by
  rw [tele_Θ_eq, intervalIntegral.integral_of_le (by linarith)]
  calc ∫ y in Ioc (s - b) (s - a), φ.normed volume y ≤ ∫ y, φ.normed volume y :=
        setIntegral_le_integral φ.integrable_normed
          (Eventually.of_forall fun y => φ.nonneg_normed y)
    _ = 1 := φ.integral_normed

private lemma tele_Θ_eq_zero (φ : ContDiffBump (0 : ℝ)) {a b s : ℝ} (hab : a ≤ b)
    (hs : s ≤ a - φ.rOut ∨ b + φ.rOut ≤ s) : tele_Θ φ a b s = 0 := by
  rw [tele_Θ_eq]
  have : EqOn (φ.normed volume) (fun _ => (0 : ℝ)) (uIcc (s - b) (s - a)) := by
    intro y hy
    rw [uIcc_of_le (by linarith)] at hy
    apply tele_normed_eq_zero
    rcases hy with ⟨hy1, hy2⟩
    rcases hs with h | h
    · rw [abs_of_neg (by linarith [φ.rOut_pos])]; linarith
    · rw [abs_of_pos (by linarith [φ.rOut_pos])]; linarith
  rw [intervalIntegral.integral_congr this, intervalIntegral.integral_zero]

private lemma tele_Θ_tsupport (φ : ContDiffBump (0 : ℝ)) {a b : ℝ} (hab : a ≤ b) :
    tsupport (tele_Θ φ a b) ⊆ Icc (a - φ.rOut) (b + φ.rOut) := by
  apply closure_minimal _ isClosed_Icc
  intro s hs
  by_contra h
  apply hs
  apply tele_Θ_eq_zero φ hab
  rw [mem_Icc, not_and_or, not_le, not_le] at h
  rcases h with h | h
  · exact Or.inl h.le
  · exact Or.inr h.le

/-- The `Θ`s of consecutive intervals telescope. -/
private lemma tele_Θ_sum (φ : ContDiffBump (0 : ℝ)) (τ : ℕ → ℝ) (m : ℕ) (s : ℝ) :
    ∑ k ∈ Finset.range m, tele_Θ φ (τ k) (τ (k + 1)) s = tele_Θ φ (τ 0) (τ m) s := by
  unfold tele_Θ
  exact Finset.sum_range_sub' (fun k => tele_P φ (s - τ k)) m

/-! ### The slice mollifications -/

private lemma tele_slice_integrable {F : ℝ × ℝ → ℝ} {C : ℝ} (hF : Measurable F)
    (hC : ∀ p, |F p| ≤ C) (φ : ContDiffBump (0 : ℝ)) (a t : ℝ) :
    Integrable (fun s => φ.normed volume (a - s) * F (t, s)) volume :=
  (φ.integrable_normed.comp_sub_left a).mul_bdd
    (hF.comp measurable_prodMk_left).aestronglyMeasurable
    (Eventually.of_forall fun s => by simpa [Real.norm_eq_abs] using hC (t, s))

private lemma tele_slice_measurable {F : ℝ × ℝ → ℝ} (hF : Measurable F)
    (φ : ContDiffBump (0 : ℝ)) (a : ℝ) :
    Measurable (fun t => sliceMollify φ F (t, a)) := by
  have : StronglyMeasurable (fun p : ℝ × ℝ => φ.normed volume (a - p.2) * F p) :=
    ((φ.continuous_normed.measurable.comp (measurable_const.sub measurable_snd)).mul
      hF).stronglyMeasurable
  exact this.integral_prod_right'.measurable

private lemma tele_slice_abs_le {F : ℝ × ℝ → ℝ} {C : ℝ} (hC : ∀ p, |F p| ≤ C)
    (φ : ContDiffBump (0 : ℝ)) (t a : ℝ) :
    |sliceMollify φ F (t, a)| ≤ C := by
  unfold sliceMollify
  rw [← Real.norm_eq_abs]
  calc ‖∫ s, φ.normed volume ((t, a).2 - s) * F ((t, a).1, s)‖
      ≤ ∫ s, φ.normed volume (a - s) * C := by
        apply norm_integral_le_of_norm_le ((φ.integrable_normed.comp_sub_left a).mul_const C)
        refine Eventually.of_forall fun s => ?_
        simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (φ.nonneg_normed _)]
        exact mul_le_mul_of_nonneg_left (hC _) (φ.nonneg_normed _)
    _ = C := by rw [integral_mul_const, tele_integral_normed_sub, one_mul]

private lemma tele_D_abs_le {F : ℝ × ℝ → ℝ} {C : ℝ} (hC : ∀ p, |F p| ≤ C)
    (φ : ContDiffBump (0 : ℝ)) (t a b : ℝ) :
    |sliceMollify φ F (t, a) - sliceMollify φ F (t, b)| ≤ 2 * C := by
  have h1 := tele_slice_abs_le hC φ t a
  have h2 := tele_slice_abs_le hC φ t b
  rw [abs_le] at h1 h2 ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- Integrating a slice against `Θ'` gives the difference of the slice mollifications. -/
private lemma tele_integral_deriv_Θ {F : ℝ × ℝ → ℝ} {C : ℝ} (hF : Measurable F)
    (hC : ∀ p, |F p| ≤ C) (φ : ContDiffBump (0 : ℝ)) (a b t : ℝ) :
    ∫ s, F (t, s) * deriv (tele_Θ φ a b) s =
      sliceMollify φ F (t, a) - sliceMollify φ F (t, b) := by
  have hsym : ∀ x y : ℝ, φ.normed volume (x - y) = φ.normed volume (y - x) := fun x y => by
    rw [← φ.normed_neg, neg_sub]
  rw [tele_Θ_deriv]
  unfold sliceMollify
  rw [← integral_sub (tele_slice_integrable hF hC φ a t) (tele_slice_integrable hF hC φ b t)]
  congr 1; funext s
  dsimp only
  rw [hsym s a, hsym s b]
  ring

/-! ### The order-zero integrals against the `Θ`s -/

private lemma tele_inner {F : ℝ × ℝ → ℝ} {C : ℝ} (hF : Measurable F) (hC : ∀ p, |F p| ≤ C)
    (φ : ContDiffBump (0 : ℝ)) (τ : ℕ → ℝ) (m : ℕ) (ψ : ℕ → ℝ → ℝ) (t : ℝ) :
    ∫ s, F (t, s) * ∑ k : Fin m, ψ k t * deriv (tele_Θ φ (τ k) (τ (k + 1))) s =
      ∑ k ∈ Finset.range m,
        ψ k t * (sliceMollify φ F (t, τ k) - sliceMollify φ F (t, τ (k + 1))) := by
  have hint : ∀ k, Integrable (fun s => F (t, s) * deriv (tele_Θ φ (τ k) (τ (k + 1))) s)
      volume := by
    intro k
    rw [tele_Θ_deriv]
    exact ((φ.integrable_normed.comp_sub_right _).sub
      (φ.integrable_normed.comp_sub_right _)).bdd_mul
      (hF.comp measurable_prodMk_left).aestronglyMeasurable
      (Eventually.of_forall fun s => by simpa [Real.norm_eq_abs] using hC (t, s))
  calc ∫ s, F (t, s) * ∑ k : Fin m, ψ k t * deriv (tele_Θ φ (τ k) (τ (k + 1))) s
      = ∫ s, ∑ k ∈ Finset.range m,
          ψ k t * (F (t, s) * deriv (tele_Θ φ (τ k) (τ (k + 1))) s) := by
        congr 1; funext s
        rw [Fin.sum_univ_eq_sum_range (fun k => ψ k t * deriv (tele_Θ φ (τ k) (τ (k + 1))) s) m,
          Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by ring
    _ = ∑ k ∈ Finset.range m,
          ∫ s, ψ k t * (F (t, s) * deriv (tele_Θ φ (τ k) (τ (k + 1))) s) :=
        integral_finsetSum _ fun k _ => (hint k).const_mul _
    _ = _ := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [integral_const_mul, tele_integral_deriv_Θ hF hC]

private lemma tele_prod_integrable {F : ℝ × ℝ → ℝ} {C : ℝ} (hF : Measurable F)
    (hC : ∀ p, |F p| ≤ C) (φ : ContDiffBump (0 : ℝ)) (τ : ℕ → ℝ) (m : ℕ) (ψ : ℕ → ℝ → ℝ)
    (hψc : ∀ k, Continuous (ψ k)) (hψs : ∀ k, HasCompactSupport (ψ k)) :
    Integrable (fun p : ℝ × ℝ =>
      F p * ∑ k : Fin m, ψ k p.1 * deriv (tele_Θ φ (τ k) (τ (k + 1))) p.2)
      (volume.prod volume) := by
  refine Integrable.bdd_mul ?_ hF.aestronglyMeasurable
    (Eventually.of_forall fun p => by simpa [Real.norm_eq_abs] using hC p)
  refine integrable_finsetSum _ fun k _ => ?_
  refine Integrable.mul_prod ((hψc k).integrable_of_hasCompactSupport (hψs k)) ?_
  rw [tele_Θ_deriv]
  exact (φ.integrable_normed.comp_sub_right _).sub (φ.integrable_normed.comp_sub_right _)

private lemma tele_integral_eq_Ioo {t₁ t₂ : ℝ} {h : ℝ → ℝ}
    (hh : ∀ t, t ∉ Icc t₁ t₂ → h t = 0) :
    ∫ t, h t = ∫ t in Ioo t₁ t₂, h t := by
  rw [← integral_Icc_eq_integral_Ioo, setIntegral_eq_integral_of_forall_compl_eq_zero hh]

/-- Fubini: the order-zero integral against `∑ ψ_k ⊗ Θ_k'` in terms of the slices. -/
private lemma tele_rect_eq {F : ℝ × ℝ → ℝ} {C : ℝ} (hF : Measurable F) (hC : ∀ p, |F p| ≤ C)
    (φ : ContDiffBump (0 : ℝ)) (τ : ℕ → ℝ) (m : ℕ) {t₁ t₂ : ℝ} (ψ : ℕ → ℝ → ℝ)
    (hψc : ∀ k, Continuous (ψ k)) (hψs : ∀ k, tsupport (ψ k) ⊆ Icc t₁ t₂) :
    ∫ p : ℝ × ℝ, F p * ∑ k : Fin m, ψ k p.1 * deriv (tele_Θ φ (τ k) (τ (k + 1))) p.2 =
      ∫ t in Ioo t₁ t₂, ∑ k ∈ Finset.range m,
        ψ k t * (sliceMollify φ F (t, τ k) - sliceMollify φ F (t, τ (k + 1))) := by
  have hcs : ∀ k, HasCompactSupport (ψ k) := fun k =>
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) (hψs k)
  rw [Measure.volume_eq_prod, integral_prod _ (tele_prod_integrable hF hC φ τ m ψ hψc hcs)]
  have : ∀ t, ∫ s, F (t, s) * ∑ k : Fin m, ψ k t * deriv (tele_Θ φ (τ k) (τ (k + 1))) s =
      ∑ k ∈ Finset.range m,
        ψ k t * (sliceMollify φ F (t, τ k) - sliceMollify φ F (t, τ (k + 1))) :=
    tele_inner hF hC φ τ m ψ
  simp only [this]
  apply tele_integral_eq_Ioo
  intro t ht
  apply Finset.sum_eq_zero
  intro k _
  rw [image_eq_zero_of_notMem_tsupport (fun h => ht (hψs k h)), zero_mul]

/-- The telescoping bound: partition sums of the mollified slices integrate to at most `M`. -/
theorem integral_partition_sum_le {F : ℝ × ℝ → ℝ} (hF : Measurable F) {C : ℝ}
    (hC : ∀ p, |F p| ≤ C) {t₁ t₂ τ₁ τ₂ M δ : ℝ} (hM : RectBound F t₁ t₂ τ₁ τ₂ M)
    (φ : ContDiffBump (0 : ℝ)) (hφ : φ.rOut ≤ δ) {m : ℕ} (τ : ℕ → ℝ) (hτ : Monotone τ)
    (hτ₁ : τ₁ + δ ≤ τ 0) (hτ₂ : τ m ≤ τ₂ - δ) :
    ∫ t in Ioo t₁ t₂, ∑ k ∈ Finset.range m,
      |sliceMollify φ F (t, τ (k + 1)) - sliceMollify φ F (t, τ k)| ≤ M := by
  -- the differences `D k`, their signs `σ k`, and smooth approximations `ψ k j` of the signs
  let D : ℕ → ℝ → ℝ := fun k t => sliceMollify φ F (t, τ k) - sliceMollify φ F (t, τ (k + 1))
  let σ : ℕ → ℝ → ℝ := fun k t => if 0 ≤ D k t then 1 else -1
  have hDmeas : ∀ k, Measurable (D k) := fun k =>
    (tele_slice_measurable hF φ (τ k)).sub (tele_slice_measurable hF φ (τ (k + 1)))
  have hσmeas : ∀ k, Measurable (σ k) := fun k =>
    Measurable.ite (measurableSet_le measurable_const (hDmeas k)) measurable_const
      measurable_const
  have hσ1 : ∀ k t, |σ k t| ≤ 1 := by
    intro k t; simp only [σ]; split_ifs <;> simp
  have hσD : ∀ k t, σ k t * D k t =
      |sliceMollify φ F (t, τ (k + 1)) - sliceMollify φ F (t, τ k)| := by
    intro k t
    rw [abs_sub_comm]
    simp only [σ]
    split_ifs with h
    · rw [one_mul, abs_of_nonneg h]
    · rw [abs_of_neg (not_le.1 h)]; ring
  choose ψ hψc hψs hψ1 hψlim using fun k => exists_smooth_approx (hσmeas k) (hσ1 k) t₁ t₂
  -- the order-zero bound for each `j`
  have hI : ∀ j, ∫ t in Ioo t₁ t₂, ∑ k ∈ Finset.range m, ψ k j t * D k t ≤ M := by
    intro j
    have h : |∫ p : ℝ × ℝ, F p * ∑ k : Fin m, ψ k j p.1 *
        deriv (tele_Θ φ (τ k) (τ (k + 1))) p.2| ≤ M := by
      refine hM m (fun k => ψ k j) (fun k => tele_Θ φ (τ k) (τ (k + 1)))
        (fun k => hψc k j) (fun k => tele_Θ_contDiff φ _ _) (fun k => hψs k j) ?_ ?_
      · intro k
        refine (tele_Θ_tsupport φ (hτ (Nat.le_succ _))).trans (Icc_subset_Icc ?_ ?_)
        · have := hτ (Nat.zero_le (k : ℕ)); linarith
        · have := hτ (show (k : ℕ) + 1 ≤ m from k.isLt); linarith
      · intro t s
        calc |∑ k : Fin m, ψ k j t * tele_Θ φ (τ k) (τ (k + 1)) s|
            ≤ ∑ k : Fin m, |ψ k j t * tele_Θ φ (τ k) (τ (k + 1)) s| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ k : Fin m, tele_Θ φ (τ k) (τ (k + 1)) s := by
              apply Finset.sum_le_sum; intro k _
              rw [abs_mul, abs_of_nonneg (tele_Θ_nonneg φ (hτ (Nat.le_succ _)) s)]
              exact mul_le_of_le_one_left (tele_Θ_nonneg φ (hτ (Nat.le_succ _)) s) (hψ1 k j t)
          _ = ∑ k ∈ Finset.range m, tele_Θ φ (τ k) (τ (k + 1)) s :=
              Fin.sum_univ_eq_sum_range (fun k => tele_Θ φ (τ k) (τ (k + 1)) s) m
          _ = tele_Θ φ (τ 0) (τ m) s := tele_Θ_sum φ τ m s
          _ ≤ 1 := tele_Θ_le_one φ (hτ (Nat.zero_le m)) s
    rw [tele_rect_eq hF hC φ τ m (fun k => ψ k j) (fun k => (hψc k j).continuous)
      (fun k => hψs k j)] at h
    exact (le_abs_self _).trans h
  -- dominated convergence as `j → ∞`
  have hlim : Tendsto (fun j => ∫ t in Ioo t₁ t₂, ∑ k ∈ Finset.range m, ψ k j t * D k t)
      atTop (𝓝 (∫ t in Ioo t₁ t₂, ∑ k ∈ Finset.range m, σ k t * D k t)) := by
    apply tendsto_integral_of_dominated_convergence (fun t => ∑ k ∈ Finset.range m, |D k t|)
    · intro j
      exact (Finset.measurable_sum _ fun k _ =>
        (hψc k j).continuous.measurable.mul (hDmeas k)).aestronglyMeasurable
    · refine integrable_finsetSum _ fun k _ => ?_
      exact (Integrable.of_bound (hDmeas k).aestronglyMeasurable (2 * C)
        (Eventually.of_forall fun t => by
          simpa [Real.norm_eq_abs] using tele_D_abs_le hC φ t (τ k) (τ (k + 1)))).abs
    · intro j
      refine Eventually.of_forall fun t => ?_
      rw [Real.norm_eq_abs]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (hψ1 k j t)
    · filter_upwards [ae_all_iff.2 hψlim] with t ht
      exact tendsto_finsetSum _ fun k _ => (ht k).mul_const (D k t)
  calc ∫ t in Ioo t₁ t₂, ∑ k ∈ Finset.range m,
        |sliceMollify φ F (t, τ (k + 1)) - sliceMollify φ F (t, τ k)|
      = ∫ t in Ioo t₁ t₂, ∑ k ∈ Finset.range m, σ k t * D k t := by
        congr 1; funext t; exact Finset.sum_congr rfl fun k _ => (hσD k t).symm
    _ ≤ M := le_of_tendsto' hlim hI

end Submission.Obl.br3_directional_bv_transverse_curve_traces.Traces
