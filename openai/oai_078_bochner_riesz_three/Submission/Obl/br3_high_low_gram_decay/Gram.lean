import Submission.Obl.br3_high_low_gram_decay.Kernel

/-!
# Estimates for the Gram kernel

Basic properties of `hp` and `window`, the Fubini/substitution formula for `gram`, and
the radial decay bound `|gram a R l l'| ≤ C * R * (R / max R (dist l l')) ^ 3`.
-/

namespace Submission.Obl.br3_high_low_gram_decay

open MeasureTheory

theorem hp_measurable (a R : ℝ) : Measurable (hp a R) := by
  unfold hp
  exact (measurable_const.indicator measurableSet_Icc).sub
    (measurable_const.mul (measurable_const.indicator measurableSet_Icc))

theorem hp_eq_zero {a R t : ℝ} (haR : a ≤ R) (ht : R < |t|) : hp a R t = 0 := by
  have h1 : t ∉ Set.Icc (-R) R := by
    intro h; exact absurd (abs_le.mpr ⟨h.1, h.2⟩) (not_le.mpr ht)
  have h2 : t ∉ Set.Icc (-a) a := by
    intro h; exact absurd (abs_le.mpr ⟨by linarith [h.1], by linarith [h.2]⟩) (not_le.mpr ht)
  simp [hp, h1, h2]

theorem abs_le_of_hp_ne_zero {a R t : ℝ} (haR : a ≤ R) (ht : hp a R t ≠ 0) : |t| ≤ R := by
  by_contra h
  exact ht (hp_eq_zero haR (not_le.mp h))

theorem abs_hp_le {a R t : ℝ} (ha : 0 ≤ a) (haR : a ≤ R) : |hp a R t| ≤ 1 := by
  have hq : 0 ≤ a / R := div_nonneg ha (ha.trans haR)
  have hq1 : a / R ≤ 1 := div_le_one_of_le₀ haR (ha.trans haR)
  unfold hp
  by_cases h1 : t ∈ Set.Icc (-a) a
  · have h2 : t ∈ Set.Icc (-R) R := ⟨by linarith [h1.1], by linarith [h1.2]⟩
    simp only [Set.indicator_of_mem h1, Set.indicator_of_mem h2]
    rw [abs_le]; constructor <;> linarith
  · by_cases h2 : t ∈ Set.Icc (-R) R
    · simp only [Set.indicator_of_notMem h1, Set.indicator_of_mem h2]
      rw [abs_le]; constructor <;> linarith
    · simp [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]

/-- `|hp|` is dominated by the coarse indicator. -/
theorem abs_hp_le_indicator {a R : ℝ} (ha : 0 ≤ a) (haR : a ≤ R) (t : ℝ) :
    |hp a R t| ≤ (Set.Icc (-R) R).indicator (fun _ => (1 : ℝ)) t := by
  by_cases h : t ∈ Set.Icc (-R) R
  · rw [Set.indicator_of_mem h]; exact abs_hp_le ha haR
  · rw [Set.indicator_of_notMem h]
    have : R < |t| := by
      by_contra h'
      exact h (abs_le.mp (not_lt.mp h'))
    rw [hp_eq_zero haR this, abs_zero]

/-- A measurable function dominated by a multiple of the indicator of a set of finite
measure is integrable. -/
theorem integrable_of_le_indicator {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hf : AEStronglyMeasurable f μ) {S : Set α} (hS : MeasurableSet S)
    (hμS : μ S ≠ ⊤) {B : ℝ} (hB : ∀ y, |f y| ≤ B * S.indicator (fun _ => (1 : ℝ)) y) :
    Integrable f μ := by
  have hg : Integrable (S.indicator (fun _ => B)) μ :=
    (integrable_indicator_iff hS).mpr (integrableOn_const hμS)
  refine hg.mono' hf (Filter.Eventually.of_forall fun y => ?_)
  have := hB y
  by_cases hy : y ∈ S
  · simpa [Set.indicator_of_mem hy, Real.norm_eq_abs] using this
  · simpa [Set.indicator_of_notMem hy, Real.norm_eq_abs] using this

/-- The integral of a function dominated by `M` times the indicator of `[-R, R]`. -/
theorem abs_integral_le_of_le_indicator {f : ℝ → ℝ} {M R : ℝ} (hR : 0 ≤ R)
    (hf : ∀ v, |f v| ≤ M * (Set.Icc (-R) R).indicator (fun _ => (1 : ℝ)) v) :
    |∫ v, f v| ≤ M * (2 * R) := by
  have hg : Integrable ((Set.Icc (-R) R).indicator (fun _ => M)) volume :=
    (integrable_indicator_iff measurableSet_Icc).mpr
      (integrableOn_const (by simp [Real.volume_Icc]))
  have h := norm_integral_le_of_norm_le (f := f) hg (Filter.Eventually.of_forall fun v => by
    have := hf v
    by_cases hv : v ∈ Set.Icc (-R) R
    · simpa [Set.indicator_of_mem hv, Real.norm_eq_abs] using this
    · simpa [Set.indicator_of_notMem hv, Real.norm_eq_abs] using this)
  rw [integral_indicator measurableSet_Icc, setIntegral_const,
    Real.volume_real_Icc_of_le (by linarith), smul_eq_mul, Real.norm_eq_abs] at h
  linarith

theorem window_nonneg (t : ℝ) : 0 ≤ window t := windowBump.nonneg

theorem window_le_one (t : ℝ) : window t ≤ 1 := windowBump.le_one

theorem window_eq_one {t : ℝ} (ht : |t| ≤ 2) : window t = 1 := by
  apply windowBump.one_of_mem_closedBall
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
  exact ht

theorem window_eq_zero {t : ℝ} (ht : 3 ≤ |t|) : window t = 0 := by
  apply windowBump.zero_of_le_dist
  rw [Real.dist_eq, sub_zero]
  exact ht

theorem abs_lt_of_window_ne_zero {t : ℝ} (ht : window t ≠ 0) : |t| < 3 := by
  by_contra h
  exact ht (window_eq_zero (not_lt.mp h))

theorem window_contDiff (n : ℕ∞) : ContDiff ℝ n window := windowBump.contDiff

theorem window_continuous : Continuous window := (window_contDiff 0).continuous

theorem window_measurable : Measurable window := window_continuous.measurable

/-- A second-order Taylor bound for the window. -/
theorem window_taylor : ∃ Λ : ℝ, 0 ≤ Λ ∧ ∀ x y : ℝ,
    |window y - window x - deriv window x * (y - x)| ≤ Λ * (y - x) ^ 2 := by
  have h3 : ContDiff ℝ (2 + 1) window := by
    have := window_contDiff 3
    exact_mod_cast this
  have hd : ContDiff ℝ 2 (deriv window) := h3.deriv'
  have hdd : Continuous (deriv (deriv window)) := hd.continuous_deriv (by norm_num)
  have hcs : HasCompactSupport (deriv (deriv window)) :=
    (windowBump.hasCompactSupport.deriv).deriv
  obtain ⟨Λ₀, hΛ₀⟩ := hdd.bounded_above_of_compact_support hcs
  set Λ := max Λ₀ 0 with hΛdef
  have hΛ : ∀ z, ‖deriv (deriv window) z‖ ≤ Λ := fun z => (hΛ₀ z).trans (le_max_left _ _)
  have hdiff0 : Differentiable ℝ window := h3.differentiable (by norm_num)
  have hdiff1 : Differentiable ℝ (deriv window) := hd.differentiable (by norm_num)
  have hlip : ∀ x z, |deriv window z - deriv window x| ≤ Λ * |z - x| := by
    intro x z
    have := Convex.norm_image_sub_le_of_norm_deriv_le (s := Set.univ)
      (fun w _ => hdiff1 w) (fun w _ => hΛ w) convex_univ (Set.mem_univ x) (Set.mem_univ z)
    simpa [Real.norm_eq_abs] using this
  refine ⟨Λ, le_max_right _ _, fun x y => ?_⟩
  set g : ℝ → ℝ := fun z => window z - deriv window x * z with hg
  have hgd : ∀ z, HasDerivAt g (deriv window z - deriv window x) z := by
    intro z
    have h1 := (hdiff0 z).hasDerivAt
    have h2 := (hasDerivAt_id z).const_mul (deriv window x)
    have h3 := h1.sub h2
    rw [mul_one] at h3
    exact h3
  have hbound : ∀ z ∈ Set.uIcc x y, ‖deriv g z‖ ≤ Λ * |y - x| := by
    intro z hz
    rw [(hgd z).deriv, Real.norm_eq_abs]
    refine (hlip x z).trans ?_
    apply mul_le_mul_of_nonneg_left _ (le_max_right _ _)
    rcases Set.mem_uIcc.mp hz with h | h
    · rw [abs_of_nonneg (by linarith [h.1]), abs_of_nonneg (by linarith [h.1, h.2])]
      linarith [h.2]
    · rw [abs_of_nonpos (by linarith [h.2]), abs_of_nonpos (by linarith [h.1, h.2])]
      linarith [h.1]
  have := Convex.norm_image_sub_le_of_norm_deriv_le (s := Set.uIcc x y)
    (fun z _ => (hgd z).differentiableAt) hbound (convex_uIcc x y)
    Set.left_mem_uIcc Set.right_mem_uIcc
  have heq : g y - g x = window y - window x - deriv window x * (y - x) := by
    simp only [hg]; ring
  rw [heq, Real.norm_eq_abs, Real.norm_eq_abs] at this
  calc |window y - window x - deriv window x * (y - x)| ≤ Λ * |y - x| * |y - x| := this
    _ = Λ * (y - x) ^ 2 := by rw [mul_assoc, ← sq, sq_abs]

/-- A measurable function on the plane, bounded and supported in a box, is integrable. -/
theorem integrable_of_bounded_box {f : ℝ × ℝ → ℝ} (hf : Measurable f) {B N₁ N₂ : ℝ}
    (hB : ∀ y, |f y| ≤ B) (hsupp : ∀ y, f y ≠ 0 → |y.1| ≤ N₁ ∧ |y.2| ≤ N₂) :
    Integrable f := by
  have hS : MeasurableSet (Set.Icc (-N₁) N₁ ×ˢ Set.Icc (-N₂) N₂) :=
    measurableSet_Icc.prod measurableSet_Icc
  have hμ : volume (Set.Icc (-N₁) N₁ ×ˢ Set.Icc (-N₂) N₂) ≠ ⊤ :=
    (isCompact_Icc.prod isCompact_Icc).measure_lt_top.ne
  refine integrable_of_le_indicator hf.aestronglyMeasurable hS hμ (B := B) (fun y => ?_)
  by_cases hy : f y = 0
  · rw [hy, abs_zero]
    have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB y)
    exact mul_nonneg hB0 (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
  · obtain ⟨h1, h2⟩ := hsupp y hy
    have hmem : y ∈ Set.Icc (-N₁) N₁ ×ˢ Set.Icc (-N₂) N₂ :=
      ⟨abs_le.mp h1, abs_le.mp h2⟩
    rw [Set.indicator_of_mem hmem, mul_one]
    exact hB y

end Submission.Obl.br3_high_low_gram_decay
