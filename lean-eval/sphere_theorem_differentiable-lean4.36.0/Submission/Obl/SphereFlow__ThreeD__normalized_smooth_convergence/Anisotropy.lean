import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.TraceEstimates

namespace Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence

/-- A sublinear pinching estimate becomes a positive-power estimate at a Type I
scale. Truncating the exponent at one handles every positive pinching exponent. -/
lemma scaled_difference_le_of_pinching
    {d q r C δ : ℝ} (hd : 0 < d) (hr : 1 ≤ r) (hrd : r ≤ d⁻¹)
    (hpin : |q - r| ≤ C * r ^ (1 - δ)) :
    |2 * d * q - 2 * d * r| ≤ 2 * max C 0 * d ^ (min δ 1) := by
  have hC : 0 ≤ max C 0 := le_max_right _ _
  have hr0 : 0 ≤ r := le_trans zero_le_one hr
  have hpow : r ^ (1 - δ) ≤ (d⁻¹) ^ (1 - min δ 1) :=
    (Real.rpow_le_rpow_of_exponent_le hr (sub_le_sub_left (min_le_left δ 1) 1)).trans
      (Real.rpow_le_rpow hr0 hrd (sub_nonneg.mpr (min_le_right δ 1)))
  have hdpow : d * (d⁻¹) ^ (1 - min δ 1) = d ^ (min δ 1) := by
    rw [← Real.rpow_neg_eq_inv_rpow, neg_sub, Real.rpow_sub hd, Real.rpow_one]
    field_simp
  calc
    |2 * d * q - 2 * d * r| = (2 * d) * |q - r| := by
      rw [← mul_sub, abs_mul, abs_of_pos (by positivity : 0 < 2 * d)]
    _ ≤ (2 * d) * (C * r ^ (1 - δ)) :=
      mul_le_mul_of_nonneg_left hpin (by positivity)
    _ ≤ (2 * d) * (max C 0 * r ^ (1 - δ)) := by
      gcongr
      exact le_max_left _ _
    _ ≤ (2 * d) * (max C 0 * (d⁻¹) ^ (1 - min δ 1)) := by gcongr
    _ = 2 * max C 0 * d ^ (min δ 1) := by
      calc
        _ = 2 * max C 0 * (d * (d⁻¹) ^ (1 - min δ 1)) := by ring
        _ = _ := by rw [hdpow]

section Flow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The two hypotheses supplied to this obligation already give a quantitative
power decay of the difference between normalized Ricci eigenvalues at each point.
Obtaining spatial derivative estimates is a separate analytic step. -/
lemma normalized_ricci_anisotropy_decay
    (T : ℝ) (g : ℝ → Bundle.RiemannianMetric (TangentSpace I : M → Type _))
    (R : ℝ → M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E)
    (hdim : Module.finrank ℝ E = 3) {δ C : ℝ} (hδ : 0 < δ)
    (hpin : ∀ t ∈ Set.Ico 0 T, ∀ x (v w : TangentSpace I x),
      (g t).inner x v v = 1 → (g t).inner x w w = 1 →
      |LinearMap.trace ℝ E (((R t x).flip v).flip v) -
          LinearMap.trace ℝ E (((R t x).flip w).flip w)| ≤
        C * LinearMap.trace ℝ E (((R t x).flip w).flip w) ^ (1 - δ))
    (hsec : ∀ ε : ℝ, 0 < ε → ∃ t₀ ∈ Set.Ico 0 T,
      ∀ t ∈ Set.Ico t₀ T, ∀ x (u v : TangentSpace I x),
        |4 * (T - t) * (g t).inner x (R t x u v v) u -
            ((g t).inner x u u * (g t).inner x v v - (g t).inner x u v ^ 2)| ≤
          ε * ((g t).inner x u u * (g t).inner x v v)) :
    ∃ α K : ℝ, 0 < α ∧ 0 ≤ K ∧ ∃ t₀ ∈ Set.Ico 0 T,
      ∀ t ∈ Set.Ico t₀ T, ∀ x (v w : TangentSpace I x),
        (g t).inner x v v = 1 → (g t).inner x w w = 1 →
        |2 * (T - t) * LinearMap.trace ℝ E (((R t x).flip v).flip v) -
            2 * (T - t) * LinearMap.trace ℝ E (((R t x).flip w).flip w)| ≤
          K * (T - t) ^ α := by
  obtain ⟨t₁, ht₁, hround⟩ :=
    ricci_roundness_of_sectional_roundness T g R hdim hsec (1 / 2) (by norm_num)
  refine ⟨min δ 1, 2 * max C 0, lt_min hδ zero_lt_one,
    mul_nonneg (by norm_num) (le_max_right _ _), max t₁ (T - 1 / 4),
    ⟨ht₁.1.trans (le_max_left _ _), max_lt ht₁.2 (by linarith)⟩, ?_⟩
  intro t ht x v w hv hw
  have htt : t ∈ Set.Ico t₁ T := ⟨(le_max_left _ _).trans ht.1, ht.2⟩
  have ht0 : t ∈ Set.Ico 0 T := ⟨ht₁.1.trans htt.1, ht.2⟩
  have hd : 0 < T - t := sub_pos.mpr ht.2
  have hdsmall : T - t ≤ 1 / 4 := by
    have := (le_max_right t₁ (T - 1 / 4)).trans ht.1
    linarith
  have hr := hround t htt x w
  rw [hw, mul_one] at hr
  have hrlo := (abs_le.mp hr).1
  have hrhi := (abs_le.mp hr).2
  have hrpos : 0 < LinearMap.trace ℝ E (((R t x).flip w).flip w) := by
    by_contra h
    have hnp := mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ 2 * (T - t))
      (not_lt.mp h)
    linarith
  apply scaled_difference_le_of_pinching hd
  · nlinarith [mul_le_mul_of_nonneg_right hdsmall hrpos.le]
  · rw [inv_eq_one_div]
    apply (le_div_iff₀ hd).mpr
    nlinarith
  · exact hpin t ht0 x v w hv hw

end Flow

end Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence
