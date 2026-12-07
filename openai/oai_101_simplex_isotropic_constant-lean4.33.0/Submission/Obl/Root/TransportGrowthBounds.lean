import Submission.Obl.Root.MonotoneTransportGrowth

open Set Metric MeasureTheory InnerProductSpace

namespace Submission.Obl.Root

/-- Exponentially small target tails and Gaussian source-ball lower bounds
force linear growth of any monotone support vector. -/
lemma linear_bound_of_gaussian_comparison {a b c C X Y : ℝ}
    (ha : 0 < a) (hb : 0 ≤ b) (hc : 0 < c) (hC : 0 < C)
    (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (h : c * Real.exp (-b * (X + 2) ^ 2) ≤ C * Real.exp (-a * (Y / 3) ^ 2)) :
    Y ≤ Real.sqrt (9 / a * (|Real.log C - Real.log c| + 4 * b)) * (X + 1) := by
  have hl := Real.log_le_log (mul_pos hc (Real.exp_pos _)) h
  rw [Real.log_mul hc.ne' (Real.exp_ne_zero _), Real.log_mul hC.ne' (Real.exp_ne_zero _),
    Real.log_exp, Real.log_exp] at hl
  let d := |Real.log C - Real.log c|
  have hd : 0 ≤ d := abs_nonneg _
  have hdelta : Real.log C - Real.log c ≤ d := le_abs_self _
  have hx1 : 1 ≤ (X + 1)^2 := by nlinarith
  have hx2 : (X + 2)^2 ≤ 4 * (X + 1)^2 := by nlinarith
  have hdt : d ≤ d * (X + 1)^2 := by nlinarith [mul_le_mul_of_nonneg_left hx1 hd]
  have hbt := mul_le_mul_of_nonneg_left hx2 hb
  have hh : a * (Y / 3)^2 ≤ (d + 4*b) * (X + 1)^2 := by nlinarith
  have hs0 : 0 ≤ 9 / a * (d + 4*b) := by positivity
  have hsq := Real.sq_sqrt hs0
  have hyy : Y^2 ≤ (9 / a * (d + 4*b)) * (X + 1)^2 := by
    apply (mul_le_mul_iff_right₀ ha).mp
    field_simp [ha.ne']
    nlinarith [hh]
  apply (sq_le_sq₀ hY (mul_nonneg (Real.sqrt_nonneg _) (by linarith))).mp
  rw [mul_pow, hsq]
  exact hyy

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Linear growth of a monotone coupling support from two explicit measure bounds. -/
theorem monotone_support_linear_growth
    {π : Measure (E × E)} {μ ν : Measure E} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hfst : Measure.map Prod.fst π = μ) (hsnd : Measure.map Prod.snd π = ν)
    {R : Set (E × E)} (hR : ∀ᵐ p ∂π, p ∈ R)
    (hmono : ∀ p ∈ R, ∀ q ∈ R, 0 ≤ inner ℝ (q.2 - p.2) (q.1 - p.1))
    {a b c C : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hc : 0 < c) (hC : 0 < C)
    (hball : ∀ z : E, c * Real.exp (-b * (1 + ‖z‖)^2) ≤ μ.real (ball z (1 / 2 : ℝ)))
    (htail : ∀ r : ℝ, 0 ≤ r → ν.real {w | r ≤ ‖w‖} ≤ C * Real.exp (-a * r^2)) :
    ∃ K : ℝ, 0 < K ∧ ∀ p ∈ R, ‖p.2‖ ≤ K * (1 + ‖p.1‖) := by
  let K := Real.sqrt (9 / a * (|Real.log C - Real.log c| + 4*b))
  refine ⟨K + 1, by dsimp [K]; positivity, ?_⟩
  intro p hp
  by_cases hy : p.2 = 0
  · simp only [hy, norm_zero]
    positivity
  let u : E := ‖p.2‖⁻¹ • p.2
  have hu : ‖u‖ = 1 := by simpa [u] using norm_smul_inv_norm (𝕜 := ℝ) hy
  have hmass := source_ball_le_target_tail_of_monotone hfst hsnd hR hy (hmono p hp)
  have hmass' : μ.real (ball (p.1 + u) (1 / 2 : ℝ)) ≤ ν.real {w | ‖p.2‖ / 3 ≤ ‖w‖} :=
    (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mpr hmass
  have hz : 1 + ‖p.1 + u‖ ≤ ‖p.1‖ + 2 := by
    have hn := norm_add_le p.1 u
    rw [hu] at hn
    linarith
  have he : c * Real.exp (-b * (‖p.1‖ + 2)^2) ≤
      c * Real.exp (-b * (1 + ‖p.1 + u‖)^2) := by
    apply mul_le_mul_of_nonneg_left _ hc.le
    apply Real.exp_le_exp.mpr
    have ht := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hz 2) hb
    nlinarith
  have ht := linear_bound_of_gaussian_comparison ha hb hc hC (norm_nonneg p.1) (norm_nonneg p.2)
    (he.trans ((hball _).trans (hmass'.trans (htail _ (by positivity)))))
  change ‖p.2‖ ≤ (K + 1) * (1 + ‖p.1‖)
  have hk : K * (‖p.1‖ + 1) ≤ (K + 1) * (1 + ‖p.1‖) := by
    nlinarith [norm_nonneg p.1]
  exact ht.trans hk

end Submission.Obl.Root
