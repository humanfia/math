import Submission.Obl.iharm_barycentric_regular.DiagonalContinuity

/-!
Written on o011 branch x0029 for this child of Proposition 5.4.
 Logarithmic box growth implies uniform subquadratic growth. -/

open scoped Topology BigOperators
open Filter

namespace Submission.Obl.iharm_barycentric_regular

lemma log_squared_div_self_tendsto :
    Tendsto (fun K : ℝ => (1 + Real.log K) ^ 2 / K) atTop (𝓝 0) := by
  have hlog : (Real.log : ℝ → ℝ) =o[atTop] (fun K : ℝ => K) := Real.isLittleO_log_id_atTop
  have hlog2 : (fun K : ℝ => (Real.log K) ^ 2) =o[atTop] (fun K : ℝ => K) := by
    simpa only [Real.rpow_two, Real.rpow_one] using
      (isLittleO_log_rpow_rpow_atTop (2 : ℝ) (by norm_num : (0 : ℝ) < 1))
  have h1 : Tendsto (fun K : ℝ => 1 / K) atTop (𝓝 0) := by simpa using tendsto_inv_atTop_zero
  have h2 := hlog.tendsto_div_nhds_zero
  have h3 := hlog2.tendsto_div_nhds_zero
  have h := (h1.add (h2.const_mul 2)).add h3
  convert h using 1
  · funext K
    ring
  · norm_num

lemma exists_log_growth_quadratic_tail (G : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ, 0 < R ∧ ∀ K : ℝ, R ≤ K → G * K * (1 + Real.log K) ^ 2 ≤ ε * K ^ 2 := by
  have hlim : Tendsto (fun K : ℝ => G * ((1 + Real.log K) ^ 2 / K)) atTop (𝓝 0) := by
    simpa using log_squared_div_self_tendsto.const_mul G
  have hevent : ∀ᶠ K : ℝ in atTop, G * ((1 + Real.log K) ^ 2 / K) < ε :=
    hlim.eventually (Iio_mem_nhds hε)
  obtain ⟨R, hR⟩ := Filter.eventually_atTop.1 hevent
  refine ⟨max 1 R, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro K hK
  have hK1 : 1 ≤ K := (le_max_left _ _).trans hK
  have hratio : G * (1 + Real.log K) ^ 2 / K ≤ ε := by
    simpa only [mul_div_assoc] using (hR K ((le_max_right _ _).trans hK)).le
  have hmul := (div_le_iff₀ (by linarith : 0 < K)).1 hratio
  have hmul' := mul_le_mul_of_nonneg_right hmul (by linarith : 0 ≤ K)
  nlinarith

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- One common additive quadratic bound for every function with the given box-growth constant. -/
lemma log_box_growth_uniform_quadratic_bound {G T ε : ℝ}
    (hG : 0 ≤ G) (hT : 0 < T) (hε : 0 < ε) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ f : E × ℝ → ℝ,
      (∀ K : ℝ, 2 ≤ K → ∀ (y : E) (t : ℝ), ‖y‖ ≤ K → |t| ≤ K →
        |f (y, t)| ≤ G * K * (1 + Real.log K) ^ 2) →
      ∀ (y : E) (t : ℝ), |t| ≤ T → |f (y, t)| ≤ A + ε * ‖y‖ ^ 2 := by
  obtain ⟨R, hR, htail⟩ := exists_log_growth_quadratic_tail G hε
  let K₀ := max R (max 2 T)
  have hK₂ : 2 ≤ K₀ := (le_max_left _ _).trans (le_max_right _ _)
  have hKT : T ≤ K₀ := (le_max_right _ _).trans (le_max_right _ _)
  have hKR : R ≤ K₀ := le_max_left _ _
  let A := G * K₀ * (1 + Real.log K₀) ^ 2
  have hA : 0 ≤ A := mul_nonneg (mul_nonneg hG (by linarith)) (sq_nonneg _)
  refine ⟨A, hA, ?_⟩
  intro f hbox y t ht
  by_cases hy : ‖y‖ ≤ K₀
  · have hb := hbox K₀ hK₂ y t hy (ht.trans hKT)
    have heps : 0 ≤ ε * ‖y‖ ^ 2 := mul_nonneg hε.le (sq_nonneg _)
    exact hb.trans (by dsimp [A]; linarith)
  · have hy' : K₀ ≤ ‖y‖ := le_of_not_ge hy
    have hb := hbox ‖y‖ (hK₂.trans hy') y t le_rfl (ht.trans (hKT.trans hy'))
    have heps := htail ‖y‖ (hKR.trans hy')
    exact (hb.trans heps).trans (by linarith)

lemma uniformSubquadratic_of_log_box_growth {G : ℝ} (hG : 0 ≤ G) {f : E × ℝ → ℝ}
    (hbox : ∀ K : ℝ, 2 ≤ K → ∀ (y : E) (t : ℝ), ‖y‖ ≤ K → |t| ≤ K →
      |f (y, t)| ≤ G * K * (1 + Real.log K) ^ 2) : UniformSubquadratic f := by
  intro T hT ε hε
  obtain ⟨A, hA, hbound⟩ := log_box_growth_uniform_quadratic_bound (E := E) hG hT hε
  exact ⟨A, hbound f hbox⟩


lemma continuousOn_diagonal_barycentric_of_log_growth {G : ℝ} (hG : 0 ≤ G)
    {f : E × ℝ → ℝ} (hc : Continuous f)
    (hbox : ∀ K : ℝ, 2 ≤ K → ∀ (y : E) (t : ℝ), ‖y‖ ≤ K → |t| ≤ K →
      |f (y, t)| ≤ G * K * (1 + Real.log K) ^ 2) :
    ContinuousOn (fun z : E × ℝ => barycentricEnvelope z.2 (fun y => f (y, z.2)) z.1)
      {z | 0 < z.2} :=
  continuousOn_diagonal_barycentric hc (uniformSubquadratic_of_log_box_growth hG hbox)

lemma barycentricEnvelope_attainment_of_log_growth {G : ℝ} (hG : 0 ≤ G)
    {f : E × ℝ → ℝ} (hc : Continuous f)
    (hbox : ∀ K : ℝ, 2 ≤ K → ∀ (y : E) (t : ℝ), ‖y‖ ≤ K → |t| ≤ K →
      |f (y, t)| ≤ G * K * (1 + Real.log K) ^ 2) {s : ℝ} (hs : 0 < s) (z : E × ℝ) :
    ∃ (p : E) (n : ℕ) (θ : Fin n → ℝ) (y : Fin n → E),
      (∀ i, 0 < θ i) ∧ ∑ i, θ i = 1 ∧ ∑ i, θ i • y i = z.1 ∧
      barycentricEnvelope s (fun y => f (y, z.2)) z.1 =
        (∑ i, θ i * f (y i, z.2)) - (∑ i, θ i * ‖y i - z.1‖ ^ 2) / (2 * s) ∧
      (∀ w, f (w, z.2) - ‖w‖ ^ 2 / (2 * s) - inner ℝ p (w - z.1) ≤
        barycentricEnvelope s (fun y => f (y, z.2)) z.1 - ‖z.1‖ ^ 2 / (2 * s)) ∧
      (∀ i, f (y i, z.2) - ‖y i‖ ^ 2 / (2 * s) - inner ℝ p (y i - z.1) =
        barycentricEnvelope s (fun y => f (y, z.2)) z.1 - ‖z.1‖ ^ 2 / (2 * s)) := by
  exact barycentricEnvelope_attainment_and_majorant
    (hc.comp (continuous_id.prodMk continuous_const))
    (slice_quadratic_decay (uniformSubquadratic_of_log_box_growth hG hbox) hs z.2) z.1

end Submission.Obl.iharm_barycentric_regular
