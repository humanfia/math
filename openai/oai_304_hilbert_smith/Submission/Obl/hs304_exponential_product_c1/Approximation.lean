import Mathlib

namespace Submission.Obl.hs304_exponential_product_c1

open Filter
open scoped Topology

/-- Bounded linear approximants with a vanishing discretization error have a
linear limit with the same uniform quadratic remainder. -/
lemma exists_linear_quadratic_approximation
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (F : E → E) (A : ℕ → E →L[ℝ] E) (δ C D : ℝ)
    (hA : ∀ n, ‖A n - ContinuousLinearMap.id ℝ E‖ ≤ 1 / 2)
    (herr : ∀ n h, ‖h‖ < δ → ‖F h - A n h‖ ≤
      C * ‖h‖ ^ 2 + D * ‖h‖ / ((n + 1 : ℕ) : ℝ)) :
    ∃ L : E →L[ℝ] E, ‖L - ContinuousLinearMap.id ℝ E‖ ≤ 1 / 2 ∧
      ∀ h, ‖h‖ < δ → ‖F h - L h‖ ≤ C * ‖h‖ ^ 2 := by
  let S := Metric.closedBall (ContinuousLinearMap.id ℝ E) (1 / 2)
  have hAS : ∀ n, A n ∈ S := by
    intro n
    simpa only [S, Metric.mem_closedBall, dist_eq_norm] using hA n
  obtain ⟨L, hL, φ, hφ, hlim⟩ := tendsto_subseq_of_bounded Metric.isBounded_closedBall hAS
  have hLS : L ∈ S := by simpa only [IsClosed.closure_eq Metric.isClosed_closedBall] using hL
  refine ⟨L, ?_, ?_⟩
  · simpa only [S, Metric.mem_closedBall, dist_eq_norm] using hLS
  · intro h hh
    have heval : Tendsto (fun n => A (φ n) h) atTop (𝓝 (L h)) :=
      ((ContinuousLinearMap.apply ℝ E h).continuous.tendsto L).comp hlim
    have hinv : Tendsto (fun n : ℕ => (1 : ℝ) / ((φ n + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
      have ht := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ.tendsto_atTop
      simpa only [Nat.cast_add, Nat.cast_one, Function.comp_def] using ht
    have hrhs : Tendsto (fun n => C * ‖h‖ ^ 2 + D * ‖h‖ / ((φ n + 1 : ℕ) : ℝ))
        atTop (𝓝 (C * ‖h‖ ^ 2)) := by
      simpa only [mul_zero, add_zero, mul_one_div] using
        tendsto_const_nhds.add (tendsto_const_nhds.mul hinv)
    exact le_of_tendsto_of_tendsto' (tendsto_const_nhds.sub heval).norm hrhs
      (fun n => herr (φ n) h hh)

/-- A quadratic remainder is a Frechet derivative. -/
lemma hasFDerivAt_of_quadratic_remainder
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → F) (L : E →L[ℝ] F) (a : E) (δ C : ℝ) (hδ : 0 < δ) (hC : 0 ≤ C)
    (herr : ∀ h, ‖h‖ < δ → ‖f (a + h) - f a - L h‖ ≤ C * ‖h‖ ^ 2) :
    HasFDerivAt f L a := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  filter_upwards [Metric.ball_mem_nhds (0 : E) (lt_min hδ
    (show 0 < ε / (C + 1) by positivity))] with h hh
  have hh' : ‖h‖ < min δ (ε / (C + 1)) := by simpa using hh
  have hhδ : ‖h‖ < δ := hh'.trans_le (min_le_left _ _)
  have hhε : ‖h‖ < ε / (C + 1) := hh'.trans_le (min_le_right _ _)
  have hsmall : C * ‖h‖ ≤ ε := by
    have hprod := (lt_div_iff₀ (show 0 < C + 1 by positivity)).mp hhε
    nlinarith [norm_nonneg h]
  exact (herr h hhδ).trans (by nlinarith [mul_le_mul_of_nonneg_right hsmall (norm_nonneg h)])

/-- Uniform quadratic approximations by continuous families force continuity of
the linear coefficient.  Finite dimensionality is used only for the topology on
the space of linear maps. -/
lemma continuousOn_linear_of_uniform_quadratic_remainder
    {X E F : Type*} [TopologicalSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (S : Set X) (f : X → E → F) (L : X → E →L[ℝ] F)
    (δ C : ℝ) (hδ : 0 < δ) (hC : 0 ≤ C)
    (hcont : ∀ h : E, ‖h‖ < δ → ContinuousOn (fun x => f x h) S)
    (herr : ∀ x ∈ S, ∀ h : E, ‖h‖ < δ → ‖f x h - L x h‖ ≤ C * ‖h‖ ^ 2) :
    ContinuousOn L S := by
  rw [continuousOn_clm_apply]
  intro v
  apply continuousOn_of_uniform_approx_of_continuousOn
  intro U hU
  obtain ⟨ε, hε, hεU⟩ := Metric.mem_uniformity_dist.mp hU
  let a := δ / (‖v‖ + 1)
  let b := ε / ((C + 1) * (‖v‖ ^ 2 + 1))
  have ha : 0 < a := by dsimp [a]; positivity
  have hb : 0 < b := by dsimp [b]; positivity
  let t := min a b / 2
  have ht : 0 < t := by dsimp [t]; positivity
  have hta : t < a := (show t < min a b by dsimp [t]; linarith [lt_min ha hb]).trans_le
    (min_le_left _ _)
  have htb : t < b := (show t < min a b by dsimp [t]; linarith [lt_min ha hb]).trans_le
    (min_le_right _ _)
  have htd : t * (‖v‖ + 1) < δ :=
    (lt_div_iff₀ (show 0 < ‖v‖ + 1 by positivity)).mp hta
  have hte : t * ((C + 1) * (‖v‖ ^ 2 + 1)) < ε :=
    (lt_div_iff₀ (show 0 < (C + 1) * (‖v‖ ^ 2 + 1) by positivity)).mp htb
  have htv : ‖t • v‖ < δ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht]
    nlinarith
  refine ⟨fun x => t⁻¹ • f x (t • v), (hcont _ htv).const_smul _, ?_⟩
  intro x hx
  apply hεU
  have hcancel : t⁻¹ • L x (t • v) = L x v := by
    rw [map_smul, smul_smul, inv_mul_cancel₀ ht.ne', one_smul]
  have he := herr x hx (t • v) htv
  have hbound : dist (L x v) (t⁻¹ • f x (t • v)) ≤ C * t * ‖v‖ ^ 2 := by
    calc
      dist (L x v) (t⁻¹ • f x (t • v)) =
          ‖t⁻¹ • (f x (t • v) - L x (t • v))‖ := by
        rw [dist_comm, dist_eq_norm, smul_sub, hcancel]
      _ = t⁻¹ * ‖f x (t • v) - L x (t • v)‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht)]
      _ ≤ t⁻¹ * (C * ‖t • v‖ ^ 2) := mul_le_mul_of_nonneg_left he (inv_nonneg.mpr ht.le)
      _ = C * t * ‖v‖ ^ 2 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht]
        field_simp
  apply hbound.trans_lt
  calc
    C * t * ‖v‖ ^ 2 ≤ (C + 1) * t * (‖v‖ ^ 2 + 1) := by gcongr <;> linarith
    _ = t * ((C + 1) * (‖v‖ ^ 2 + 1)) := by ring
    _ < ε := hte

end Submission.Obl.hs304_exponential_product_c1
