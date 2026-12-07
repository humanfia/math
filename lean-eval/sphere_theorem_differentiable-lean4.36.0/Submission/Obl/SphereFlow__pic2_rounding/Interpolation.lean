import Mathlib

/-!
One-dimensional interpolation used to turn a small curvature defect and a
bounded second covariant derivative into a small first derivative along a
geodesic with parallel test vectors.
-/

namespace Submission.Obl.SphereFlow__pic2_rounding

open Set Filter
open scoped Topology

/-- A Taylor estimate for the first derivative from a bound on the function and
its second derivative, on an interval of prescribed length. -/
theorem deriv_bound_of_second_deriv_bound
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : ℝ → V} (hf : ContDiff ℝ 2 f) {r A B : ℝ} (hr : 0 < r)
    (hzero : ‖f 0‖ ≤ A) (hright : ‖f r‖ ≤ A)
    (hsecond : ∀ t ∈ Icc 0 r, ‖iteratedDeriv 2 f t‖ ≤ B) :
    ‖deriv f 0‖ ≤ 2 * A / r + B * r := by
  have hu : UniqueDiffOn ℝ (Icc 0 r) := uniqueDiffOn_Icc hr
  have hTaylor := taylor_mean_remainder_bound (n := 1) hr.le hf.contDiffOn
    (right_mem_Icc.mpr hr.le) (fun t ht => by
      rw [iteratedDerivWithin_eq_iteratedDeriv hu hf.contDiffAt ht]
      exact hsecond t ht)
  have hfirst : iteratedDerivWithin 1 f (Icc 0 r) 0 = deriv f 0 := by
    rw [iteratedDerivWithin_eq_iteratedDeriv hu
      ((hf.of_le (by norm_num)).contDiffAt) (left_mem_Icc.mpr hr.le)]
    simp
  have hT : taylorWithinEval f 1 (Icc 0 r) 0 r = f 0 + r • deriv f 0 := by
    rw [show (1 : ℕ) = 0 + 1 by rfl, taylorWithinEval_succ]
    simp [hfirst]
  rw [hT] at hTaylor
  norm_num at hTaylor
  have hmain : r * ‖deriv f 0‖ ≤ 2 * A + B * r ^ 2 := by
    calc
      r * ‖deriv f 0‖ = ‖r • deriv f 0‖ := by rw [norm_smul, Real.norm_of_nonneg hr.le]
      _ = ‖(f r - f 0) - (f r - (f 0 + r • deriv f 0))‖ := by congr 1; abel
      _ ≤ ‖f r - f 0‖ + ‖f r - (f 0 + r • deriv f 0)‖ := norm_sub_le _ _
      _ ≤ (‖f r‖ + ‖f 0‖) + B * r ^ 2 := add_le_add (norm_sub_le _ _) hTaylor
      _ ≤ 2 * A + B * r ^ 2 := by linarith
  apply (mul_le_mul_iff_right₀ hr).mp
  calc
    r * ‖deriv f 0‖ ≤ 2 * A + B * r ^ 2 := hmain
    _ = r * (2 * A / r + B * r) := by field_simp [hr.ne']

/-- With a fixed second derivative bound, a sufficiently small uniform function
bound forces a small derivative.  The threshold is independent of the function
and of its normed target space. -/
theorem exists_small_value_bound_for_deriv {B δ : ℝ} (hB : 0 ≤ B) (hδ : 0 < δ) :
    ∃ η : ℝ, 0 < η ∧
      ∀ {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
        (f : ℝ → V), ContDiff ℝ 2 f →
        (∀ t ∈ Icc (0 : ℝ) 1, ‖f t‖ ≤ η) →
        (∀ t ∈ Icc (0 : ℝ) 1, ‖iteratedDeriv 2 f t‖ ≤ B) →
        ‖deriv f 0‖ ≤ δ := by
  let r : ℝ := min 1 (δ / (2 * (B + 1)))
  have hB1 : 0 < B + 1 := by linarith
  have hr : 0 < r := lt_min (by norm_num) (div_pos hδ (by positivity))
  have hr1 : r ≤ 1 := min_le_left _ _
  have hmul : 2 * (B + 1) * r ≤ δ := by
    have h : r * (2 * (B + 1)) ≤ δ :=
      (le_div_iff₀ (show 0 < 2 * (B + 1) by positivity)).mp (min_le_right 1 _)
    nlinarith [h]
  refine ⟨δ * r / 4, by positivity, ?_⟩
  intro V _ _ f hf hv hd
  have hbound := deriv_bound_of_second_deriv_bound hf hr
    (hv 0 (by constructor <;> norm_num)) (hv r ⟨hr.le, hr1⟩)
    (fun t ht => hd t ⟨ht.1, ht.2.trans hr1⟩)
  have heq : 2 * (δ * r / 4) / r = δ / 2 := by field_simp [hr.ne']; ring
  rw [heq] at hbound
  nlinarith

/-- Uniform decay of values and a uniform second derivative bound imply decay
of the derivative at the initial point of the interval. -/
theorem tendsto_deriv_zero_of_second_deriv_bound
    {α V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {l : Filter α} {f : α → ℝ → V} {B : ℝ} (hB : 0 ≤ B)
    (hsmooth : ∀ᶠ i in l, ContDiff ℝ 2 (f i))
    (hsecond : ∀ᶠ i in l, ∀ t ∈ Icc (0 : ℝ) 1, ‖iteratedDeriv 2 (f i) t‖ ≤ B)
    (hsmall : ∀ ε : ℝ, 0 < ε →
      ∀ᶠ i in l, ∀ t ∈ Icc (0 : ℝ) 1, ‖f i t‖ ≤ ε) :
    Tendsto (fun i => deriv (f i) 0) l (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro δ hδ
  obtain ⟨η, hη, hder⟩ := exists_small_value_bound_for_deriv hB (half_pos hδ)
  filter_upwards [hsmooth, hsecond, hsmall η hη] with i hsi hdi hvi
  rw [dist_zero_right]
  exact (hder (f i) hsi hvi hdi).trans_lt (half_lt_self hδ)

end Submission.Obl.SphereFlow__pic2_rounding
