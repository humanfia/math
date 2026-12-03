import Mathlib

set_option autoImplicit false

namespace Submission.Obl.iharm_bad_fit_nonaffine_limit

open Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- Local uniform convergence and an upper bound on the range scale give a
uniformly small physical error on any fixed normalized box. -/
theorem eventually_close (v : ℕ → E × ℝ → ℝ) (g : E × ℝ → ℝ)
    (s : ℕ → ℕ) (c : ℕ → ℝ) (C : ℝ) (p : E) (q : ℝ)
    (hs : StrictMono s) (hc : ∀ᶠ i in atTop, c i ≤ C)
    (hlim : TendstoLocallyUniformly (fun i => v (s i)) g atTop)
    (hg : ∀ x t, g (x, t) = inner ℝ p x + q * t) :
    ∀ᶠ i in atTop, ∀ x t, ‖x‖ ≤ 2 * ‖p‖ + 1 → |t| ≤ 4 →
      c (s i) * |v (s i) (x, t) - (inner ℝ p x + q * t)| ≤ 1 := by
  let R := 2 * ‖p‖ + 4
  have hcompact : IsCompact (Metric.closedBall (0 : E × ℝ) R) := isCompact_closedBall _ _
  have hu : TendstoUniformlyOn (fun i => v (s i)) g atTop
      (Metric.closedBall (0 : E × ℝ) R) :=
    (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hcompact).1
      hlim.tendstoLocallyUniformlyOn
  let B := max C 1
  have hB : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have he := (Metric.tendstoUniformlyOn_iff.mp hu) B⁻¹ (inv_pos.mpr hB)
  filter_upwards [he, hs.tendsto_atTop.eventually hc] with i hi hci
  intro x t hx ht
  have hmem : (x, t) ∈ Metric.closedBall (0 : E × ℝ) R := by
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff, Real.norm_eq_abs]
    constructor
    · exact hx.trans (by dsimp [R]; linarith)
    · exact ht.trans (by dsimp [R]; linarith [norm_nonneg p])
  have herr : |v (s i) (x, t) - (inner ℝ p x + q * t)| ≤ B⁻¹ := by
    have hh := (hi (x, t) hmem).le
    simpa only [Real.dist_eq, hg x t, abs_sub_comm] using hh
  calc
    c (s i) * |v (s i) (x, t) - (inner ℝ p x + q * t)| ≤ B * B⁻¹ :=
      mul_le_mul (hci.trans (le_max_left _ _)) herr (abs_nonneg _) hB.le
    _ = 1 := mul_inv_cancel₀ hB.ne'

end Submission.Obl.iharm_bad_fit_nonaffine_limit
