-- Integrated from this LOT tree, o005/x0093, commit dc20e737,
-- Narrow/Menu/WindowClockStability.lean; prior attribution follows.
-- Adapted from this LOT tree, o209/x0827, commit 836a8e09b1fa10010689216802470fd22a0464fe.
-- Source: Submission/Obl/br3_rw_point_excess_supercritical_window_gain_narrow/Menu/WindowClockStability.lean.
-- Existing provenance is retained; owned module/namespace prefix changes.
-- Ported (inlined) from this LOT tree: o005, session x0114, branch x0114 at commit 8fef10cb,
-- file Submission/Obl/br3_ren_wang/WindowClockStability.lean; only the module/namespace prefix Submission.Obl.br3_ren_wang was renamed to
-- Submission.Obl.br3_ren_wang.Narrow.Menu. Its own provenance notes below are kept as they were.
import Submission.Obl.br3_ren_wang.Narrow.Menu.ControlledWindowStability

/-! Cost and cut comparisons for nearby ordinary window clocks. -/
set_option autoImplicit false

namespace Submission.Obl.br3_ren_wang.Narrow.Menu.ProfileFunctional

/-- Nearby profile observations remain close when their clocks move. -/
theorem profile_observation_close {h h' : ℝ → ℝ} {δ K x y : ℝ}
    (hK : 0 ≤ K)
    (hclose : ∀ t ∈ Set.Icc (0 : ℝ) 1, |h' t - h t| ≤ δ)
    (hlip : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ v ∈ Set.Icc (0 : ℝ) 1,
      |h u - h v| ≤ K * |u - v|)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1)
    (hxy : |x - y| ≤ δ) : |h' x - h y| ≤ (1 + K) * δ := by
  have hh := (hlip x hx y hy).trans (mul_le_mul_of_nonneg_left hxy hK)
  have ht := (abs_sub_le (h' x) (h x) (h y)).trans (add_le_add (hclose x hx) hh)
  nlinarith only [ht]

/-- A point cut in a nearby head can be clamped to the old head. -/
theorem head_cut_close {a A x δ : ℝ} (hx : x ≤ A) (hAa : |A - a| ≤ δ) :
    |x - min x a| ≤ δ := by
  have hδ : 0 ≤ δ := (abs_nonneg _).trans hAa
  by_cases hxa : x ≤ a
  · simpa only [min_eq_left hxa, sub_self, abs_zero] using hδ
  · rw [min_eq_right (le_of_not_ge hxa), abs_of_nonneg (by linarith only [hxa])]
    have hh := (abs_le.mp hAa).2
    linarith only [hx, hh]

/-- A point cut in a nearby tail can be clamped to the old tail. -/
theorem tail_cut_close {b B x δ : ℝ} (hx : B ≤ x) (hBb : |B - b| ≤ δ) :
    |x - max x b| ≤ δ := by
  have hδ : 0 ≤ δ := (abs_nonneg _).trans hBb
  by_cases hbx : b ≤ x
  · simpa only [max_eq_left hbx, sub_self, abs_zero] using hδ
  · rw [max_eq_right (le_of_not_ge hbx), abs_of_nonpos (by linarith only [hbx])]
    have hh := (abs_le.mp hBb).1
    linarith only [hx, hh]

/-- Both endpoints and both cuts may move. The old point profile alone
needs a Lipschitz bound; the new profile only needs to be uniformly close. -/
theorem windowCost_close_with_clocks
    {h h' : ℝ → ℝ} {δ K k a b p q A B P Q : ℝ}
    (hK : 0 ≤ K)
    (hclose : ∀ t ∈ Set.Icc (0 : ℝ) 1, |h' t - h t| ≤ δ)
    (hlip : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ v ∈ Set.Icc (0 : ℝ) 1,
      |h u - h v| ≤ K * |u - v|)
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hq : q ∈ Set.Icc (0 : ℝ) 1) (hA : A ∈ Set.Icc (0 : ℝ) 1)
    (hP : P ∈ Set.Icc (0 : ℝ) 1) (hQ : Q ∈ Set.Icc (0 : ℝ) 1)
    (hAa : |A - a| ≤ δ) (hBb : |B - b| ≤ δ)
    (hPp : |P - p| ≤ δ) (hQq : |Q - q| ≤ δ) :
    |windowCost h' k A B P Q - windowCost h k a b p q| ≤
      (2 * K + 2 * |k| + 4) * δ := by
  have hda := abs_le.mp (profile_observation_close hK hclose hlip hA ha hAa)
  have hdp := abs_le.mp (profile_observation_close hK hclose hlip hP hp hPp)
  have hdq := abs_le.mp (profile_observation_close hK hclose hlip hQ hq hQq)
  have hdelta : 0 ≤ δ := (abs_nonneg _).trans hAa
  have hlen : |Q - P - (q - p)| ≤ 2 * δ := by
    have hpp := abs_le.mp hPp
    have hqq := abs_le.mp hQq
    rw [abs_le]
    constructor <;> linarith only [hpp.1, hpp.2, hqq.1, hqq.2]
  have hangle : |k * (Q - P - (q - p))| ≤ 2 * |k| * δ := by
    rw [abs_mul]
    have hh := mul_le_mul_of_nonneg_left hlen (abs_nonneg k)
    nlinarith only [hh]
  have hang := abs_le.mp hangle
  have hbb := abs_le.mp hBb
  have hqq := abs_le.mp hQq
  unfold windowCost
  rw [abs_le]
  constructor <;> nlinarith only [hda.1, hda.2, hdp.1, hdp.2, hdq.1, hdq.2,
    hang.1, hang.2, hbb.1, hbb.2, hqq.1, hqq.2]

end Submission.Obl.br3_ren_wang.Narrow.Menu.ProfileFunctional
