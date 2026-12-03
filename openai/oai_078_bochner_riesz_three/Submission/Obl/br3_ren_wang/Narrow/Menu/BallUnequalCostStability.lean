-- Integrated from this LOT tree, o005/x0093, commit dc20e737,
-- Narrow/Menu/BallUnequalCostStability.lean; prior attribution follows.
-- Adapted from this LOT tree, o209/x0827, commit 836a8e09b1fa10010689216802470fd22a0464fe.
-- Source: Submission/Obl/br3_rw_point_excess_supercritical_window_gain_narrow/Menu/BallUnequalCostStability.lean.
-- Existing provenance is retained; owned module/namespace prefix changes.
-- Ported (inlined) from this LOT tree: o005, session x0114, branch x0114 at commit a9ada096,
-- file Submission/Obl/br3_ren_wang/BallUnequalCostStability.lean; only the module/namespace prefix Submission.Obl.br3_ren_wang was renamed to
-- Submission.Obl.br3_ren_wang.Narrow.Menu. Its own provenance notes below are kept as they were.
import Submission.Obl.br3_ren_wang.Narrow.Menu.BallUnequalPencilCost
import Submission.Obl.br3_ren_wang.Narrow.Menu.ProfileCostStability

set_option autoImplicit false

namespace Submission.Obl.br3_ren_wang.Narrow.Menu.ProfileFunctional

/-- All angular terms cancel from a point-profile perturbation. -/
theorem ballUnequalCost_profile_difference (f h : ℝ → ℝ)
    (kO kC kF a c oP oQ u v p q r z : ℝ) :
    ballUnequalCost f kO kC kF a c oP oQ u v p q r z -
        ballUnequalCost h kO kC kF a c oP oQ u v p q r z =
      ballTubeCost f 0 a c oP oQ u v p q r z -
        ballTubeCost h 0 a c oP oQ u v p q r z := by
  unfold ballUnequalCost ballTubeCost terminalNestedCost unequalNestedCost windowCost
  ring

/-- The complete unequal-pencil cost has the same fourfold sup-norm
point error as the equal-pencil cost. -/
theorem ballUnequalCost_point_close
    {f h : ℝ → ℝ} {η kO kC kF a c oP oQ u v p q r z : ℝ}
    (hclose : ∀ t ∈ Set.Icc (0 : ℝ) 1, |f t - h t| ≤ η)
    (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (hoP : 0 ≤ oP) (hoPQ : oP ≤ oQ) (hoQ : oQ ≤ a)
    (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1 - a - c)
    (hup : u ≤ p) (hpq : p ≤ q) (hq : q ≤ u + c)
    (hvr : v ≤ r) (hrz : r ≤ z) (hz : z ≤ v + c) :
    |ballUnequalCost f kO kC kF a c oP oQ u v p q r z -
      ballUnequalCost h kO kC kF a c oP oQ u v p q r z| ≤ 4 * η := by
  rw [ballUnequalCost_profile_difference]
  exact ballTubeCost_close hclose ha hoP hoPQ hoQ hu huv hv hup hpq hq hvr hrz hz

theorem ballUnequalCost_angle_difference (h : ℝ → ℝ)
    (kO kC kF lO lC lF a c oP oQ u v p q r z : ℝ) :
    ballUnequalCost h kO kC kF a c oP oQ u v p q r z -
        ballUnequalCost h lO lC lF a c oP oQ u v p q r z =
      (kO - lO) * (oQ - oP) +
        (kC - lC) * ((q - p + (z - r)) / 2) + (kF - lF) * (v - u) := by
  unfold ballUnequalCost terminalNestedCost unequalNestedCost windowCost
  ring

/-- Each angular perturbation is charged only on its own actual clock;
the three nonnegative clock weights have total at most one. -/
theorem ballUnequalCost_angle_close
    {h : ℝ → ℝ} {ζ kO kC kF lO lC lF a c oP oQ u v p q r z : ℝ}
    (hζ : 0 ≤ ζ) (hO : |kO - lO| ≤ ζ) (hC : |kC - lC| ≤ ζ)
    (hF : |kF - lF| ≤ ζ)
    (hoP : 0 ≤ oP) (hoPQ : oP ≤ oQ) (hoQ : oQ ≤ a)
    (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1 - a - c)
    (hup : u ≤ p) (hpq : p ≤ q) (hq : q ≤ u + c)
    (hvr : v ≤ r) (hrz : r ≤ z) (hz : z ≤ v + c) :
    |ballUnequalCost h kO kC kF a c oP oQ u v p q r z -
      ballUnequalCost h lO lC lF a c oP oQ u v p q r z| ≤ ζ := by
  have hwO : 0 ≤ oQ - oP := sub_nonneg.mpr hoPQ
  have hwC : 0 ≤ (q - p + (z - r)) / 2 := by linarith only [hpq, hrz]
  have hwF : 0 ≤ v - u := sub_nonneg.mpr huv
  have hw : (oQ - oP) + (q - p + (z - r)) / 2 + (v - u) ≤ 1 := by
    linarith only [hoP, hoQ, hu, hv, hup, hq, hvr, hz]
  have ho := abs_le.mp hO
  have hc := abs_le.mp hC
  have hf := abs_le.mp hF
  have hsum := mul_le_mul_of_nonneg_left hw hζ
  rw [ballUnequalCost_angle_difference, abs_le]
  constructor
  · have ho' := mul_le_mul_of_nonneg_right ho.1 hwO
    have hc' := mul_le_mul_of_nonneg_right hc.1 hwC
    have hf' := mul_le_mul_of_nonneg_right hf.1 hwF
    nlinarith only [ho', hc', hf', hsum]
  · have ho' := mul_le_mul_of_nonneg_right ho.2 hwO
    have hc' := mul_le_mul_of_nonneg_right hc.2 hwC
    have hf' := mul_le_mul_of_nonneg_right hf.2 hwF
    nlinarith only [ho', hc', hf', hsum]

/-- Simultaneous actual point and angular approximation costs at most
four times the point error plus one angular error. -/
theorem ballUnequalCost_close
    {f h : ℝ → ℝ} {η ζ kO kC kF lO lC lF a c oP oQ u v p q r z : ℝ}
    (hclose : ∀ t ∈ Set.Icc (0 : ℝ) 1, |f t - h t| ≤ η)
    (hζ : 0 ≤ ζ) (hO : |kO - lO| ≤ ζ) (hC : |kC - lC| ≤ ζ)
    (hF : |kF - lF| ≤ ζ) (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (hoP : 0 ≤ oP) (hoPQ : oP ≤ oQ) (hoQ : oQ ≤ a)
    (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1 - a - c)
    (hup : u ≤ p) (hpq : p ≤ q) (hq : q ≤ u + c)
    (hvr : v ≤ r) (hrz : r ≤ z) (hz : z ≤ v + c) :
    |ballUnequalCost f kO kC kF a c oP oQ u v p q r z -
      ballUnequalCost h lO lC lF a c oP oQ u v p q r z| ≤ 4 * η + ζ := by
  have hp := ballUnequalCost_point_close hclose ha hoP hoPQ hoQ hu huv hv
    hup hpq hq hvr hrz hz (kO := kO) (kC := kC) (kF := kF)
  have hk := ballUnequalCost_angle_close hζ hO hC hF hoP hoPQ hoQ hu huv hv
    hup hpq hq hvr hrz hz (h := h)
  exact (abs_sub_le _ _ _).trans (add_le_add hp hk)

end Submission.Obl.br3_ren_wang.Narrow.Menu.ProfileFunctional
