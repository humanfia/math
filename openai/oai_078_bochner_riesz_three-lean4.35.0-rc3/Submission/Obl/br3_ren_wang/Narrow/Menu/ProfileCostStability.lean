-- Integrated from this LOT tree, o005/x0093, commit dc20e737,
-- Narrow/Menu/ProfileCostStability.lean; prior attribution follows.
-- Adapted from this LOT tree, o209/x0827, commit 836a8e09b1fa10010689216802470fd22a0464fe.
-- Source: Submission/Obl/br3_rw_point_excess_supercritical_window_gain_narrow/Menu/ProfileCostStability.lean.
-- Existing provenance is retained; owned module/namespace prefix changes.
-- Ported (inlined) from this LOT tree: o005, session x0114, branch x0114 at commit a9ada096,
-- file Submission/Obl/br3_ren_wang/ProfileCostStability.lean; only the module/namespace prefix Submission.Obl.br3_ren_wang was renamed to
-- Submission.Obl.br3_ren_wang.Narrow.Menu. Its own provenance notes below are kept as they were.
import Submission.Obl.br3_ren_wang.Narrow.Menu.ContactProfileCost
import Submission.Obl.br3_ren_wang.Narrow.Menu.ProfileClipping

/-!
Stability of the complete outer-ball and tube cost. The point profile
enters through four averaged positive observations and the two actual
roots. Uniform point-profile errors cost at most four times their size.
-/

set_option autoImplicit false

namespace Submission.Obl.br3_ren_wang.Narrow.Menu.ProfileFunctional

theorem ballTubeCost_difference (f h : ℝ → ℝ)
    (k a c oP oQ u v p q r z : ℝ) :
    ballTubeCost f k a c oP oQ u v p q r z -
        ballTubeCost h k a c oP oQ u v p q r z =
      ((f oP - h oP) + (f oQ - h oQ)) / 2 - (f 0 - h 0) +
        ((f (a + p) - h (a + p)) + (f (a + q) - h (a + q)) +
          (f (a + r) - h (a + r)) + (f (a + z) - h (a + z))) / 4 -
        (f a - h a) := by
  unfold ballTubeCost terminalNestedCost unequalNestedCost windowCost
  ring

/-- The full actual cut cost is stable under bounded errors in the
original point profile, without any concavity assumption. -/
theorem ballTubeCost_close {f h : ℝ → ℝ} {ε k a c oP oQ u v p q r z : ℝ}
    (hclose : ∀ t ∈ Set.Icc (0 : ℝ) 1, |f t - h t| ≤ ε)
    (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (hoP : 0 ≤ oP) (hoPQ : oP ≤ oQ) (hoQ : oQ ≤ a)
    (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1 - a - c)
    (hup : u ≤ p) (hpq : p ≤ q) (hq : q ≤ u + c)
    (hvr : v ≤ r) (hrz : r ≤ z) (hz : z ≤ v + c) :
    |ballTubeCost f k a c oP oQ u v p q r z -
      ballTubeCost h k a c oP oQ u v p q r z| ≤ 4 * ε := by
  have h0 := abs_le.mp (hclose 0 ⟨le_rfl, zero_le_one⟩)
  have ha' := abs_le.mp (hclose a ha)
  have hop := abs_le.mp (hclose oP ⟨hoP, hoPQ.trans (hoQ.trans ha.2)⟩)
  have hoq := abs_le.mp (hclose oQ ⟨hoP.trans hoPQ, hoQ.trans ha.2⟩)
  have hp := abs_le.mp (hclose (a + p) ⟨by linarith [ha.1], by linarith⟩)
  have hq' := abs_le.mp (hclose (a + q) ⟨by linarith [ha.1], by linarith⟩)
  have hr := abs_le.mp (hclose (a + r) ⟨by linarith [ha.1], by linarith⟩)
  have hz' := abs_le.mp (hclose (a + z) ⟨by linarith [ha.1], by linarith⟩)
  rw [ballTubeCost_difference, abs_le]
  constructor <;> linarith only [h0.1, h0.2, ha'.1, ha'.2, hop.1, hop.2,
    hoq.1, hoq.2, hp.1, hp.2, hq'.1, hq'.2, hr.1, hr.2, hz'.1, hz'.2]

/-- The contact-clock outer-ball selection remains uniform for actual
profiles with small lower-chord and terminal errors. The error tolerance
is fixed before the cut clock and the original profile. -/
theorem exists_outer_ball_gain_approximate
    {d k ζ θ c₀ : ℝ} (hd : 0 ≤ d) (hd2 : d ≤ 2)
    (hA : 0 ≤ d / 2 - k) (hB : 0 ≤ 1 - d / 2 - k)
    (hζ : 0 < ζ) (hζA : ζ ≤ d / 2 - k) (hζB : ζ ≤ (1 - d / 2 - k) / 2)
    (hθ : 0 < θ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1) :
    ∃ e ℓ η : ℝ, 0 < e ∧ 0 < ℓ ∧ 0 < η ∧
      ∀ c : ℝ, c₀ ≤ c → c ≤ 1 → 4 * c ≤ θ / 4 →
      ∀ h : ℝ → ℝ, h 0 = 0 →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, d * t - η ≤ h t ∧ h t ≤ d + η) →
      (∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
        |h x - h y| ≤ 2 * |x - y|) →
      (∃ x ∈ Set.Icc (0 : ℝ) 1, d * x + θ ≤ h x) →
      ∃ a : ℝ, 0 ≤ a ∧ a + c ≤ 1 ∧ ℓ ≤ 1 - a - c ∧
        ∀ oP oQ u v p q r z : ℝ,
          0 ≤ oP → oP ≤ oQ → oQ ≤ a →
          0 ≤ u → u ≤ v → v ≤ 1 - a - c →
          u ≤ p → p ≤ q → q ≤ u + c →
          v ≤ r → r ≤ z → z ≤ v + c →
          d / 2 + k + e ≤ ballTubeCost h k a c oP oQ u v p q r z := by
  obtain ⟨e, ℓ, he, hℓ, hselect⟩ := exists_outer_ball_gain_on_meshes hA hB
    (show (0 : ℝ) < 4 by norm_num) hζ hζA hζB (half_pos hθ) hc₀ hc₀1
  let η := min (θ / 2) (e / 8)
  have hη : 0 < η := lt_min (by positivity) (by positivity)
  have hηθ : η ≤ θ / 2 := min_le_left _ _
  have hηe : η ≤ e / 8 := min_le_right _ _
  refine ⟨e / 2, ℓ, η, half_pos he, hℓ, hη, ?_⟩
  intro c hcc hc1 hmesh h hzero happrox hlip hexcess
  let f := Submission.Obl.br3_ren_wang.Narrow.Menu.ProfileClipping.clip d h
  have hfzero : f 0 = 0 := Submission.Obl.br3_ren_wang.Narrow.Menu.ProfileClipping.clip_zero hd hzero
  have hfone : f 1 = d := Submission.Obl.br3_ren_wang.Narrow.Menu.ProfileClipping.clip_one d h
  have hfbase : ∀ t ∈ Set.Icc (0 : ℝ) 1, d * t ≤ f t :=
    fun _ ht => Submission.Obl.br3_ren_wang.Narrow.Menu.ProfileClipping.lower_chord hd ht
  have hflip := Submission.Obl.br3_ren_wang.Narrow.Menu.ProfileClipping.clipped_excess_lipschitz hd hd2 hlip
  have hclose : ∀ t ∈ Set.Icc (0 : ℝ) 1, |f t - h t| ≤ η := by
    intro t ht
    exact Submission.Obl.br3_ren_wang.Narrow.Menu.ProfileClipping.clip_close hη.le
      (happrox t ht).1 (happrox t ht).2
  have hfexcess : ∃ x ∈ Set.Icc (0 : ℝ) 1, d * x + θ / 2 ≤ f x := by
    obtain ⟨x, hx, hh⟩ := hexcess
    have hc := (abs_le.mp (hclose x hx)).1
    exact ⟨x, hx, by linarith only [hh, hc, hηθ]⟩
  obtain ⟨a, ha, hac, hremain, hcost⟩ := hselect c hcc hc1
    (by linarith only [hmesh]) f hfzero hfone hfbase hflip hfexcess
  refine ⟨a, ha, hac, hremain, ?_⟩
  intro oP oQ u v p q r z hoP hoPQ hoQ hu huv hv hup hpq hq hvr hrz hz
  have hh := hcost oP oQ u v p q r z hoP hoPQ hoQ hu huv hv hup hpq hq hvr hrz hz
  have hc : 0 ≤ c := (hc₀.trans_le hcc).le
  have hdiff := (le_abs_self (ballTubeCost f k a c oP oQ u v p q r z -
    ballTubeCost h k a c oP oQ u v p q r z)).trans
      (ballTubeCost_close hclose ⟨ha, by linarith only [hac, hc]⟩
        hoP hoPQ hoQ hu huv hv hup hpq hq hvr hrz hz)
  linarith only [hh, hdiff, hηe]

end Submission.Obl.br3_ren_wang.Narrow.Menu.ProfileFunctional
