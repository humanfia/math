-- Integrated from this LOT tree, o005/x0093, commit dc20e737,
-- Narrow/Menu/ProfileClipping.lean; prior attribution follows.
-- Adapted from this LOT tree, o209/x0827, commit 836a8e09b1fa10010689216802470fd22a0464fe.
-- Source: Submission/Obl/br3_rw_point_excess_supercritical_window_gain_narrow/Menu/ProfileClipping.lean.
-- Existing provenance is retained; owned module/namespace prefix changes.
-- Ported (inlined) from this LOT tree: o005, session x0114, branch x0114 at commit a9ada096,
-- file Submission/Obl/br3_ren_wang/ProfileClipping.lean; only the module/namespace prefix Submission.Obl.br3_ren_wang was renamed to
-- Submission.Obl.br3_ren_wang.Narrow.Menu. Its own provenance notes below are kept as they were.
import Mathlib

/-!
An approximate original point profile can be clipped to have the exact
lower chord and terminal value. The clipping preserves its Lipschitz
bound and changes it by only the original error. No concavity is added.
-/

set_option autoImplicit false

namespace Submission.Obl.br3_ren_wang.Narrow.Menu.ProfileClipping

noncomputable def clip (d : ℝ) (h : ℝ → ℝ) (t : ℝ) : ℝ :=
  min d (max (d * t) (h t))

theorem clip_zero {d : ℝ} {h : ℝ → ℝ} (hd : 0 ≤ d) (hzero : h 0 = 0) :
    clip d h 0 = 0 := by simp only [clip, hzero, mul_zero, max_self, min_eq_right hd]

theorem clip_one (d : ℝ) (h : ℝ → ℝ) : clip d h 1 = d := by
  simp only [clip, mul_one, min_eq_left (le_max_left _ _)]

theorem lower_chord {d t : ℝ} {h : ℝ → ℝ} (hd : 0 ≤ d)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) : d * t ≤ clip d h t := by
  exact le_min (by nlinarith only [ht.2, hd]) (le_max_left _ _)

/-- The original lower-chord error and upper terminal error suffice
for a uniform approximation; no regularity of the errors is assumed. -/
theorem clip_close {d ε t : ℝ} {h : ℝ → ℝ} (hε : 0 ≤ ε)
    (hlower : d * t - ε ≤ h t) (hupper : h t ≤ d + ε) :
    |clip d h t - h t| ≤ ε := by
  have hlo : h t - ε ≤ clip d h t :=
    le_min (by linarith only [hupper])
      ((show h t - ε ≤ h t by linarith only [hε]).trans (le_max_right _ _))
  have hhi : clip d h t ≤ h t + ε :=
    (min_le_right _ _).trans (max_le (by linarith only [hlower])
      (by linarith only [hε]))
  exact abs_le.mpr ⟨by linarith only [hlo], by linarith only [hhi]⟩

/-- Clipping a two-Lipschitz point profile preserves that bound. -/
theorem clip_lipschitz {d : ℝ} {h : ℝ → ℝ}
    (hd : 0 ≤ d) (hd2 : d ≤ 2)
    (hlip : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      |h x - h y| ≤ 2 * |x - y|) :
    ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      |clip d h x - clip d h y| ≤ 2 * |x - y| := by
  intro x hx y hy
  have hline : |d * x - d * y| ≤ 2 * |x - y| := by
    rw [← mul_sub, abs_mul, abs_of_nonneg hd]
    exact mul_le_mul_of_nonneg_right hd2 (abs_nonneg _)
  have hm := (abs_max_sub_max_le_max (d * x) (h x) (d * y) (h y)).trans
    (max_le hline (hlip x hx y hy))
  have hn := abs_min_sub_min_le_max d (max (d * x) (h x)) d (max (d * y) (h y))
  dsimp only [clip]
  refine hn.trans (max_le ?_ hm)
  simp only [sub_self, abs_zero]
  positivity

/-- The excess of a clipped point profile is four-Lipschitz, uniformly
over the point dimension in the planar range. -/
theorem clipped_excess_lipschitz {d : ℝ} {h : ℝ → ℝ}
    (hd : 0 ≤ d) (hd2 : d ≤ 2)
    (hlip : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      |h x - h y| ≤ 2 * |x - y|) :
    ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      |(clip d h x - d * x) - (clip d h y - d * y)| ≤ 4 * |x - y| := by
  intro x hx y hy
  have hp := clip_lipschitz hd hd2 hlip x hx y hy
  have hline : |d * (x - y)| ≤ 2 * |x - y| := by
    rw [abs_mul, abs_of_nonneg hd]
    exact mul_le_mul_of_nonneg_right hd2 (abs_nonneg _)
  have hh := abs_sub (clip d h x - clip d h y) (d * (x - y))
  have he : (clip d h x - clip d h y) - d * (x - y) =
      (clip d h x - d * x) - (clip d h y - d * y) := by ring
  rw [he] at hh
  linarith only [hh, hp, hline]

end Submission.Obl.br3_ren_wang.Narrow.Menu.ProfileClipping
