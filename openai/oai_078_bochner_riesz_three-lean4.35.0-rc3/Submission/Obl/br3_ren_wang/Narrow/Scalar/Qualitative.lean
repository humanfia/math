-- Integrated from this LOT tree, o005/x0093, commit dc20e737,
-- Narrow/Scalar/Qualitative.lean; prior attribution follows.
-- Adapted from this LOT tree, o209/x0827, commit 836a8e09b1fa10010689216802470fd22a0464fe.
-- Source: Submission/Obl/br3_rw_point_excess_supercritical_window_gain_narrow/Scalar/Qualitative.lean.
-- Existing provenance is retained; owned module/namespace prefix changes.
import Submission.Obl.br3_ren_wang.Narrow.Scalar.Terminal

/-!
# The qualitative scalar selection for exact continuum profiles

Own code of session x0827 (o209). Every exact continuum profile pair with point excess `θ`
(`ContProfile`) has a strict gain in one of three shapes:

* `S1Gain`: a soft head followed by a full tube;
* `S2Gain`: soft, a full middle window, soft;
* o005/x0114's controlled B window (`ControlledPointWindowGain`).

The proof applies o005/x0114's `complete_exact_profile_menu` (ported in `Menu/`). The root menu
is sorted into S1/S2 by `shapes_of_rootMenu`, and the terminal rescaling is undone by
`terminal_s1` / `terminal_s2`.
-/

namespace Submission.Obl.br3_ren_wang.Narrow.Scalar

namespace M
export Submission.Obl.br3_ren_wang.Narrow.Menu.ProfileFunctional
  (ExactProfilePair ControlledPointWindowGain TerminalRootProfileGainMenu
    complete_exact_profile_menu)
end M

theorem ContProfile.abs_F_sub_le {s d θ : ℝ} {H F : ℝ → ℝ} (hp : ContProfile s d θ H F)
    {x y : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    |F x - F y| ≤ |x - y| := by
  rcases le_total x y with hxy | hyx
  · have h1 := hp.f_lip x y hx0 hxy hy1
    have h2 := hp.f_mono x y hx0 hxy hy1
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h2), abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr hxy)]
    exact h1
  · have h1 := hp.f_lip y x hy0 hyx hx1
    have h2 := hp.f_mono y x hy0 hyx hx1
    rw [abs_of_nonneg (sub_nonneg.mpr h2), abs_of_nonneg (sub_nonneg.mpr hyx)]
    exact h1

/-- A continuum profile is an exact profile pair of o005/x0114 with Lipschitz constant `2`. -/
theorem ContProfile.exactProfilePair {s d θ : ℝ} {H F : ℝ → ℝ} (hp : ContProfile s d θ H F)
    (hd0 : 0 ≤ d) (hd2 : d ≤ 2) : M.ExactProfilePair H F s d 2 := by
  refine ⟨hp.h_zero, hp.h_one, fun t ht => hp.h_lower t ht.1 ht.2, ?_, hp.f_zero, ?_,
    fun t ht => hp.f_lower t ht.1 ht.2, ?_⟩
  · intro x hx y hy
    rcases le_total x y with hxy | hyx
    · have h1 := hp.h_lip x y hx.1 hxy hy.2
      have h2 := hp.h_mono x y hx.1 hxy hy.2
      rw [abs_le, abs_of_nonpos (by linarith : x - y ≤ 0)]
      constructor <;> nlinarith
    · have h1 := hp.h_lip y x hy.1 hyx hx.2
      have h2 := hp.h_mono y x hy.1 hyx hx.2
      rw [abs_le, abs_of_nonneg (by linarith : 0 ≤ x - y)]
      constructor <;> nlinarith
  · have hlip : LipschitzOnWith 1 F (Set.Icc (0 : ℝ) 1) := by
      apply LipschitzOnWith.of_dist_le_mul
      intro x hx y hy
      rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul]
      exact hp.abs_F_sub_le hx.1 hx.2 hy.1 hy.2
    exact hlip.continuousOn
  · intro u hu v hv huv
    exact hp.f_lip u v hu.1 huv hv.2

/-- The qualitative scalar selection, in the three shapes. -/
theorem shapes_of_contProfile {s d γ θ ε eB : ℝ} (hs : 0 < s) (hγ : 0 < γ) (hsd : s ≤ d)
    (hds : d + s ≤ 2) (hθ : 0 < θ) (hε : 0 < ε) (heB : 0 < eB) (hεB : ε ≤ eB)
    {H F : ℝ → ℝ} (hprof : ContProfile s d θ H F) :
    S1Gain H F s d γ ∨ S2Gain H F s d γ ∨ M.ControlledPointWindowGain H s d γ ε eB := by
  have hd0 : 0 ≤ d := le_trans hs.le hsd
  have hd2 : d ≤ 2 := by linarith
  have hpair := hprof.exactProfilePair hd0 hd2
  have hexc : ∃ x ∈ Set.Icc (0 : ℝ) 1, d * x + θ ≤ H x := by
    obtain ⟨x, hx0, hx1, hx⟩ := hprof.h_excess
    exact ⟨x, ⟨hx0, hx1⟩, hx⟩
  rcases M.complete_exact_profile_menu hs hγ hsd hds (by norm_num : (0 : ℝ) < 2) hθ hε heB hεB
      hpair hexc with hterm | hB
  · obtain ⟨L, hL, _hLθ, hL1, hcontact, hmenu⟩ := hterm
    have T : TerminalData H s d γ L :=
      ⟨hL, hL1, hprof.h_zero, hcontact, fun t ht => hprof.h_lower t ht.1 ht.2,
        by linarith, by linarith⟩
    have hH0 : (fun t => (H (1 - L + L * t) - H (1 - L)) / L) 0 = 0 := by simp
    have hG0 : (fun t => F (L * t) / L) 0 = 0 := by simp [hprof.f_zero]
    rcases shapes_of_rootMenu hH0 hG0 hmenu with h1 | h2
    · exact Or.inl (terminal_s1 T h1)
    · exact Or.inr (Or.inl (terminal_s2 T h2))
  · exact Or.inr (Or.inr hB)

end Submission.Obl.br3_ren_wang.Narrow.Scalar
