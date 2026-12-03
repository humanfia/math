-- Integrated from this LOT tree, o005/x0093, commit dc20e737,
-- Narrow/Menu/CompleteProfileMenu.lean; prior attribution follows.
-- Adapted from this LOT tree, o209/x0827, commit 836a8e09b1fa10010689216802470fd22a0464fe.
-- Source: Submission/Obl/br3_rw_point_excess_supercritical_window_gain_narrow/Menu/CompleteProfileMenu.lean.
-- Existing provenance is retained; owned module/namespace prefix changes.
-- Ported (inlined) from this LOT tree: o005, session x0114, branch x0114 at commit a9ada096,
-- file Submission/Obl/br3_ren_wang/CompleteProfileMenu.lean; only the module/namespace prefix Submission.Obl.br3_ren_wang was renamed to
-- Submission.Obl.br3_ren_wang.Narrow.Menu. Its own provenance notes below are kept as they were.
import Submission.Obl.br3_ren_wang.Narrow.Menu.TerminalPositiveRootMenu
import Submission.Obl.br3_ren_wang.Narrow.Menu.RootFlatWindow
import Submission.Obl.br3_ren_wang.Narrow.Menu.ControlledPointWindowCost

/-!
Every nonflat exact point/pencil profile pair has either a genuine
five-branch terminal scalar gain or a controlled B point window.
All scalar gains and window dimensions retain their actual clocks.
No geometric realization or uniformity over finite profiles is asserted.
-/
set_option autoImplicit false

namespace Submission.Obl.br3_ren_wang.Narrow.Menu.ProfileFunctional

open Submission.Obl.br3_ren_wang.Narrow.Menu.AngularBudgetSelection

/-- A terminal scalar menu together with the point contact needed to
prefix its realization by an ordinary baseline window. -/
def TerminalRootProfileGainMenu (h g : ℝ → ℝ) (s d γ K θ : ℝ) : Prop :=
  ∃ L : ℝ, 0 < L ∧ min (θ / (2 * K)) 1 ≤ L ∧ L ≤ 1 ∧
    h (1 - L) = d * (1 - L) ∧
    RootProfileGainMenu
      (fun t => (h (1 - L + L * t) - h (1 - L)) / L)
      (fun t => g (L * t) / L) s d γ

/-- Complete exact scalar alternative. The sixth branch has a whole
controlled point chord and an explicit positive joined-window gain.
Its B allowance and B gain may be fixed before the profiles are given. -/
theorem complete_exact_profile_menu
    {h g : ℝ → ℝ} {s d γ K θ ε eB : ℝ}
    (hs : 0 < s) (hγ : 0 < γ) (hsd : s ≤ d) (hds : d + s ≤ 2)
    (hK : 0 < K) (hθ : 0 < θ) (hε : 0 < ε) (heB : 0 < eB) (hεB : ε ≤ eB)
    (profiles : ExactProfilePair h g s d K)
    (hexcess : ∃ x ∈ Set.Icc (0 : ℝ) 1, d * x + θ ≤ h x) :
    TerminalRootProfileGainMenu h g s d γ K θ ∨
      ControlledPointWindowGain h s d γ ε eB := by
  by_cases hgain : ScalarProfileGain h g s d γ
  · left
    refine ⟨1, zero_lt_one, min_le_right _ _, le_rfl, ?_, ?_⟩
    · simpa only [sub_self, mul_zero] using profiles.point_zero
    · apply Or.inl
      simpa only [sub_self, one_mul, zero_add, profiles.point_zero, sub_zero, div_one] using hgain
  obtain ⟨L, hL, hLθ, hL1, hprofiles, _hG1, hstrict, hno⟩ :=
    strict_component_of_no_gain hs hγ hsd hds hK hθ profiles hexcess hgain
  let a := 1 - L
  let H := fun t : ℝ => (h (a + L * t) - h a) / L
  let G := fun t : ℝ => g (L * t) / L
  change ExactProfilePair H G s d K at hprofiles
  change (∀ t ∈ Set.Ioo (0 : ℝ) 1, d * t < H t ∧ s * t < G t) at hstrict
  change ¬ ScalarProfileGain H G s d γ at hno
  have ha : 0 ≤ a := sub_nonneg.mpr hL1
  have haL : a + L = 1 := by dsimp only [a]; ring
  have hcontact : h a = d * a := by
    have hh := hprofiles.point_one
    change (h (a + L * 1) - h a) / L = d at hh
    rw [mul_one, haL, profiles.point_one] at hh
    have hh' := (div_eq_iff hL.ne').mp hh
    dsimp only [a]
    nlinarith only [hh']
  have hupper : ∀ t ∈ Set.Icc (0 : ℝ) 1, G t ≤ t := by
    intro t ht
    have hh := hprofiles.pencil_inc 0 ⟨le_rfl, zero_le_one⟩ t ht ht.1
    simpa only [hprofiles.pencil_zero, sub_zero] using hh
  have hsA : s ≤ sSup (rootSlopes G) := le_csSup (rootSlopes_bddAbove hupper)
    (show s ∈ rootSlopes G from ⟨1, zero_lt_one, le_rfl, hprofiles.pencil_base⟩)
  by_cases hflat : sSup (rootSlopes G) = s
  · right
    obtain ⟨ell, hell, hell1, _hellR, hwindow⟩ :=
      exists_root_flat_window_of_no_gain hs hγ hsd hds hK.le hε zero_lt_one
        hprofiles (fun t ht => (hstrict t ht).2) hflat hno
    let c := L * ell
    have hc : 0 < c := mul_pos hL hell
    have hac : a + c < 1 := by
      have hh := mul_lt_mul_of_pos_left hell1 hL
      dsimp only [c]
      nlinarith only [hh, haL]
    apply controlledPointWindowGain_of_flat_window hγ hsd hds hε.le heB hεB ha hc hac
      profiles.point_zero profiles.point_base hcontact
    intro t ht
    have ht' : t / L ∈ Set.Icc (0 : ℝ) ell :=
      ⟨div_nonneg ht.1 hL.le, (div_le_iff₀ hL).mpr (by simpa only [c, mul_comm] using ht.2)⟩
    have hh := hwindow (t / L) ht'
    have heq : H (t / L) - d * (t / L) = (h (a + t) - d * (a + t)) / L := by
      dsimp only [H]
      rw [hcontact]
      field_simp
      <;> ring
    rw [heq] at hh
    exact ⟨by simpa only [zero_mul] using (le_div_iff₀ hL).mp hh.1,
      by have hh' := (div_le_iff₀ hL).mp hh.2
         dsimp only [c]
         nlinarith only [hh']⟩
  · left
    refine ⟨L, hL, hLθ, hL1, hcontact, ?_⟩
    exact rootProfileGainMenu_of_positive_root hs hγ hsd hds hK.le
      hprofiles.point_zero hprofiles.point_one hprofiles.point_base hprofiles.point_lip
      hprofiles.pencil_zero hprofiles.pencil_cont hprofiles.pencil_base hupper
      (fun t ht => (hstrict t ht).2) (lt_of_le_of_ne hsA (Ne.symm hflat))

end Submission.Obl.br3_ren_wang.Narrow.Menu.ProfileFunctional
