-- Integrated from this LOT tree, o005/x0093, commit dc20e737,
-- Narrow/Menu/TerminalPositiveRootMenu.lean; prior attribution follows.
-- Adapted from this LOT tree, o209/x0827, commit 836a8e09b1fa10010689216802470fd22a0464fe.
-- Source: Submission/Obl/br3_rw_point_excess_supercritical_window_gain_narrow/Menu/TerminalPositiveRootMenu.lean.
-- Existing provenance is retained; owned module/namespace prefix changes.
-- Ported (inlined) from this LOT tree: o005, session x0114, branch x0114 at commit a9ada096,
-- file Submission/Obl/br3_ren_wang/TerminalPositiveRootMenu.lean; only the module/namespace prefix Submission.Obl.br3_ren_wang was renamed to
-- Submission.Obl.br3_ren_wang.Narrow.Menu. Its own provenance notes below are kept as they were.
import Submission.Obl.br3_ren_wang.Narrow.Menu.PositiveRootProfileMenu
import Submission.Obl.br3_ren_wang.Narrow.Menu.StrictComponentReduction
import Submission.Obl.br3_ren_wang.Narrow.Menu.RootSlopeRescaling

/-!
Every nonflat exact pair with an improved root pencil exponent has a
five-branch scalar gain on a terminal component of controlled length.
The remaining qualitative obstruction is therefore a root-flat profile.
Geometric assembly and uniform approximate profiles remain separate.
-/
set_option autoImplicit false

namespace Submission.Obl.br3_ren_wang.Narrow.Menu.ProfileFunctional

open Submission.Obl.br3_ren_wang.Narrow.Menu.AngularBudgetSelection

/-- Interior contacts are allowed in the original profiles. The entire
root-improvement case is reduced to one terminal component whose length
is bounded below independently of the particular contact grid. -/
theorem terminal_menu_of_positive_root
    {h g : ℝ → ℝ} {s d γ K θ : ℝ}
    (hs : 0 < s) (hγ : 0 < γ) (hsd : s ≤ d) (hds : d + s ≤ 2)
    (hK : 0 < K) (hθ : 0 < θ) (profiles : ExactProfilePair h g s d K)
    (hexcess : ∃ x ∈ Set.Icc (0 : ℝ) 1, d * x + θ ≤ h x)
    (hsA : s < sSup (rootSlopes g)) :
    ∃ L : ℝ, 0 < L ∧ min (θ / (2 * K)) 1 ≤ L ∧ L ≤ 1 ∧
      RootProfileGainMenu
        (fun t => (h (1 - L + L * t) - h (1 - L)) / L)
        (fun t => g (L * t) / L) s d γ := by
  by_contra hnot
  have hno (L : ℝ) (hL : 0 < L) (hLδ : min (θ / (2 * K)) 1 ≤ L) (hL1 : L ≤ 1) :
      ¬ RootProfileGainMenu
        (fun t => (h (1 - L + L * t) - h (1 - L)) / L)
        (fun t => g (L * t) / L) s d γ :=
    fun hgain => hnot ⟨L, hL, hLδ, hL1, hgain⟩
  have hnoScalar : ¬ ScalarProfileGain h g s d γ := by
    intro hgain
    apply hno 1 zero_lt_one (min_le_right _ _) le_rfl
    apply Or.inl
    simpa only [sub_self, one_mul, zero_add, profiles.point_zero, sub_zero, div_one] using hgain
  obtain ⟨L, hL, hLδ, hL1, hprofiles, _hG1, hstrict, _hnoScalar⟩ :=
    strict_component_of_no_gain hs hγ hsd hds hK hθ profiles hexcess hnoScalar
  have hupper : ∀ t ∈ Set.Icc (0 : ℝ) 1, g (L * t) / L ≤ t := by
    intro t ht
    have hh := hprofiles.pencil_inc 0 ⟨le_rfl, zero_le_one⟩ t ht ht.1
    simpa only [hprofiles.pencil_zero, sub_zero] using hh
  have hsA' : s < sSup (rootSlopes (fun t => g (L * t) / L)) := by
    rwa [rootSlopes_rescaling hL hL1]
  have hgain := rootProfileGainMenu_of_positive_root hs hγ hsd hds hK.le
    hprofiles.point_zero hprofiles.point_one hprofiles.point_base hprofiles.point_lip
    hprofiles.pencil_zero hprofiles.pencil_cont hprofiles.pencil_base hupper
    (fun t ht => (hstrict t ht).2) hsA'
  exact hno L hL hLδ hL1 hgain

/-- All exact nonflat pairs admit the terminal five-branch menu unless
the best root pencil exponent is precisely the original baseline. -/
theorem terminal_menu_or_root_flat
    {h g : ℝ → ℝ} {s d γ K θ : ℝ}
    (hs : 0 < s) (hγ : 0 < γ) (hsd : s ≤ d) (hds : d + s ≤ 2)
    (hK : 0 < K) (hθ : 0 < θ) (profiles : ExactProfilePair h g s d K)
    (hexcess : ∃ x ∈ Set.Icc (0 : ℝ) 1, d * x + θ ≤ h x) :
    sSup (rootSlopes g) = s ∨
      ∃ L : ℝ, 0 < L ∧ min (θ / (2 * K)) 1 ≤ L ∧ L ≤ 1 ∧
        RootProfileGainMenu
          (fun t => (h (1 - L + L * t) - h (1 - L)) / L)
          (fun t => g (L * t) / L) s d γ := by
  by_cases heq : sSup (rootSlopes g) = s
  · exact Or.inl heq
  · have hupper : ∀ t ∈ Set.Icc (0 : ℝ) 1, g t ≤ t := by
      intro t ht
      have hh := profiles.pencil_inc 0 ⟨le_rfl, zero_le_one⟩ t ht ht.1
      simpa only [profiles.pencil_zero, sub_zero] using hh
    have hsA : s ≤ sSup (rootSlopes g) := le_csSup (rootSlopes_bddAbove hupper)
      (show s ∈ rootSlopes g from ⟨1, zero_lt_one, le_rfl, profiles.pencil_base⟩)
    exact Or.inr (terminal_menu_of_positive_root hs hγ hsd hds hK hθ profiles hexcess
      (lt_of_le_of_ne hsA (Ne.symm heq)))

end Submission.Obl.br3_ren_wang.Narrow.Menu.ProfileFunctional
