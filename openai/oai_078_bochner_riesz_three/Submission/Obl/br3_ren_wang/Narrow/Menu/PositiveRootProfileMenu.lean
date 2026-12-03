-- Integrated from this LOT tree, o005/x0093, commit dc20e737,
-- Narrow/Menu/PositiveRootProfileMenu.lean; prior attribution follows.
-- Adapted from this LOT tree, o209/x0827, commit 836a8e09b1fa10010689216802470fd22a0464fe.
-- Source: Submission/Obl/br3_rw_point_excess_supercritical_window_gain_narrow/Menu/PositiveRootProfileMenu.lean.
-- Existing provenance is retained; owned module/namespace prefix changes.
-- Ported (inlined) from this LOT tree: o005, session x0114, branch x0114 at commit a9ada096,
-- file Submission/Obl/br3_ren_wang/PositiveRootProfileMenu.lean; only the module/namespace prefix Submission.Obl.br3_ren_wang was renamed to
-- Submission.Obl.br3_ren_wang.Narrow.Menu. Its own provenance notes below are kept as they were.
import Submission.Obl.br3_ren_wang.Narrow.Menu.CentralRootProfileGain
import Submission.Obl.br3_ren_wang.Narrow.Menu.EndpointRootSelection

/-!
The complete scalar menu when a strict pencil profile has a root
exponent above its baseline. The five branches retain their own genuine
angular certificates. Realization of the classical/endpoint branches
uses their actual incidence rates; this file proves only scalar gains.
-/
set_option autoImplicit false

namespace Submission.Obl.br3_ren_wang.Narrow.Menu.ProfileFunctional

open Submission.Obl.br3_ren_wang.Narrow.Menu.AngularBudgetSelection

/-- The original soft ball/tube, ordinary classical head, classical tube,
ordinary endpoint tail, or endpoint tube. -/
def RootProfileGainMenu (h g : ℝ → ℝ) (s d γ : ℝ) : Prop :=
  ScalarProfileGain h g s d γ ∨ ClassicalHeadGain h g s d γ ∨
    ClassicalTubeGain h g s d γ ∨ EndpointTailGain h g s d γ ∨ EndpointTubeGain h g s d γ

/-- All positive improvements of the pencil root slope are covered. The
coarse saturation cases use the classical or endpoint branch explicitly. -/
theorem rootProfileGainMenu_of_positive_root
    {h g : ℝ → ℝ} {s d γ K : ℝ}
    (hs : 0 < s) (hγ : 0 < γ) (hsd : s ≤ d) (hds : d + s ≤ 2)
    (hK : 0 ≤ K) (hhzero : h 0 = 0) (hhone : h 1 = d)
    (hhbase : ∀ t ∈ Set.Icc (0 : ℝ) 1, d * t ≤ h t)
    (hhlip : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      |(h x - d * x) - (h y - d * y)| ≤ K * |x - y|)
    (hgzero : g 0 = 0) (hgcont : ContinuousOn g (Set.Icc (0 : ℝ) 1))
    (hgbase : ∀ t ∈ Set.Icc (0 : ℝ) 1, s * t ≤ g t)
    (hgupper : ∀ t ∈ Set.Icc (0 : ℝ) 1, g t ≤ t)
    (hgstrict : ∀ t ∈ Set.Ioo (0 : ℝ) 1, s * t < g t)
    (hsA : s < sSup (rootSlopes g)) : RootProfileGainMenu h g s d γ := by
  by_cases hcap : sSup (rootSlopes g) ≤ min d (2 - d) + γ
  · exact Or.inl (scalarGain_of_strict_pencil_central_root hs hγ hsd hds hK hhzero hhbase
      hhlip hgzero hgcont hgbase hgupper hgstrict hsA hcap)
  · have hhigh : min d (2 - d) < sSup (rootSlopes g) := by
      have hh := lt_of_not_ge hcap
      linarith only [hh, hγ]
    by_cases hdA : d < sSup (rootSlopes g)
    · rcases classical_gain_of_root_above_point hs hγ hsd hds hK hhzero hhbase hhlip
        hgzero hgcont hgbase hgupper hgstrict hdA with hhead | htube
      · exact Or.inr (Or.inl hhead)
      · exact Or.inr (Or.inr (Or.inl htube))
    · have hcomp : 2 - d < sSup (rootSlopes g) := by
        by_contra hh
        have hsmall := le_min (le_of_not_gt hdA) (le_of_not_gt hh)
        linarith only [hsmall, hhigh]
      rcases endpoint_gain_of_root_above_complement hs hγ hsd hds hK hhzero hhone hhbase
        hhlip hgzero hgcont hgbase hgupper hgstrict hcomp with htail | htube
      · exact Or.inr (Or.inr (Or.inr (Or.inl htail)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr htube)))

/-- In this menu the only unresolved strict profile case is an unchanged
pencil root exponent. This is not an exclusion of that case. -/
theorem root_eq_baseline_of_no_menu
    {h g : ℝ → ℝ} {s d γ K : ℝ}
    (hs : 0 < s) (hγ : 0 < γ) (hsd : s ≤ d) (hds : d + s ≤ 2)
    (hK : 0 ≤ K) (hhzero : h 0 = 0) (hhone : h 1 = d)
    (hhbase : ∀ t ∈ Set.Icc (0 : ℝ) 1, d * t ≤ h t)
    (hhlip : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      |(h x - d * x) - (h y - d * y)| ≤ K * |x - y|)
    (hgzero : g 0 = 0) (hgcont : ContinuousOn g (Set.Icc (0 : ℝ) 1))
    (hgbase : ∀ t ∈ Set.Icc (0 : ℝ) 1, s * t ≤ g t)
    (hgupper : ∀ t ∈ Set.Icc (0 : ℝ) 1, g t ≤ t)
    (hgstrict : ∀ t ∈ Set.Ioo (0 : ℝ) 1, s * t < g t)
    (hno : ¬ RootProfileGainMenu h g s d γ) : sSup (rootSlopes g) = s := by
  have hsA : s ≤ sSup (rootSlopes g) := le_csSup (rootSlopes_bddAbove hgupper)
    (show s ∈ rootSlopes g from ⟨1, zero_lt_one, le_rfl, hgbase⟩)
  apply le_antisymm _ hsA
  by_contra hh
  exact hno (rootProfileGainMenu_of_positive_root hs hγ hsd hds hK hhzero hhone hhbase hhlip
    hgzero hgcont hgbase hgupper hgstrict (lt_of_not_ge hh))

end Submission.Obl.br3_ren_wang.Narrow.Menu.ProfileFunctional
