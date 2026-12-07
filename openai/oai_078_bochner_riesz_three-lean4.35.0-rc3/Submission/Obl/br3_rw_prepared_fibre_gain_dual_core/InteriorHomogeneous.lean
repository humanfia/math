/-
Adapted from this LOT tree, o005, session x0114, commit 00d0a13c298df97ae07d05c68ae0ed41bcc29f15.
Source: Submission/Obl/br3_ren_wang/InteriorHomogeneous.lean.
Only the owned module and namespace prefix changes. Existing provenance is retained below.
-/
import Submission.Obl.br3_rw_prepared_fibre_gain_dual_core.NoSmallSlopes
import Submission.Obl.br3_rw_prepared_fibre_gain_dual_core.ABCInput
import Submission.Obl.br3_rw_degree_controlled_collision_localization.Final

namespace Submission.Obl.br3_rw_prepared_fibre_gain_dual_core.SharpInputs

open Submission.Lib.BR3TwoSided

/-- A baseline over the whole strict middle range. Numerical witnesses
may depend on the parameter pair. -/
def SoftWindow (γ : ℝ) : Prop :=
  ∀ s d : ℝ, 0 < s → s < 1 → s < d → d ≤ 2 - s →
    Rate s d ((d + s) / 2 - γ)

/-- Only the strict interior of the original parameter window is used.
This is the source interface supplied by the frozen o189 statement. -/
def InteriorSource : Prop :=
  ∀ κ γ : ℝ, 0 < κ → 0 < γ →
    (∀ s d : ℝ, κ ≤ s → s ≤ 1 - κ → s + κ ≤ d → d ≤ 2 - s →
      Rate s d ((d + s) / 2 - γ)) →
    ∀ s d : ℝ, κ ≤ s → s < 1 - κ → s + κ < d → d < 2 - s →
      γ < (d - s) / 2 → γ ≤ s / 2 →
      ¬ FixedGain s d ((d + s) / 2 - γ) →
        Submission.Obl.br3_rw_degree_controlled_collision_localization.SourceFamily
          s d ((d + s) / 2 - γ)

/-- Named form of the exact o189 input, retaining its two analytic-base
premises. It will be instantiated only from a proved theorem. -/
def InteriorFrozenInput : Prop :=
  (∀ k : ℝ, 0 < k → ∃ e : ℝ, 0 < e ∧
    ∀ s d : ℝ, k ≤ s → s ≤ 1 - k → s + k ≤ d → d ≤ 2 - s →
      Rate s d (s + e)) →
  (∀ s : ℝ, 0 < s → s < 1 → Rate s (2 - s) 1) → InteriorSource

/-- The epsilon and endpoint premises of the source interface have
already been accepted elsewhere in the tree. -/
theorem interior_source_of_frozen (h : InteriorFrozenInput) : InteriorSource := by
  apply h
  · intro k hk
    obtain ⟨e, he, hrate⟩ := uniform_epsilon_incidence hk
    exact ⟨e, he, fun s d hs hs1 hsd hd =>
      incidence_iff_two_sided_rate.mp (hrate s d hs hs1 hsd hd)⟩
  · intro s hs hs1
    exact incidence_iff_two_sided_rate.mp (critical_incidence hs hs1)

/-- A global soft baseline allows the interior source to be used at
every strict middle pair, by choosing a smaller window around that pair.
The accepted localization and chart exclusions then give a homogeneous gain. -/
theorem homogeneous_gain_of_interior
    (hinterior : InteriorSource)
    (hABC : Submission.Obl.br3_rw_two_scale_projection_exclusion.WeightedABC)
    {γ s d : ℝ} (hγ : 0 < γ) (hsoft : SoftWindow γ)
    (hs : 0 < s) (hs1 : s < 1) (hd : d < 2 - s)
    (hgap : γ < (d - s) / 2) (hγs : γ ≤ s / 2) :
    FixedGain s d ((d + s) / 2 - γ) := by
  classical
  have hsd : s < d := by linarith
  let κ := min s (min (1 - s) (d - s)) / 2
  have hmin : 0 < min s (min (1 - s) (d - s)) :=
    lt_min hs (lt_min (by linarith) (by linarith))
  have hκ : 0 < κ := half_pos hmin
  have hκs : κ ≤ s / 2 := by
    dsimp [κ]
    exact div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
  have hκ1 : κ ≤ (1 - s) / 2 := by
    dsimp [κ]
    exact div_le_div_of_nonneg_right
      ((min_le_right _ _).trans (min_le_left _ _)) (by norm_num)
  have hκd : κ ≤ (d - s) / 2 := by
    dsimp [κ]
    exact div_le_div_of_nonneg_right
      ((min_le_right _ _).trans (min_le_right _ _)) (by norm_num)
  have hwindow : ∀ s' d' : ℝ,
      κ ≤ s' → s' ≤ 1 - κ → s' + κ ≤ d' → d' ≤ 2 - s' →
        Rate s' d' ((d' + s') / 2 - γ) := by
    intro s' d' h₁ h₂ h₃ h₄
    exact hsoft s' d' (by linarith) (by linarith) (by linarith) h₄
  by_contra hno
  have hsource := hinterior κ γ hκ hγ hwindow s d (by linarith)
    (by linarith) (by linarith) hd hgap hγs hno
  have hcollision :=
    Submission.Obl.br3_rw_degree_controlled_collision_localization.complete_statement
      s d ((d + s) / 2 - γ) hs hs1 (by linarith) (by linarith)
        (by linarith) (by linarith) hsource
  exact collision_exclusion_of_ABC hs hs1 hd hγ hgap hγs
    (hsoft s d hs hs1 hsd hd.le) hABC hcollision

/-- Exact-frozen input version of the soft homogeneous reduction. -/
theorem homogeneous_gain_of_frozen_interior
    (hinterior : InteriorFrozenInput)
    (hABC : Submission.Obl.br3_rw_two_scale_projection_exclusion.WeightedABC)
    {γ s d : ℝ} (hγ : 0 < γ) (hsoft : SoftWindow γ)
    (hs : 0 < s) (hs1 : s < 1) (hd : d < 2 - s)
    (hgap : γ < (d - s) / 2) (hγs : γ ≤ s / 2) :
    FixedGain s d ((d + s) / 2 - γ) :=
  homogeneous_gain_of_interior (interior_source_of_frozen hinterior) hABC
    hγ hsoft hs hs1 hd hgap hγs

/-- With actual accepted ABC, only the exact interior collision source
remains as an input to the global homogeneous gain. -/
theorem homogeneous_gain_of_interior_input
    (hinterior : InteriorFrozenInput)
    {γ s d : ℝ} (hγ : 0 < γ) (hsoft : SoftWindow γ)
    (hs : 0 < s) (hs1 : s < 1) (hd : d < 2 - s)
    (hgap : γ < (d - s) / 2) (hγs : γ ≤ s / 2) :
    FixedGain s d ((d + s) / 2 - γ) :=
  homogeneous_gain_of_frozen_interior hinterior actual_weighted_ABC
    hγ hsoft hs hs1 hd hgap hγs

end Submission.Obl.br3_rw_prepared_fibre_gain_dual_core.SharpInputs
