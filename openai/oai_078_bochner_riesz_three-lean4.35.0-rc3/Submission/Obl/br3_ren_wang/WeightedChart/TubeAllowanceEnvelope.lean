-- Integrated from this LOT tree, o005/x0093, commit 0c248271,
-- WeightedChart/TubeAllowanceEnvelope.lean; existing attribution follows.
-- Adapted from this LOT tree, o209/x0826, commit 7838b6a4.
-- Source: Submission/Obl/br3_rw_point_excess_supercritical_window_gain_narrow/PositiveMenuEnvelope.lean.
-- Existing proof retained; only the owned namespace changes.
import Mathlib

/-!
A positive allowance attached to a scheme's own gain can be chosen
using only finitely many menus above any fixed positive gain threshold.
This preserves the pre-block tolerance and post-block cutoff order.
-/

set_option autoImplicit false

namespace Submission.Obl.br3_ren_wang.WeightedChart.TubeAllowances

open Finset

noncomputable def inverseIndex (g : ℝ) : ℕ := ⌈1 / g⌉₊

noncomputable def scaleAt (i : ℕ) : ℝ := 1 / ((i : ℝ) + 1)

/-- A minimum over a finite menu, never an infimum over all positive gains. -/
noncomputable def allowance (a : ℕ → ℝ) (g : ℝ) : ℝ :=
  (range (inverseIndex g + 1)).inf' ⟨0, mem_range.mpr (Nat.succ_pos _)⟩ a

theorem scaleAt_pos (i : ℕ) : 0 < scaleAt i := by unfold scaleAt; positivity

theorem scaleAt_index_le {g : ℝ} (hg : 0 < g) : scaleAt (inverseIndex g) ≤ g := by
  have hh : 1 / g ≤ (inverseIndex g : ℝ) := Nat.le_ceil (1 / g)
  have hh' := (div_le_iff₀ hg).mp hh
  unfold scaleAt
  apply (div_le_iff₀ (by positivity : (0 : ℝ) < (inverseIndex g : ℝ) + 1)).mpr
  nlinarith only [hh', hg]

theorem inverseIndex_antitone {e g : ℝ} (he : 0 < e) (heg : e ≤ g) :
    inverseIndex g ≤ inverseIndex e :=
  Nat.ceil_mono (one_div_le_one_div_of_le he heg)

theorem allowance_pos {a : ℕ → ℝ} (ha : ∀ i, 0 < a i) (g : ℝ) : 0 < allowance a g := by
  unfold allowance
  apply (lt_inf'_iff _).mpr
  intro i _
  exact ha i

theorem allowance_le {a : ℕ → ℝ} {g : ℝ} {i : ℕ} (hi : i ≤ inverseIndex g) :
    allowance a g ≤ a i := by
  exact inf'_le a (mem_range.mpr (by omega))

/-- Every fixed positive gain threshold involves only finitely many
actual menus, for arbitrary positive per-menu constants. -/
theorem allowance_mono {a : ℕ → ℝ} {e g : ℝ} (he : 0 < e) (heg : e ≤ g) :
    allowance a e ≤ allowance a g := by
  unfold allowance
  apply (le_inf'_iff _ _).mpr
  intro i hi
  have hindex := inverseIndex_antitone he heg
  exact inf'_le a (mem_range.mpr (by have := mem_range.mp hi; omega))

/-- The selected menu has positive scale at most the scheme's own
gain and a bounded index whenever that gain is bounded below. -/
theorem finite_menu_for_gain_interval {a : ℕ → ℝ} {e g : ℝ}
    (he : 0 < e) (heg : e ≤ g) :
    ∃ i : ℕ, i ≤ inverseIndex e ∧ 0 < scaleAt i ∧ scaleAt i ≤ g ∧ allowance a g ≤ a i := by
  exact ⟨inverseIndex g, inverseIndex_antitone he heg, scaleAt_pos _,
    scaleAt_index_le (he.trans_le heg), allowance_le le_rfl⟩

end Submission.Obl.br3_ren_wang.WeightedChart.TubeAllowances
