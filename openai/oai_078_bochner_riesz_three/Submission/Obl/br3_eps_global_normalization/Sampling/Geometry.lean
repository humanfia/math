import Submission.Obl.br3_eps_global_normalization.Sampling.Boxes
import Submission.Lib.BR3Incidence

/-! Adapted from: here:o005, session x0114, branch x0114-sampling_lib,
commit 537c091, Submission/Lib/BR3Sampling/Geometry.lean -/

namespace Submission.Obl.br3_eps_global_normalization.Sampling

open Submission.Lib.BR3Incidence

/-- Rectangle traces are controlled by a source Frostman ball count, with no
incidence assumption. -/
theorem rectangle_trace_count_le {ρ s C : ℝ} (hρ : 0 < ρ) (hs : 0 ≤ s) (hC : 1 ≤ C)
    {T : Finset Plane} (hNC : Nonconcentrated ρ s C T) (u v w t : Plane) :
    ((rectangleTrace T (fun l => l 0) (fun l => l 1) u v w t).card : ℝ) ≤
      C * (2 * max ρ (rectangleWidth (fun l => l 0) (fun l => l 1) u v w t)) ^ s * T.card := by
  classical
  let F := rectangleTrace T (fun l => l 0) (fun l => l 1) u v w t
  let q := max ρ (rectangleWidth (fun l => l 0) (fun l => l 1) u v w t)
  have hqρ : ρ ≤ q := le_max_left _ _
  have hqpos : 0 < q := hρ.trans_le hqρ
  have hqa : v 0 - u 0 ≤ q := (le_abs_self _).trans
    ((le_max_left _ _).trans (le_max_right _ _))
  have hqb : t 1 - w 1 ≤ q := (le_abs_self _).trans
    ((le_max_right _ _).trans (le_max_right _ _))
  by_cases hF : F.Nonempty
  · obtain ⟨l₀, hl₀⟩ := hF
    obtain ⟨hl₀T, hu₀, hv₀, hw₀, ht₀⟩ := Finset.mem_filter.mp hl₀
    have hsub : F ⊆ T.filter (fun l => dist l l₀ ≤ 2 * q) := by
      intro l hl
      obtain ⟨hlT, hu, hv, hw, ht⟩ := Finset.mem_filter.mp hl
      have ha : |l 0 - l₀ 0| ≤ q := by apply abs_le.mpr; constructor <;> linarith
      have hb : |l 1 - l₀ 1| ≤ q := by apply abs_le.mpr; constructor <;> linarith
      exact Finset.mem_filter.mpr ⟨hlT, by linarith [plane_dist_le l l₀]⟩
    exact (show (F.card : ℝ) ≤ (T.filter (fun l => dist l l₀ ≤ 2 * q)).card by
      exact_mod_cast Finset.card_le_card hsub).trans
        (hNC.count_le hC hs l₀ _ (by linarith))
  · have hzero : F = ∅ := Finset.not_nonempty_iff_eq_empty.mp hF
    change (F.card : ℝ) ≤ _
    rw [hzero, Finset.card_empty, Nat.cast_zero]
    positivity

/-- Coordinate-ball counts dominate Euclidean-ball counts. -/
theorem metric_ball_count_le_box (F : Finset Plane) (z : Plane) (r : ℝ) :
    ((F.filter (fun l => dist l z ≤ r)).card : ℝ) ≤
      ((F.filter (fun l => |l 0 - z 0| ≤ r ∧ |l 1 - z 1| ≤ r)).card : ℝ) := by
  classical
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro l hl
  obtain ⟨hlF, hld⟩ := Finset.mem_filter.mp hl
  have hc (i : Fin 2) : |l i - z i| ≤ dist l z := by
    simpa [dist_eq_norm] using PiLp.norm_apply_le (l - z) i
  exact Finset.mem_filter.mpr ⟨hlF, (hc 0).trans hld, (hc 1).trans hld⟩

end Submission.Obl.br3_eps_global_normalization.Sampling
