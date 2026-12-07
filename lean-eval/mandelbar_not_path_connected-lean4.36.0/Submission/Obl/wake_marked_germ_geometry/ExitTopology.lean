import Submission.Port.RealIrreducible
import Mathlib

/-!
# Exit points of a closed set along a path

If a path leaves `closure B` immediately and for good at time `t₀ < 1`, then `γ t₀` lies on
the frontier of the open set `B` and is a limit of points outside `closure B`.
-/

open Filter Topology

namespace Submission.Obl.wake_marked_germ_geometry

/-- Times just after `t₀ < 1` exist in every neighbourhood of `t₀` in `[0,1]`. -/
theorem frequently_gt_of_lt_one (t₀ : unitInterval) (ht₀ : t₀ < 1) :
    ∃ᶠ s : unitInterval in 𝓝 t₀, t₀ < s := by
  rw [Filter.frequently_iff]
  intro V hV
  rw [Metric.mem_nhds_iff] at hV
  obtain ⟨ρ, hρ, hρV⟩ := hV
  have h1 : (t₀ : ℝ) < 1 := ht₀
  set s' : ℝ := min ((t₀ : ℝ) + ρ / 2) 1 with hs'
  have hs'mem : s' ∈ unitInterval :=
    ⟨le_trans t₀.2.1 (le_min (by linarith) (le_of_lt h1)), min_le_right _ _⟩
  have hlt : (t₀ : ℝ) < s' := lt_min (by linarith) h1
  have hle : s' ≤ (t₀ : ℝ) + ρ / 2 := min_le_left _ _
  refine ⟨⟨s', hs'mem⟩, hρV ?_, hlt⟩
  rw [Metric.mem_ball, Subtype.dist_eq]
  show dist s' (t₀ : ℝ) < ρ
  rw [Real.dist_eq, abs_of_pos (by linarith)]
  linarith

/-- A point of `closure B` at which a path leaves `closure B` for good lies on the
frontier of the open set `B`. -/
theorem exit_mem_frontier {B : Set ℂ} (hB : IsOpen B) (γ : C(unitInterval, ℂ))
    (t₀ : unitInterval) (ht₀B : γ t₀ ∈ closure B) (ht₀ : t₀ < 1)
    (hout : ∀ t, t₀ < t → γ t ∉ closure B) : γ t₀ ∈ frontier B := by
  refine ⟨ht₀B, ?_⟩
  rw [hB.interior_eq]
  intro hin
  have hev : ∀ᶠ s in 𝓝 t₀, γ s ∈ B := (γ.continuous.tendsto t₀).eventually (hB.mem_nhds hin)
  have hfreq := frequently_gt_of_lt_one t₀ ht₀
  obtain ⟨s, hs, hsB⟩ := (hfreq.and_eventually hev).exists
  exact hout s hs (subset_closure hsB)

end Submission.Obl.wake_marked_germ_geometry
