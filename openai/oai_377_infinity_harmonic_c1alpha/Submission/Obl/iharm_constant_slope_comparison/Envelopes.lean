import Submission.Obl.iharm_constant_slope_comparison.Growth

open Filter
open scoped Topology

namespace Submission.Obl.iharm_constant_slope_comparison

variable {E : Type*} [NormedAddCommGroup E] [ProperSpace E]

noncomputable def forwardEnvelope (v : E × ℝ → ℝ) (x : E) (t r : ℝ) : ℝ :=
  sSup (Set.range fun y : E => v (y, t + r) - ‖y - x‖ ^ 2 / (2 * r))

noncomputable def backwardEnvelope (v : E × ℝ → ℝ) (x : E) (t r : ℝ) : ℝ :=
  sInf (Set.range fun y : E => v (y, t - r) + ‖y - x‖ ^ 2 / (2 * r))

lemma forwardEnvelope_attained {v : E × ℝ → ℝ}
    (hv : HasQuarticGrowth v) (hc : Continuous v) (x : E) (t r : ℝ) (hr : 0 < r) :
    ∃ y : E, forwardEnvelope v x t r = v (y, t + r) - ‖y - x‖ ^ 2 / (2 * r) := by
  obtain ⟨y, hy⟩ := hv.exists_quadratic_max hc x (t + r) r hr
  refine ⟨y, ?_⟩
  apply le_antisymm
  · exact csSup_le (Set.range_nonempty _) (by rintro _ ⟨z, rfl⟩; exact hy z)
  · exact le_csSup ⟨_, by rintro _ ⟨z, rfl⟩; exact hy z⟩ (Set.mem_range_self y)

lemma backwardEnvelope_attained {v : E × ℝ → ℝ}
    (hv : HasQuarticGrowth v) (hc : Continuous v) (x : E) (t r : ℝ) (hr : 0 < r) :
    ∃ y : E, backwardEnvelope v x t r = v (y, t - r) + ‖y - x‖ ^ 2 / (2 * r) := by
  obtain ⟨y, hy⟩ := hv.exists_quadratic_min hc x (t - r) r hr
  refine ⟨y, ?_⟩
  apply le_antisymm
  · exact csInf_le ⟨_, by rintro _ ⟨z, rfl⟩; exact hy z⟩ (Set.mem_range_self y)
  · exact le_csInf (Set.range_nonempty _) (by rintro _ ⟨z, rfl⟩; exact hy z)

lemma le_forwardEnvelope {v : E × ℝ → ℝ} (hv : HasQuarticGrowth v)
    (hc : Continuous v) (x y : E) (t r : ℝ) (hr : 0 < r) :
    v (y, t + r) - ‖y - x‖ ^ 2 / (2 * r) ≤ forwardEnvelope v x t r := by
  obtain ⟨z, hz⟩ := hv.exists_quadratic_max hc x (t + r) r hr
  exact le_csSup ⟨_, by rintro _ ⟨w, rfl⟩; exact hz w⟩ (Set.mem_range_self y)

lemma backwardEnvelope_le {v : E × ℝ → ℝ} (hv : HasQuarticGrowth v)
    (hc : Continuous v) (x y : E) (t r : ℝ) (hr : 0 < r) :
    backwardEnvelope v x t r ≤ v (y, t - r) + ‖y - x‖ ^ 2 / (2 * r) := by
  obtain ⟨z, hz⟩ := hv.exists_quadratic_min hc x (t - r) r hr
  exact csInf_le ⟨_, by rintro _ ⟨w, rfl⟩; exact hz w⟩ (Set.mem_range_self y)

end Submission.Obl.iharm_constant_slope_comparison
