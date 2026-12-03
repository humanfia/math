/-
Adapted from: here:o080
Written by session x0291 from the supplied finite rate statement and Mathlib.
-/

import Submission.Lib.BR3RateModel

namespace Submission.Lib.BR3DepthProfiles

open Filter Topology
open Submission.Lib.BR3RateModel

/-- The concrete finite sequence used before any limiting profile is chosen. -/
structure CriticalSequence (γ β m : ℝ) where
  ρ : ℕ → ℝ
  a : ℕ → ℝ
  data : ∀ l, FiniteCapData γ (ρ l) (a l)
  precision_pos : ∀ l, 0 < ρ l
  precision_lt_one : ∀ l, ρ l < 1
  precision_tendsto : Tendsto ρ atTop (𝓝 0)
  aspect_pos : ∀ l, 0 < a l
  aspect_le : ∀ l, a l ≤ m
  aspect_tendsto : Tendsto a atTop (𝓝 m)
  excess_tendsto : Tendsto (fun l => (data l).excess) atTop (𝓝 β)

/-- Gaps strictly below the supplied least aspect give finite witnesses
approaching that very aspect, without selecting a second least aspect. -/
theorem exists_critical_sequence {γ β m : ℝ} (hm : 0 < m)
    (Hbase : FiniteBound γ β m)
    (Hcritical : ∀ δ : ℝ, 0 < δ → ¬ FiniteBound γ (β - δ) m)
    (Hbelow : ∀ E : ℝ, 0 ≤ E → E < m →
      ∃ δ : ℝ, 0 < δ ∧ FiniteBound γ (β - δ) E) :
    Nonempty (CriticalSequence γ β m) := by
  classical
  let η : ℕ → ℝ := fun l => 1 / ((l : ℝ) + 1)
  have hη (l : ℕ) : 0 < η l := by dsimp [η]; positivity
  have hηlim : Tendsto η atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have H (l : ℕ) :
      Nonempty (NearExtremizer γ β (max (m / 2) (m - η l)) m (η l) (η l)) := by
    have hA : 0 ≤ max (m / 2) (m - η l) :=
      (by linarith : 0 ≤ m / 2).trans (le_max_left _ _)
    have hAm : max (m / 2) (m - η l) < m := max_lt (by linarith) (by linarith [hη l])
    obtain ⟨δ, hδ, Hδ⟩ := Hbelow _ hA hAm
    exact near_extremizers_on_critical_range hδ Hbase Hδ Hcritical (η l) (hη l)
      (η l) (hη l)
  let F : ∀ l, NearExtremizer γ β (max (m / 2) (m - η l)) m (η l) (η l) :=
    fun l => Classical.choice (H l)
  refine ⟨{
    ρ := fun l => (F l).ρ
    a := fun l => (F l).a
    data := fun l => (F l).data
    precision_pos := fun l => (F l).precision_pos
    precision_lt_one := fun l => (F l).precision_lt.trans_le (min_le_right _ _)
    precision_tendsto := ?_
    aspect_pos := ?_
    aspect_le := fun l => (F l).aspect_le
    aspect_tendsto := ?_
    excess_tendsto := ?_
  }⟩
  · exact squeeze_zero (fun l => (F l).precision_pos.le)
      (fun l => ((F l).precision_lt.trans_le (min_le_left _ _)).le) hηlim
  · intro l
    exact (by linarith : 0 < m / 2).trans
      ((le_max_left _ _).trans_lt (F l).aspect_gt)
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le
      (show Tendsto (fun l => m - η l) atTop (𝓝 m) by
        simpa using tendsto_const_nhds.sub hηlim)
      tendsto_const_nhds
    · intro l
      exact ((le_max_right _ _).trans_lt (F l).aspect_gt).le
    · exact fun l => (F l).aspect_le
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le
      (show Tendsto (fun l => β - η l) atTop (𝓝 β) by
        simpa using tendsto_const_nhds.sub hηlim)
      (show Tendsto (fun l => β + η l) atTop (𝓝 β) by
        simpa using tendsto_const_nhds.add hηlim)
    · exact fun l => (F l).score_lower.le
    · exact fun l => (F l).score_upper

end Submission.Lib.BR3DepthProfiles
