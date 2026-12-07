-- Adapted from: here:o009
import Mathlib

namespace Submission.Lib.RankInheritance

open Filter Set
open scoped Topology

/-- Simultaneous pointwise selection for monotone rank relabellings. The countable
set used for subsequence extraction includes every discontinuity of the cluster point. -/
theorem select_monotone_rank_maps (f : ℕ → ℝ → ℝ) (hmono : ∀ n, Monotone (f n))
    (hbound : ∀ n x, f n x ∈ Icc 0 1) :
    ∃ (j : ℕ → ℕ) (g : ℝ → ℝ), StrictMono j ∧ Monotone g ∧
      ∀ x, Tendsto (fun n ↦ f (j n) x) atTop (𝓝 (g x)) := by
  have hcompact := isCompact_univ_pi fun _ : ℝ ↦ (isCompact_Icc (a := (0 : ℝ)) (b := 1))
  obtain ⟨g, _, hg⟩ := hcompact.exists_mapClusterPt (u := f) (f := atTop)
    (le_principal_iff.mpr (eventually_map.mpr (Eventually.of_forall fun n x _ ↦ hbound n x)))
  have hgmono : Monotone g := by
    intro x y hxy
    exact (isClosed_le (continuous_apply x) (continuous_apply y)).mem_of_mapClusterPt hg
      (Eventually.of_forall fun n ↦ hmono n hxy)
  let S := range ((↑) : ℚ → ℝ) ∪ {x | ¬ ContinuousAt g x}
  have hcount : S.Countable := (countable_range _).union hgmono.countable_not_continuousAt
  let : Countable S := hcount.to_subtype
  let res (v : ℝ → ℝ) (x : S) := v x
  have hres : Continuous res := continuous_pi fun x ↦ continuous_apply x.val
  obtain ⟨j, hj, hjlim⟩ := (hg.continuousAt_comp hres.continuousAt).tendsto_subseq
  have hon (x : ℝ) (hx : x ∈ S) : Tendsto (fun n ↦ f (j n) x) atTop (𝓝 (g x)) :=
    tendsto_pi_nhds.mp hjlim ⟨x, hx⟩
  refine ⟨j, g, hj, hgmono, fun x ↦ ?_⟩
  by_cases hx : ContinuousAt g x
  · have hrat (q : ℚ) := hon q (Or.inl (mem_range_self _))
    apply tendsto_order.mpr
    constructor
    · intro lo hlo
      obtain ⟨a, b, ⟨hax, hxb⟩, hband⟩ := mem_nhds_iff_exists_Ioo_subset.mp
        (hx (Ioi_mem_nhds hlo))
      obtain ⟨q, haq, hqx⟩ := exists_rat_btwn hax
      have hq : lo < g q := hband ⟨haq, hqx.trans hxb⟩
      filter_upwards [(hrat q).eventually_const_lt hq] with n hn
      exact hn.trans_le (hmono _ hqx.le)
    · intro hi hhi
      obtain ⟨a, b, ⟨hax, hxb⟩, hband⟩ := mem_nhds_iff_exists_Ioo_subset.mp
        (hx (Iio_mem_nhds hhi))
      obtain ⟨q, hxq, hqb⟩ := exists_rat_btwn hxb
      have hq : g q < hi := hband ⟨hax.trans hxq, hqb⟩
      filter_upwards [(hrat q).eventually_lt_const hq] with n hn
      exact (hmono _ hxq.le).trans_lt hn
  · exact hon x (Or.inr hx)

end Submission.Lib.RankInheritance
