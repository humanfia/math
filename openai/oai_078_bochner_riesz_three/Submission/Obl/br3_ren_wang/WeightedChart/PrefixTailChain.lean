-- Integrated from this LOT tree, o005/x0093, commit 0c248271,
-- WeightedChart/PrefixTailChain.lean; existing attribution follows.
import Submission.Obl.br3_ren_wang.WeightedChart.UniformFullProfilePrefixInformation

namespace Submission.Obl.br3_ren_wang.WeightedChart

open Finset MeasureTheory
open Submission.Lib.BR3Incidence (Plane)
open Submission.Lib.BR3PacketFinite.Information
open Submission.Obl.br3_rw_uncapped_point_window_transfer_interior
open MI

local instance prefixTailPairMSC (P : Finset Plane) (T : Plane → Finset Plane) :
    MeasurableSingletonClass (IΩ P T × IΩ P T) := Prod.instMeasurableSingletonClass

/-- An intermediate-prefix information bound and ordinary tail windows
add on precisely the same original law. -/
theorem append_original_prefix_information {N : ℕ}
    (P : Finset Plane) (T : Plane → Finset Plane)
    [Nonempty (IΩ P T)] (μ : Measure (IΩ P T)) [IsProbabilityMeasure μ]
    (J : ℕ) (lev : ℕ → ℕ) (hmono : ∀ i < J, lev i ≤ lev (i + 1))
    {H : ℝ} (hhead : H ≤ mutualInformation μ (lineLab P T) (cLab N (lev 0) P T))
    (W : ℕ → ℝ) (hW : ∀ i < J, W i ≤ information μ (lineLab P T)
      (cLab N (lev (i + 1)) P T) (cLab N (lev i) P T)) :
    H + ∑ i ∈ range J, W i ≤ mutualInformation μ (lineLab P T) (cLab N (lev J) P T) := by
  have hbound (i : ℕ) (hi : i < J) : W i ≤
      mutualInformation μ (lineLab P T) (cLab N (lev (i + 1)) P T) -
        mutualInformation μ (lineLab P T) (cLab N (lev i) P T) := by
    have hh := information_eq_mutual_sub μ
      (Measurable.of_discrete : Measurable (lineLab P T))
      (Measurable.of_discrete : Measurable (cLab N (lev (i + 1)) P T))
      (Measurable.of_discrete : Measurable (cLab N (lev i) P T))
      (cLab N (lev i) P T) (cLab_nested (hmono i hi))
    exact (hW i hi).trans_eq hh
  have hsum := sum_le_sum (fun i hi => hbound i (mem_range.mp hi))
  rw [sum_range_sub (fun i => mutualInformation μ (lineLab P T) (cLab N (lev i) P T))] at hsum
  linarith only [hhead, hsum]

/-- Information of any ORIGINAL point prefix gives an actual original
union bound, paying the single global density loss. -/
theorem log_union_ge_of_original_prefix_information {N r : ℕ}
    (P : Finset Plane) (T : Plane → Finset Plane) {m : ℕ}
    [Nonempty (IΩ P T)] (hP : P.Nonempty) (hm : 0 < m)
    (hT : ∀ x ∈ P, (T x).card = m)
    (q : IΩ P T → ℝ) (hq : ∀ ω, 0 ≤ q ω) (hq1 : ∑ ω, q ω = 1)
    {K H : ℝ} (hK : 0 < K) (hdom : ∀ ω, q ω ≤ K * unif P m)
    (hinfo : H ≤ mutualInformation (tableMeasure q) (lineLab P T) (cLab N r P T)) :
    Real.log (m : ℝ) - Real.log K + H ≤ Real.log ((P.biUnion T).card : ℝ) := by
  haveI := tableMeasure_probability q hq hq1
  have hcond := (Supercritical.retained_full_pencil_entropy hP hm hT q hq hq1 hK hdom).1
  have hent := Supercritical.entropy_original_line_le (P := P) (T := T) (tableMeasure q)
  have hdpi := mutual_comp_le (tableMeasure q)
    (Measurable.of_discrete : Measurable (lineLab P T))
    (Measurable.of_discrete : Measurable (pointLab P T))
    (Measurable.of_discrete : Measurable (cLab N r P T))
    (cLab N r P T) (fun ω => cLab_of_point r ω)
  rw [entropy_eq_conditional_add_mutual (tableMeasure q) (lineLab P T) (pointLab P T)] at hent
  linarith only [hcond, hent, hdpi, hinfo]

/-- An ordinary tail can follow any already established intermediate
prefix bound, with no new law or retained-set restriction. -/
theorem original_prefix_tail_count {N a b : ℕ} (hab : a ≤ b)
    (P : Finset Plane) (T : Plane → Finset Plane) {m : ℕ}
    [Nonempty (IΩ P T)] (hP : P.Nonempty) (hm : 0 < m)
    (hT : ∀ x ∈ P, (T x).card = m)
    (q : IΩ P T → ℝ) (hq : ∀ ω, 0 ≤ q ω) (hq1 : ∑ ω, q ω = 1)
    {K H W : ℝ} (hK : 0 < K) (hdom : ∀ ω, q ω ≤ K * unif P m)
    (hhead : H ≤ mutualInformation (tableMeasure q) (lineLab P T) (cLab N a P T))
    (htail : W ≤ information (tableMeasure q) (gLab N a b P T)
      (cLab N b P T) (cLab N a P T)) :
    Real.log (m : ℝ) - Real.log K + H + W ≤ Real.log ((P.biUnion T).card : ℝ) := by
  haveI := tableMeasure_probability q hq hq1
  have hdpi := Supercritical.window_information_le_original (N := N) (P := P) (T := T)
    (tableMeasure q) a b
  have hchain := information_eq_mutual_sub (tableMeasure q)
    (Measurable.of_discrete : Measurable (lineLab P T))
    (Measurable.of_discrete : Measurable (cLab N b P T))
    (Measurable.of_discrete : Measurable (cLab N a P T))
    (cLab N a P T) (cLab_nested hab)
  have hinfo : H + W ≤ mutualInformation (tableMeasure q) (lineLab P T) (cLab N b P T) := by
    linarith only [hhead, htail, hdpi, hchain]
  have hh := log_union_ge_of_original_prefix_information P T hP hm hT q hq hq1 hK hdom hinfo
  linarith only [hh]

end Submission.Obl.br3_ren_wang.WeightedChart
