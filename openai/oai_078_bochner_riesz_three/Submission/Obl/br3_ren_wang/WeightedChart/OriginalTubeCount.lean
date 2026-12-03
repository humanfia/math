-- Integrated from this LOT tree, o005/x0093, commit 0c248271,
-- WeightedChart/OriginalTubeCount.lean; existing attribution follows.
import Submission.Obl.br3_ren_wang.WeightedChart.ActualTubeChain
import Submission.Obl.br3_ren_wang.WeightedChart.OriginalInformationClass

namespace Submission.Obl.br3_ren_wang.WeightedChart

open Finset MeasureTheory
open Submission.Lib.BR3Incidence (Plane)
open Submission.Lib.BR3PacketFinite.Information
open Submission.Lib.BR3ChartChain
open Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.MI
open SupercriticalChart.Chart
open scoped Classical

/-- The actual tube step pays its head, coarse tube, and chart information
through the ORIGINAL union count. There is one global log K cost for the
original full pencil entropy, independent of the new chart row sizes. -/
theorem actual_tube_count_chain
    {N a₀ k : ℕ} (σ : ℝ) (P : Finset Plane) (T : Plane → Finset Plane) {m : ℕ}
    [Nonempty (IΩ P T)] (hP : P.Nonempty) (hm : 0 < m)
    (hT : ∀ x ∈ P, (T x).card = m) (q : IΩ P T → ℝ)
    (hq : ∀ ω, 0 ≤ q ω) (hq1 : ∑ ω, q ω = 1)
    {K : ℝ} (hK : 0 < K) (hdom : ∀ ω, q ω ≤ K * unif P m) :
    Real.log (m : ℝ) - Real.log K +
      mutualInformation (tableMeasure q) (lineLab P T) (cLab N a₀ P T) +
      information (tableMeasure q) (tubeObservation N a₀ k P T) (pointLab P T) (cLab N a₀ P T) +
      information (tableMeasure q)
        (lab (fun ω : IΩ P T => chartPt N a₀ k σ P ω.1.1 ω.1.2))
        (lab (fun ω : IΩ P T => chartLn N a₀ k σ P ω.1.1 ω.1.2))
        (tubeObservation N a₀ k P T) ≤ Real.log ((P.biUnion T).card : ℝ) := by
  haveI := tableMeasure_probability q hq hq1
  have htube := actual_tube_information_le (N := N) (a₀ := a₀) (k := k) σ P T q hq hq1
  have hcond := (Supercritical.retained_full_pencil_entropy hP hm hT q hq hq1 hK hdom).1
  have hline := Supercritical.entropy_original_line_le (P := P) (T := T) (tableMeasure q)
  have hsplit := entropy_eq_conditional_add_mutual (tableMeasure q) (lineLab P T) (pointLab P T)
  have hchain := information_eq_mutual_sub (tableMeasure q)
    (Measurable.of_discrete : Measurable (lineLab P T))
    (Measurable.of_discrete : Measurable (pointLab P T))
    (Measurable.of_discrete : Measurable (cLab N a₀ P T))
    (cLab N a₀ P T) (fun ω => cLab_of_point a₀ ω)
  linarith only [htube, hcond, hline, hsplit, hchain]

/-- Resolved-prefix information is bounded by FULL-point information.
This is conditional data processing on the same law and needs no entropy
upper bound for any unresolved point tail. -/
theorem resolved_tube_information_le_full
    {N a₀ k qL : ℕ} (P : Finset Plane) (T : Plane → Finset Plane)
    [Nonempty (IΩ P T)] (q : IΩ P T → ℝ)
    (hq : ∀ ω, 0 ≤ q ω) (hq1 : ∑ ω, q ω = 1) :
    information (tableMeasure q) (tubeObservation N a₀ k P T) (cLab N qL P T) (cLab N a₀ P T) ≤
      information (tableMeasure q) (tubeObservation N a₀ k P T) (pointLab P T) (cLab N a₀ P T) := by
  haveI := tableMeasure_probability q hq hq1
  have hh := information_comp_le (tableMeasure q)
    (Measurable.of_discrete : Measurable (pointLab P T))
    (Measurable.of_discrete : Measurable (tubeObservation N a₀ k P T))
    (Measurable.of_discrete : Measurable (cLab N a₀ P T))
    (Measurable.of_discrete : Measurable (cLab N qL P T))
    (fun v => cLab N qL P T v.1) (fun ω => cLab_of_point qL ω)
  rw [information_symm (tableMeasure q)
      (Measurable.of_discrete : Measurable (cLab N qL P T))
      (Measurable.of_discrete : Measurable (tubeObservation N a₀ k P T)) Measurable.of_discrete,
    information_symm (tableMeasure q)
      (Measurable.of_discrete : Measurable (pointLab P T))
      (Measurable.of_discrete : Measurable (tubeObservation N a₀ k P T)) Measurable.of_discrete] at hh
  exact hh

/-- The original poverty bin at a resolved prefix pays the coarse term
of the FULL-point tube chain after any mildly dominated change of law. -/
theorem original_class_tube_information_ge
    {N a₀ k qL : ℕ} (P : Finset Plane) (T : Plane → Finset Plane) {m : ℕ}
    [Nonempty (IΩ P T)] (hP : P.Nonempty) (hm : 0 < m)
    (hT : ∀ x ∈ P, (T x).card = m) (q : IΩ P T → ℝ)
    (hq : ∀ ω, 0 ≤ q ω) (hq1 : ∑ ω, q ω = 1)
    {K I w : ℝ} (hK : 0 < K) (hdom : ∀ ω, q ω ≤ K * unif P m)
    (hclass : ∀ ω, 0 < q ω → I - w ≤ originalObservationLogRatio
        (fun _ : IΩ P T => unif P m) (tubeObservation N a₀ k P T)
        (cLab N qL P T) (cLab N a₀ P T) ω ∧
      originalObservationLogRatio (fun _ : IΩ P T => unif P m)
        (tubeObservation N a₀ k P T) (cLab N qL P T) (cLab N a₀ P T) ω ≤ I) :
    I - w - Real.log K ≤ information (tableMeasure q)
      (tubeObservation N a₀ k P T) (pointLab P T) (cLab N a₀ P T) := by
  have hh := (original_class_information_bounds (fun _ : IΩ P T => unif P m) q
    (fun _ => (unif_pos hP hm).le) hq (sum_unif hP hm hT) hq1 hK hdom
    (tubeObservation N a₀ k P T) (cLab N qL P T) (cLab N a₀ P T) hclass).1
  exact hh.trans (resolved_tube_information_le_full P T q hq hq1)

/-- The actual original-information class cancels from the entire tube
count estimate. Only its width and the two global density losses remain.
The head and chart bounds can be supplied by the proved full-profile
pipeline on the SAME final original law. -/
theorem original_tube_count_of_class
    {N a₀ k qL : ℕ} (σ : ℝ) (P : Finset Plane) (T : Plane → Finset Plane) {m : ℕ}
    [Nonempty (IΩ P T)] (hP : P.Nonempty) (hm : 0 < m)
    (hT : ∀ x ∈ P, (T x).card = m) (q : IΩ P T → ℝ)
    (hq : ∀ ω, 0 ≤ q ω) (hq1 : ∑ ω, q ω = 1)
    {K I w H C E : ℝ} (hK : 0 < K) (hdom : ∀ ω, q ω ≤ K * unif P m)
    (hclass : ∀ ω, 0 < q ω → I - w ≤ originalObservationLogRatio
        (fun _ : IΩ P T => unif P m) (tubeObservation N a₀ k P T)
        (cLab N qL P T) (cLab N a₀ P T) ω ∧
      originalObservationLogRatio (fun _ : IΩ P T => unif P m)
        (tubeObservation N a₀ k P T) (cLab N qL P T) (cLab N a₀ P T) ω ≤ I)
    (hhead : H ≤ mutualInformation (tableMeasure q) (lineLab P T) (cLab N a₀ P T))
    (hchart : C - I - E ≤ information (tableMeasure q)
      (lab (fun ω : IΩ P T => chartPt N a₀ k σ P ω.1.1 ω.1.2))
      (lab (fun ω : IΩ P T => chartLn N a₀ k σ P ω.1.1 ω.1.2)) (tubeObservation N a₀ k P T)) :
    Real.log (m : ℝ) + H + C - E - w - 2 * Real.log K ≤
      Real.log ((P.biUnion T).card : ℝ) := by
  have hcount := actual_tube_count_chain (N := N) (a₀ := a₀) (k := k)
    σ P T hP hm hT q hq hq1 hK hdom
  have hcoarse := original_class_tube_information_ge P T hP hm hT q hq hq1 hK hdom hclass
  linarith only [hcount, hcoarse, hhead, hchart]

end Submission.Obl.br3_ren_wang.WeightedChart
