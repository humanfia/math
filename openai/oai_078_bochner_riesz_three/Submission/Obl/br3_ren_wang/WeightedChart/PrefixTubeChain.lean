-- Integrated from this LOT tree, o005/x0093, commit 0c248271,
-- WeightedChart/PrefixTubeChain.lean; existing attribution follows.
import Submission.Obl.br3_ren_wang.WeightedChart.PrefixRecovery
import Submission.Obl.br3_ren_wang.WeightedChart.OriginalTubeCount

namespace Submission.Obl.br3_ren_wang.WeightedChart

open Finset MeasureTheory
open Submission.Lib.BR3Incidence (Plane)
open Submission.Lib.BR3PacketFinite.Information
open Submission.Lib.BR3ChartChain
open Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.MI
open SupercriticalChart.Chart
open Submission.Obl.br3_rw_multiscale_of_expansion (mesh)
open scoped Classical

local instance prefixTubePairMSC (P : Finset Plane) (T : Plane → Finset Plane) :
    MeasurableSingletonClass (IΩ P T × IΩ P T) := Prod.instMeasurableSingletonClass

/-- The tube insertion stays at the ORIGINAL intermediate point prefix.
The only cost is the literal recovery ambiguity of the native terminal
point-grid label; no full-point information is consumed. -/
theorem actual_tube_prefix_information_le
    {N a₀ k qL J t : ℕ} {σ B : ℝ} (P : Finset Plane) (T : Plane → Finset Plane)
    [Nonempty (IΩ P T)] (hσ : 0 < σ) (hB : 0 ≤ B) (hσt : σ ≤ mesh J t)
    (hfit : mesh N qL ≤ B * twidth N a₀ k * mesh J t)
    (hbox : ∀ x ∈ P, ∀ l ∈ T x, |l 0| ≤ 1)
    (q : IΩ P T → ℝ) (hq : ∀ ω, 0 ≤ q ω) (hq1 : ∑ ω, q ω = 1) :
    information (tableMeasure q) (tubeObservation N a₀ k P T) (cLab N qL P T) (cLab N a₀ P T) +
      information (tableMeasure q) (chartPrefixObservation N a₀ k J t σ P T)
        (lab (fun ω : IΩ P T => chartLn N a₀ k σ P ω.1.1 ω.1.2)) (tubeObservation N a₀ k P T) ≤
      information (tableMeasure q) (lineLab P T) (cLab N qL P T) (cLab N a₀ P T) +
        Real.log (9 * (4 * B + 17) * (B + 2)) := by
  haveI := tableMeasure_probability q hq hq1
  obtain ⟨fG, _, fLn, f₀, hG, _, hLn, h₀⟩ := actual_tube_factors N a₀ k σ P T
  let μ := tableMeasure q
  let G := tubeObservation N a₀ k P T
  let Q := cLab N qL P T
  let A := cLab N a₀ P T
  let X := chartPrefixObservation N a₀ k J t σ P T
  let L := lab (fun ω : IΩ P T => chartLn N a₀ k σ P ω.1.1 ω.1.2)
  have houter := Supercritical.tube_information_le μ (lineLab P T) Q A G Q fG hG
    (fun v => v.1) (fun _ => rfl)
  rw [information_condition_pair_of_factor μ Q (lineLab P T) G A f₀ h₀,
    information_symm μ (Measurable.of_discrete : Measurable Q)
      (Measurable.of_discrete : Measurable (lineLab P T)) Measurable.of_discrete] at houter
  have hdpi := information_comp_le μ
    (Measurable.of_discrete : Measurable (lineLab P T))
    (Measurable.of_discrete : Measurable X) (Measurable.of_discrete : Measurable G)
    (Measurable.of_discrete : Measurable L) fLn hLn
  rw [information_symm μ (Measurable.of_discrete : Measurable L)
    (Measurable.of_discrete : Measurable X) Measurable.of_discrete] at hdpi
  have hcompare := information_comparison μ
    (Measurable.of_discrete : Measurable (lineLab P T))
    (Measurable.of_discrete : Measurable X) (Measurable.of_discrete : Measurable Q)
    (Measurable.of_discrete : Measurable G)
  have hrecover := native_prefix_original_grid_ambiguity hσ hB hσt hfit hbox q hq hq1
  change information μ G Q A + information μ X L G ≤
    information μ (lineLab P T) Q A + _
  linarith only [houter, hdpi, hcompare, hrecover]

/-- The ORIGINAL poverty bin cancels at the actual intermediate prefix,
leaving its information available for an independent ordinary tail. -/
theorem original_prefix_information_of_class
    {N a₀ k qL J t : ℕ} {σ B : ℝ} (P : Finset Plane) (T : Plane → Finset Plane) {m : ℕ}
    [Nonempty (IΩ P T)] (hP : P.Nonempty) (hm : 0 < m)
    (hT : ∀ x ∈ P, (T x).card = m) (ha₀ : a₀ ≤ qL)
    (hσ : 0 < σ) (hB : 0 ≤ B) (hσt : σ ≤ mesh J t)
    (hfit : mesh N qL ≤ B * twidth N a₀ k * mesh J t)
    (hbox : ∀ x ∈ P, ∀ l ∈ T x, |l 0| ≤ 1)
    (q : IΩ P T → ℝ) (hq : ∀ ω, 0 ≤ q ω) (hq1 : ∑ ω, q ω = 1)
    {K I w H C E : ℝ} (hK : 0 < K) (hdom : ∀ ω, q ω ≤ K * unif P m)
    (hclass : ∀ ω, 0 < q ω → I - w ≤ originalObservationLogRatio
      (fun _ : IΩ P T => unif P m) (tubeObservation N a₀ k P T) (cLab N qL P T) (cLab N a₀ P T) ω ∧
      originalObservationLogRatio (fun _ : IΩ P T => unif P m)
        (tubeObservation N a₀ k P T) (cLab N qL P T) (cLab N a₀ P T) ω ≤ I)
    (hhead : H ≤ mutualInformation (tableMeasure q) (lineLab P T) (cLab N a₀ P T))
    (hchart : C - I - E ≤ information (tableMeasure q) (chartPrefixObservation N a₀ k J t σ P T)
      (lab (fun ω : IΩ P T => chartLn N a₀ k σ P ω.1.1 ω.1.2)) (tubeObservation N a₀ k P T)) :
    H + C - E - w - Real.log K - Real.log (9 * (4 * B + 17) * (B + 2)) ≤
      mutualInformation (tableMeasure q) (lineLab P T) (cLab N qL P T) := by
  haveI := tableMeasure_probability q hq hq1
  have houter := actual_tube_prefix_information_le P T hσ hB hσt hfit hbox q hq hq1
  have hcoarse := (original_class_information_bounds (fun _ : IΩ P T => unif P m) q
    (fun _ => (unif_pos hP hm).le) hq (sum_unif hP hm hT) hq1 hK hdom
    (tubeObservation N a₀ k P T) (cLab N qL P T) (cLab N a₀ P T) hclass).1
  have hchain := information_eq_mutual_sub (tableMeasure q)
    (Measurable.of_discrete : Measurable (lineLab P T))
    (Measurable.of_discrete : Measurable (cLab N qL P T))
    (Measurable.of_discrete : Measurable (cLab N a₀ P T))
    (cLab N a₀ P T) (cLab_nested ha₀)
  linarith only [houter, hcoarse, hchain, hhead, hchart]

end Submission.Obl.br3_ren_wang.WeightedChart
