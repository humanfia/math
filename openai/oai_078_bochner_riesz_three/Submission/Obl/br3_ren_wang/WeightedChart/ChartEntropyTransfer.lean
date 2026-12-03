import Submission.Obl.br3_ren_wang.WeightedChart.ActualRectangles
import Submission.Obl.br3_ren_wang.Supercritical.RegularPointEntropy
import Submission.Lib.BR3ChartChain

namespace Submission.Obl.br3_ren_wang.WeightedChart

open Finset MeasureTheory
open Submission.Lib.BR3Incidence (Plane)
open Submission.Lib.BR3PacketFinite.Information
open Submission.Obl.br3_rw_regularize (blockGrid)
open Submission.Obl.br3_rw_multiscale_of_expansion (mesh mesh_mono mesh_window_factor)
open Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.MI
open SupercriticalChart.Chart

/-- An ACTUAL rounded tube-chart prefix inherits original spatial
entropy plus ordinary-window information, minus the ACTUAL information
of the tube at the stated original endpoint. Only fixed geometric
ambiguities and one logarithmic density cost are lost. -/
theorem actual_chart_entropy_transfer
    {ρ η s d K σ : ℝ} {N n a₀ k J j a qL : ℕ}
    {P : Finset Plane} {m : ℕ} {T : Plane → Finset Plane} [Nonempty (IΩ P T)]
    (src : Supercritical.RegularSource ρ η s d N n P m T)
    (ha₀ : a₀ ≤ a) (haq : a + k ≤ qL) (hqn : qL ≤ n)
    (hρq : ρ ≤ mesh N qL)
    (p : IΩ P T → ℝ) (hp : ∀ ω, 0 ≤ p ω) (hprob : ∑ ω, p ω = 1)
    (hK : 0 < K) (hdom : ∀ ω, p ω ≤ K * unif P m)
    (hσ : 0 < σ) (hσr : σ ≤ mesh J j)
    (hfit : cside N a₀ * mesh J j ≤ mesh N a) :
    Real.log (((P.image (blockGrid N a)).card : ℝ)) -
        Real.log (((P.image (blockGrid N a₀)).card : ℝ)) - Real.log K +
        information (tableMeasure p) (gLab N a (a + k) P T)
          (cLab N (a + k) P T) (cLab N a P T) ≤
      conditional (tableMeasure p) (chartPrefixObservation N a₀ k J j σ P T)
          (tubeObservation N a₀ k P T) +
        information (tableMeasure p) (tubeObservation N a₀ k P T)
          (cLab N qL P T) (cLab N a₀ P T) + Real.log 2952 + Real.log 220 := by
  haveI := tableMeasure_probability p hp hprob
  have hpoint := (src.retained_point_prefix_entropy (by omega : a ≤ n) p hp hprob hK hdom).1
  have hroot := (src.retained_point_prefix_entropy (by omega : a₀ ≤ n) p hp hprob hK hdom).2
  have hρfit : ρ ≤ mesh N a * smesh N k := by
    have hmesh := mesh_window_factor N a (a + k) (by omega)
    simp only [Nat.add_sub_cancel_left] at hmesh
    exact (hρq.trans (mesh_mono N haq)).trans_eq hmesh
  have hparent := actual_chart_parent_ambiguity (k := k) P T p hp hprob hσ hσr hfit
    (fun x hx l hl => ((src.cfg.2.2.2.2.2 x hx).2.1 l hl).1)
  have hwindow := actual_chart_window_ambiguity P T p hp hprob hσ hσr hfit hρfit
    (fun x hx => (src.cfg.2.2.2.2.2 x hx).2.2.2.2)
  have hrectangle := Submission.Lib.BR3RobustInformation.rectangle_chart_entropy_transfer
    (tableMeasure p) (cLab N a P T) (cLab N (a + k) P T)
    (tubeObservation N a₀ k P T) (chartPrefixObservation N a₀ k J j σ P T)
    (gLab N a (a + k) P T) Measurable.of_discrete Measurable.of_discrete
    Measurable.of_discrete Measurable.of_discrete Measurable.of_discrete
    (cLab N a P T) (fun ω => (cLab_nested (by omega : a ≤ a + k) ω).symm)
  have hdp := mutual_comp_le (tableMeasure p)
    (Λ := tubeObservation N a₀ k P T) (Y := cLab N qL P T)
    (Z := cLab N (a + k) P T) Measurable.of_discrete Measurable.of_discrete
    Measurable.of_discrete (cLab N (a + k) P T) (cLab_nested haq)
  have hinc := information_eq_mutual_sub (tableMeasure p)
    (Λ := tubeObservation N a₀ k P T) (Y := cLab N qL P T) (Z := cLab N a₀ P T)
    Measurable.of_discrete Measurable.of_discrete Measurable.of_discrete
    (cLab N a₀ P T) (cLab_nested (by omega : a₀ ≤ qL))
  have hmutual : mutualInformation (tableMeasure p) (tubeObservation N a₀ k P T)
      (cLab N a₀ P T) ≤ entropy (tableMeasure p) (cLab N a₀ P T) := by
    have hnonneg := conditional_nonneg (tableMeasure p)
      (X := cLab N a₀ P T) (Y := tubeObservation N a₀ k P T)
      Measurable.of_discrete Measurable.of_discrete
    have hswap := entropy_swap (tableMeasure p)
      (Measurable.of_discrete : Measurable (cLab N a₀ P T))
      (Measurable.of_discrete : Measurable (tubeObservation N a₀ k P T))
    unfold conditional at hnonneg
    unfold mutualInformation
    rw [← hswap]
    linarith only [hnonneg]
  linarith only [hpoint, hroot, hparent, hwindow, hrectangle, hdp, hinc, hmutual]

end Submission.Obl.br3_ren_wang.WeightedChart
