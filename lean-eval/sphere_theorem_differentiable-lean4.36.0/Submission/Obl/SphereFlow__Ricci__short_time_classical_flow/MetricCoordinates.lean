import Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.FlowCoordinates
import Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.FiniteFrame

/-! Coordinate bilinear forms of a jointly smooth family of metrics. -/

open Bundle Set Filter
open scoped Manifold ContDiff Topology

set_option linter.unusedSectionVars false

namespace Submission.Obl.SphereFlow__Ricci__short_time_classical_flow

open Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M]

noncomputable local instance (x : M) : NormedAddCommGroup (TangentSpace I x) :=
  inferInstanceAs (NormedAddCommGroup E)

noncomputable local instance (x : M) : NormedSpace ℝ (TangentSpace I x) :=
  inferInstanceAs (NormedSpace ℝ E)

noncomputable local instance (x : M) : IsNormableSpace ℝ (TangentSpace I x) :=
  inferInstanceAs (IsNormableSpace ℝ E)

noncomputable def coordinateMetricCLM
    (g : RiemannianMetric (TangentSpace I : M → Type _)) (y : M) (z : E) :
    E →L[ℝ] E →L[ℝ] ℝ :=
  (g.inner ((extChartAt I y).symm z)).bilinearComp
    (frameMap I y ((extChartAt I y).symm z)) (frameMap I y ((extChartAt I y).symm z))

lemma coordinateMetricCLM_apply
    (g : RiemannianMetric (TangentSpace I : M → Type _)) (y : M) (z v w : E) :
    coordinateMetricCLM g y z v w = coordMetric1 g y z v w := rfl

lemma JointlySmooth.coordinateMetricCLM
    {g : ℝ → RiemannianMetric (TangentSpace I : M → Type _)} {D : Set ℝ}
    (hg : JointlySmooth g D) (y : M) :
    ContDiffOn ℝ ∞ (fun p : ℝ × E => coordinateMetricCLM (g p.1) y p.2)
      (D ×ˢ (extChartAt I y).target) := by
  intro p hp
  apply contMDiffWithinAt_iff_contDiffWithinAt.mp
  apply contMDiffWithinAt_clm_iff.mpr
  intro v
  apply contMDiffWithinAt_clm_iff.mpr
  intro w
  have hci := (contMDiffWithinAt_extChartAt_symm_target (n := ∞) y hp.2).contMDiffAt
    ((isOpen_extChartAt_target y).mem_nhds hp.2)
  have harg : ContMDiffWithinAt 𝓘(ℝ, ℝ × E) (𝓘(ℝ, ℝ).prod I) ∞
      (fun q : ℝ × E => (q.1, (extChartAt I y).symm q.2))
      (D ×ˢ (extChartAt I y).target) p :=
    contDiff_fst.contMDiff.contMDiffAt.contMDiffWithinAt.prodMk
      (hci.comp_contMDiffWithinAt p contDiff_snd.contMDiff.contMDiffAt.contMDiffWithinAt)
  have hgm := (hg (p.1, (extChartAt I y).symm p.2) ⟨hp.1, mem_univ _⟩).comp p harg
    (fun (q : ℝ × E) (hq : q ∈ D ×ˢ (extChartAt I y).target) =>
      (show (q.1, (extChartAt I y).symm q.2) ∈ D ×ˢ univ from ⟨hq.1, mem_univ _⟩))
  have hf (u : E) : ContMDiffWithinAt 𝓘(ℝ, ℝ × E) I.tangent ∞
      (fun q : ℝ × E => TotalSpace.mk' E ((extChartAt I y).symm q.2)
        (frameMap I y ((extChartAt I y).symm q.2) u))
      (D ×ˢ (extChartAt I y).target) p :=
    (SystemGeometry.coordinateFrame_contMDiffAt
      (by simpa using (extChartAt I y).map_target hp.2) u).comp_contMDiffWithinAt p
        (hci.comp_contMDiffWithinAt p contDiff_snd.contMDiff.contMDiffAt.contMDiffWithinAt)
  exact (contMDiffWithinAt_totalSpace.mp
    (hgm.clm_bundle_apply₂ (F₃ := ℝ) (E₃ := Bundle.Trivial M ℝ) (hf v) (hf w))).2

lemma frame_chart_derivative {y q : M} (hq : q ∈ (chartAt H y).source)
    (v : TangentSpace I q) :
    frameMap I y q (mfderiv I 𝓘(ℝ, E) (extChartAt I y) q v) = v := by
  exact (chart_inverse_derivative (E := E) (I := I) hq
    (mfderiv I 𝓘(ℝ, E) (extChartAt I y) q v)).symm.trans
      ((isInvertible_mfderiv_extChartAt (by simpa using hq)).inverse_apply_self v)

lemma coordinateMetricCLM_chart
    (g : RiemannianMetric (TangentSpace I : M → Type _)) {y q : M}
    (hq : q ∈ (chartAt H y).source) (v w : TangentSpace I q) :
    coordinateMetricCLM g y (extChartAt I y q)
      (mfderiv I 𝓘(ℝ, E) (extChartAt I y) q v)
      (mfderiv I 𝓘(ℝ, E) (extChartAt I y) q w) = g.inner q v w := by
  change g.inner ((extChartAt I y).symm (extChartAt I y q))
    (frameMap I y ((extChartAt I y).symm (extChartAt I y q))
      (mfderiv I 𝓘(ℝ, E) (extChartAt I y) q v))
    (frameMap I y ((extChartAt I y).symm (extChartAt I y q))
      (mfderiv I 𝓘(ℝ, E) (extChartAt I y) q w)) = _
  rw [(extChartAt I y).left_inv (by simpa using hq)]
  rw [frame_chart_derivative hq v, frame_chart_derivative hq w]

end Submission.Obl.SphereFlow__Ricci__short_time_classical_flow
