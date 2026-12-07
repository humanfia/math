import Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.FiniteFrame

/-! Smooth coordinate expressions for the right inverse of a spanning frame. -/

open Bundle Set Filter
open scoped Manifold ContDiff Topology

set_option linter.unusedSectionVars false

namespace Submission.Obl.SphereFlow__Ricci__short_time_classical_flow
namespace SystemGeometry.SmoothSpanningFrame

open Submission.Obl.SphereFlow__quarter_pinched_pic2
open Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M]
  {κ : Type} [Fintype κ] (F : SmoothSpanningFrame (I := I) (M := M) κ)

lemma coefficients_frame_contMDiffAt {x₀ x : M} (hx : x ∈ (chartAt H x₀).source)
    (v : E) (a : κ) :
    ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun q => F.coefficients q (frameMap I x₀ q v) a) x := by
  obtain ⟨X, hX, hXe⟩ := crl_exists_field (I := I) x₀ x hx v
  apply (F.smooth_coefficients a ⟨X, hX⟩ x).congr_of_eventuallyEq
  filter_upwards [hXe] with q hq
  change F.coefficients q (frameMap I x₀ q v) a = F.coefficients q (X q) a
  rw [hq]

lemma coefficients_frame_contDiffOn (x₀ : M) (v : E) (a : κ) :
    ContDiffOn ℝ ∞ (fun z : E => F.coefficients ((extChartAt I x₀).symm z)
      (frameMap I x₀ ((extChartAt I x₀).symm z) v) a) (extChartAt I x₀).target := by
  intro z hz
  have hx : (extChartAt I x₀).symm z ∈ (chartAt H x₀).source := by
    simpa using (extChartAt I x₀).map_target hz
  have hψ : ContMDiffAt 𝓘(ℝ, E) I ∞ (extChartAt I x₀).symm z :=
    (contMDiffWithinAt_extChartAt_symm_target x₀ hz).contMDiffAt
      ((isOpen_extChartAt_target x₀).mem_nhds hz)
  exact (contMDiffAt_iff_contDiffAt.mp
    ((F.coefficients_frame_contMDiffAt hx v a).comp z hψ)).contDiffWithinAt

lemma coefficients_euclideanChart_contDiffOn {d : ℕ} (e : E ≃L[ℝ] Sys.Rn d)
    (x₀ : M) (v : E) (a : κ) :
    ContDiffOn ℝ ∞ (fun z : Sys.Rn d => F.coefficients
      ((euclideanChart (I := I) e x₀).symm z)
      (frameMap I x₀ ((euclideanChart (I := I) e x₀).symm z) v) a)
      (euclideanChart (I := I) e x₀).target := by
  intro z hz
  have hx : (euclideanChart (I := I) e x₀).symm z ∈ (chartAt H x₀).source := by
    simpa using (euclideanChart (I := I) e x₀).map_target hz
  exact (contMDiffAt_iff_contDiffAt.mp ((F.coefficients_frame_contMDiffAt hx v a).comp z
    (euclideanChart_symm_contMDiffAt e x₀ hz))).contDiffWithinAt

end SystemGeometry.SmoothSpanningFrame
end Submission.Obl.SphereFlow__Ricci__short_time_classical_flow
