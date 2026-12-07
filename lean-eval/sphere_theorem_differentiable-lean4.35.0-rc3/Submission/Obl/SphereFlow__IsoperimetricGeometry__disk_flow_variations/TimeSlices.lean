import Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations.TimeRegularity

open Set Filter
open scoped Topology Manifold ContDiff

namespace Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

lemma contMDiff_time_slice {U : Set (ℝ × M)} {w : ℝ → M → ℝ} {t : ℝ}
    (hw : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (fun p : ℝ × M => w p.1 p.2) U)
    (ht : ∀ x : M, (t, x) ∈ U) : ContMDiff I 𝓘(ℝ) ∞ (w t) :=
  hw.comp_contMDiff (contMDiff_const.prodMk contMDiff_id) ht

lemma hasDerivAt_time_slice {U : Set (ℝ × M)} (hU : IsOpen U)
    {w : ℝ → M → ℝ}
    (hw : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (fun p : ℝ × M => w p.1 p.2) U)
    {t : ℝ} {x : M} (htx : (t, x) ∈ U) :
    HasDerivAt (fun r => w r x) (deriv (fun r => w r x) t) t := by
  have hc : ContMDiff 𝓘(ℝ) (𝓘(ℝ).prod I) ∞ (fun r : ℝ => (r, x)) :=
    contMDiff_id.prodMk contMDiff_const
  have h : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ) (fun r => w r x) t :=
    ((hw.contMDiffAt (hU.mem_nhds htx)).comp t hc.contMDiffAt).mdifferentiableAt (by simp)
  exact h.differentiableAt.hasDerivAt

lemma contMDiff_time_deriv_slice {U : Set (ℝ × M)} (hU : IsOpen U)
    {w : ℝ → M → ℝ} {t : ℝ}
    (hw : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (fun p : ℝ × M => w p.1 p.2) U)
    (ht : ∀ x : M, (t, x) ∈ U) :
    ContMDiff I 𝓘(ℝ) ∞ (fun x => deriv (fun r => w r x) t) :=
  (contMDiffOn_time_deriv hU hw).comp_contMDiff (contMDiff_const.prodMk contMDiff_id) ht

end Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations
