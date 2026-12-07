import Mathlib
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.O332.SideSign
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.O332.SmoothOver

noncomputable section

section
section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Source.Obl.hs_neat_double_immersion_normal_position
open Set Function Filter
open scoped Topology ContDiff

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.exists_side_sign_at, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/SideSignAt.lean:11-37, lib 73afa41051ce.
theorem exists_side_sign_at {g : ℂ × ℝ → ℝ} {W : Set (ℂ × ℝ)}
    (hW : IsOpen W) (hg : ContDiffOn ℝ 1 g W) {x : ℂ × ℝ} (hx : x ∈ W)
    (hxre : x.1.re = 0) (hzero : ∀ p ∈ W, g p = 0 ↔ p.1.re = 0)
    (hreg : fderiv ℝ g x ≠ 0) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ᶠ p in 𝓝 x,
      (0 < g p ↔ 0 < σ * p.1.re) ∧ (g p < 0 ↔ σ * p.1.re < 0) := by
  let T : Set (ℂ × ℝ) := (fun p => x + p) ⁻¹' W
  let G : ℂ × ℝ → ℝ := fun p => g (x + p)
  have hT : T ∈ 𝓝 (0 : ℂ × ℝ) :=
    (continuous_const.add continuous_id).continuousAt.preimage_mem_nhds
      (hW.mem_nhds (by simpa using hx))
  have hG : ContDiffOn ℝ 1 G T := hg.comp
    (contDiff_const.add contDiff_id).contDiffOn (fun _ hp => hp)
  have hgD : HasFDerivAt g (fderiv ℝ g x) (x + 0) := by
    simpa using ((hg.contDiffAt (hW.mem_nhds hx)).differentiableAt one_ne_zero).hasFDerivAt
  have hGD : HasFDerivAt G (fderiv ℝ g x) 0 := by
    simpa only [G, Function.comp_def, zero_add, ContinuousLinearMap.comp_id] using
      hgD.comp (0 : ℂ × ℝ) ((hasFDerivAt_const x 0).add (hasFDerivAt_id (0 : ℂ × ℝ)))
  obtain ⟨σ, hσ, hsign⟩ := exists_side_sign hT hG (by
    intro p hp
    simpa [G, hxre] using hzero (x + p) hp) (by rwa [hGD.fderiv])
  refine ⟨σ, hσ, ?_⟩
  have hct : Continuous (fun p : ℂ × ℝ => p - x) := continuous_id.sub continuous_const
  have hc : Tendsto (fun p : ℂ × ℝ => p - x) (𝓝 x) (𝓝 0) := by
    simpa only [ContinuousAt, sub_self] using hct.continuousAt (x := x)
  filter_upwards [hc.eventually hsign] with p hp
  simpa [G, hxre, sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using hp

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Source.Obl.hs_neat_double_immersion_normal_position
end
end

section
section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Source.Obl.hs_neat_double_immersion_normal_position
open Set Function Filter
open scoped Topology ContDiff
variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.exists_side_sign_chart, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/SideSignAt.lean:41-70, lib 73afa41051ce.
theorem exists_side_sign_chart {e : OpenPartialHomeomorph G (ℂ × ℝ)}
    (he : IsSmoothChart e) {ρ : G → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    {x : G} (hx : x ∈ e.source) (hρx : ρ x = 0) (hreg : fderiv ℝ ρ x ≠ 0)
    (hzero : ∀ y ∈ e.source, ρ y = 0 ↔ (e y).1.re = 0) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ᶠ y in 𝓝 x,
      (0 < ρ y ↔ 0 < σ * (e y).1.re) ∧ (ρ y < 0 ↔ σ * (e y).1.re < 0) := by
  let g : ℂ × ℝ → ℝ := ρ ∘ e.symm
  have hg : ContDiffOn ℝ ∞ g e.target := hρ.comp_contDiffOn he.2
  have hxe := e.map_source hx
  have hzero' : ∀ v ∈ e.target, g v = 0 ↔ v.1.re = 0 := by
    intro v hv
    simpa only [g, Function.comp_apply, e.right_inv hv] using hzero (e.symm v) (e.map_target hv)
  have heD := ((he.1.contDiffAt (e.open_source.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
  have hgD := ((hg.contDiffAt (e.open_target.mem_nhds hxe)).differentiableAt (by simp)).hasFDerivAt
  have hcomp : (g ∘ e) =ᶠ[𝓝 x] ρ := by
    filter_upwards [e.open_source.mem_nhds hx] with y hy
    exact congrArg ρ (e.left_inv hy)
  have hD : (fderiv ℝ g (e x)).comp (fderiv ℝ e x) = fderiv ℝ ρ x :=
    ((hgD.comp x heD).congr_of_eventuallyEq hcomp.symm).fderiv.symm
  have hgreg : fderiv ℝ g (e x) ≠ 0 := by
    intro h
    apply hreg
    rw [← hD, h]
    simp
  obtain ⟨σ, hσ, hs⟩ := exists_side_sign_at e.open_target (hg.of_le (by simp)) hxe
    ((hzero x hx).mp hρx) hzero' hgreg
  refine ⟨σ, hσ, ?_⟩
  have hec : Tendsto e (𝓝 x) (𝓝 (e x)) := e.continuousOn.continuousAt (e.open_source.mem_nhds hx)
  filter_upwards [hec.eventually hs, e.open_source.mem_nhds hx] with y hy hys
  simpa only [g, Function.comp_apply, e.left_inv hys] using hy

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Source.Obl.hs_neat_double_immersion_normal_position
end
end

end
