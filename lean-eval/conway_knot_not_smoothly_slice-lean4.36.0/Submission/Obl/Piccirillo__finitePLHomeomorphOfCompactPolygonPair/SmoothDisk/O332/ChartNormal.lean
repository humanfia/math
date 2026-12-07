import Mathlib
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.O332.ChartDerivative
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.O332.LevelDerivative
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.O332.SmoothOver

noncomputable section

section
section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Source.Obl.hs_neat_double_immersion_normal_position
open Set Function Filter
open scoped Topology ContDiff
variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.normal_fderiv_surjective, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/ChartNormal.lean:12-19, lib 73afa41051ce.
theorem normal_fderiv_surjective {e : OpenPartialHomeomorph G (ℂ × ℝ)}
    (he : IsSmoothChart e) {x : G} (hx : x ∈ e.source) :
    Surjective (fderiv ℝ (fun y => (e y).2) x) := by
  have hd := ((he.1.contDiffAt (e.open_source.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
  rw [hd.snd.fderiv]
  intro r
  obtain ⟨v, hv⟩ := (he.fderiv_bijective hx).2 ((0 : ℂ), r)
  exact ⟨v, congrArg Prod.snd hv⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.level_normal_fderiv_surjective, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/ChartNormal.lean:21-60, lib 73afa41051ce.
theorem level_normal_fderiv_surjective {e : OpenPartialHomeomorph G (ℂ × ℝ)}
    (he : IsSmoothChart e) {ρ : G → ℝ} {x : G} (hx : x ∈ e.source)
    (hρ : DifferentiableAt ℝ ρ x) (hreg : fderiv ℝ ρ x ≠ 0) (hρx : ρ x = 0)
    (hzero : ∀ y ∈ e.source, ρ y = 0 ↔ (e y).1.re = 0) :
    Surjective (fderiv ℝ (fun y => (ρ y, (e y).2)) x) := by
  let g : ℂ × ℝ → ℝ := ρ ∘ e.symm
  have hxe := e.map_source hx
  have heD := ((he.1.contDiffAt (e.open_source.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
  have hesD := (he.2.contDiffAt (e.open_target.mem_nhds hxe)).differentiableAt (by simp)
  have hρ' : DifferentiableAt ℝ ρ (e.symm (e x)) := by rwa [e.left_inv hx]
  have hg : DifferentiableAt ℝ g (e x) := hρ'.comp (e x) hesD
  have hcomp : (g ∘ e) =ᶠ[𝓝 x] ρ := by
    filter_upwards [e.open_source.mem_nhds hx] with y hy
    exact congrArg ρ (e.left_inv hy)
  have hD : (fderiv ℝ g (e x)).comp (fderiv ℝ e x) = fderiv ℝ ρ x :=
    ((hg.hasFDerivAt.comp x heD).congr_of_eventuallyEq hcomp.symm).fderiv.symm
  have hgreg : fderiv ℝ g (e x) ≠ 0 := by
    intro h
    apply hreg
    rw [← hD, h]
    simp
  obtain ⟨c, hc, hgc⟩ := exists_nonzero_level_coefficient e.open_target hxe
    ((hzero x hx).mp hρx) hg hgreg (by
      intro v hv hvre
      apply (hzero (e.symm v) (e.map_target hv)).mpr
      simpa only [e.right_inv hv] using hvre)
  have hpair := hρ.hasFDerivAt.prodMk heD.snd
  rw [hpair.fderiv]
  rintro ⟨r, s⟩
  obtain ⟨v, hv⟩ := (he.fderiv_bijective hx).2 (((r / c : ℝ) : ℂ), s)
  refine ⟨v, ?_⟩
  apply Prod.ext
  · change fderiv ℝ ρ x v = r
    rw [← hD]
    change fderiv ℝ g (e x) (fderiv ℝ e x v) = r
    rw [hv, hgc]
    simp only [Complex.ofReal_re]
    field_simp
  · change (fderiv ℝ e x v).2 = s
    exact congrArg Prod.snd hv

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Source.Obl.hs_neat_double_immersion_normal_position
end
end

end
