import Mathlib
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.O332.AmbientFamily
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.O332.Basic
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.O332.ChartNormal
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.O332.Charts
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.O332.JointInverse
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.O332.MovingCoordinates
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.O332.SmoothFamily
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.O332.TransportDerivative

noncomputable section

variable [Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.PlaneOpenImage]

section
section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Source.Obl.hs_neat_double_immersion_normal_position
open Set Function Filter
open scoped Topology ContDiff
variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A] {Y : Type*} [TopologicalSpace Y] {q : Y → E} {ρ : E → ℝ} {d : C(Disk, Y)} {z : Disk} {H : AmbientFamily A q ρ} {y₀ : Y}
namespace ImmersionChart
variable (C : ImmersionChart q ρ d z) (J : JointInverse H C.O y₀)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.ImmersionChart.movingNormal_parameter, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/MovingDerivative.lean:19-36, lib 73afa41051ce.
lemma movingNormal_parameter (hq : Continuous q) (v : A) {r : ℝ}
    (hpath : HasDerivAt (fun t : ℝ => (C.φ (q (H.map (t • v) y₀))).2) r 0) :
    fderiv ℝ (fun p => (C.movingCoordinates J p).2) (0, q y₀) (v, 0) = -r := by
  have hu := ((C.contDiffOn_movingCoordinates J).contDiffAt
    (J.e.open_target.mem_nhds J.mem_target)).snd.differentiableAt (by simp)
  have hb : (fun x => (C.movingCoordinates J (0, x)).2) =ᶠ[𝓝 (q y₀)] fun x => (C.φ x).2 :=
    (C.movingCoordinates_zero_germ J).mono (fun _ h => congrArg Prod.snd h)
  have hγ : ContDiffAt ℝ ∞ (fun t : ℝ => q (H.map (t • v) y₀)) 0 :=
    H.smooth_family.contDiffAt_comp (contDiff_id.smul contDiff_const).contDiffAt
      continuousAt_const contDiffAt_const
  have hγ₀ : q (H.map ((0 : ℝ) • v) y₀) = q y₀ := by rw [zero_smul, H.zero]
  apply fderiv_parameter_of_transport hu hb (hγ.differentiableAt (by simp)) hγ₀ hpath
  have hct : Continuous (fun t : ℝ => (t • v, y₀)) :=
    (continuous_id.smul continuous_const).prodMk continuous_const
  have hc : Tendsto (fun t : ℝ => (t • v, y₀)) (𝓝 0) (𝓝 (0, y₀)) := by
    simpa only [ContinuousAt, zero_smul] using hct.continuousAt (x := (0 : ℝ))
  filter_upwards [hc.eventually (C.movingCoordinates_transport J hq)] with t ht
  exact congrArg Prod.snd ht

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.ImmersionChart.movingNormal_spatial, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/MovingDerivative.lean:38-44, lib 73afa41051ce.
lemma movingNormal_spatial {x : E} (hx : x = q y₀) :
    fderiv ℝ (fun y => (C.movingCoordinates J (0, y)).2) x =
      fderiv ℝ (fun y => (C.φ y).2) x := by
  subst x
  have he : (fun y => (C.movingCoordinates J (0, y)).2) =ᶠ[𝓝 (q y₀)] fun y => (C.φ y).2 :=
    (C.movingCoordinates_zero_germ J).mono (fun _ h => congrArg Prod.snd h)
  exact he.fderiv_eq

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.ImmersionChart.movingNormal_spatial_surjective, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/MovingDerivative.lean:46-49, lib 73afa41051ce.
lemma movingNormal_spatial_surjective (hy : y₀ ∈ C.O) :
    Surjective (fderiv ℝ (fun y => (C.movingCoordinates J (0, y)).2) (q y₀)) := by
  rw [C.movingNormal_spatial J rfl]
  exact normal_fderiv_surjective ⟨C.smooth, C.smooth_symm⟩ (C.mem_source hy)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.ImmersionChart.movingLevelNormal_spatial_surjective, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/MovingDerivative.lean:51-63, lib 73afa41051ce.
lemma movingLevelNormal_spatial_surjective (hy : y₀ ∈ C.O)
    (hz : ‖(z : ℂ)‖ = 1) (hρ : DifferentiableAt ℝ ρ (q y₀))
    (hreg : fderiv ℝ ρ (q y₀) ≠ 0) (hρ₀ : ρ (q y₀) = 0) :
    Surjective (fderiv ℝ (fun y => (ρ y, (C.movingCoordinates J (0, y)).2)) (q y₀)) := by
  have he : (fun y => (ρ y, (C.movingCoordinates J (0, y)).2)) =ᶠ[𝓝 (q y₀)]
      fun y => (ρ y, (C.φ y).2) :=
    (C.movingCoordinates_zero_germ J).mono (fun y h => congrArg (fun v : ℂ × ℝ => (ρ y, v.2)) h)
  rw [he.fderiv_eq]
  apply level_normal_fderiv_surjective ⟨C.smooth, C.smooth_symm⟩ (C.mem_source hy) hρ hreg hρ₀
  intro x hx
  rw [← C.source] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  exact (C.boundary hz y hy).2

end ImmersionChart
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Source.Obl.hs_neat_double_immersion_normal_position
end
end

end
