-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Measure/Area/PullbackDensity.lean, DifferentialGeometry/Geometry/Measure/Area/Convergence.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Measure.Area.Manifold
import Submission.DG.Bundle.TangentMap

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Measure/Area/PullbackDensity.lean ======
section


noncomputable section

open Bundle Manifold Filter Set
open scoped Bundle Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

def pullbackAreaDensity (g : SmoothRiemannianMetric I M) (r : F → M)
    (y : F) (A : ℂ →L[ℝ] F) : ℝ :=
  tangentTwoJacobian g (mfderiv 𝓘(ℝ, F) I r y (A 1))
    (mfderiv 𝓘(ℝ, F) I r y (A Complex.I))

theorem continuousOn_pullbackAreaDensity (g : SmoothRiemannianMetric I M)
    {r : F → M} {U : Set F} (hU : IsOpen U) (hr : ContMDiffOn 𝓘(ℝ, F) I 1 r U) :
    ContinuousOn (fun q : F × (ℂ →L[ℝ] F) => pullbackAreaDensity g r q.1 q.2)
      (Prod.fst ⁻¹' U) :=
  continuousOn_tangentTwoJacobian g (hr.continuousOn_mfderiv_apply hU 1)
    (hr.continuousOn_mfderiv_apply hU Complex.I)

theorem riemannianAreaDensity_comp_eq_pullbackAreaDensity (g : SmoothRiemannianMetric I M)
    {r : F → M} {v : ℂ → F} {z : ℂ} (hr : MDifferentiableAt 𝓘(ℝ, F) I r (v z))
    (hv : DifferentiableAt ℝ v z) :
    riemannianAreaDensity g (r ∘ v) z = pullbackAreaDensity g r (v z) (fderiv ℝ v z) := by
  unfold riemannianAreaDensity pullbackAreaDensity
  rw [mfderiv_comp z hr (mdifferentiableAt_iff_differentiableAt.mpr hv), mfderiv_eq_fderiv]
  rfl

end DifferentialGeometry.Geometry
end
end
-- ====== end DifferentialGeometry/Geometry/Measure/Area/PullbackDensity.lean ======

-- ====== begin DifferentialGeometry/Geometry/Measure/Area/Convergence.lean ======
section


open Filter Set MeasureTheory Metric
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem tendsto_riemannianArea_comp_of_fderiv_tendsto
    (g : SmoothRiemannianMetric I M) {r : F → M} {U K : Set F}
    (hU : IsOpen U) (hr : ContMDiffOn 𝓘(ℝ, F) I 1 r U)
    (hK : IsCompact K) (hKU : K ⊆ U)
    {D : Set ℂ} (hD : MeasurableSet D) (hDfinite : volume D ≠ ⊤)
    {u : ℕ → ℂ → F} {v : ℂ → F} {B : ℝ}
    (hu : ∀ n z, z ∈ D → ContDiffAt ℝ 1 (u n) z)
    (hv : ∀ᵐ z ∂volume.restrict D, DifferentiableAt ℝ v z)
    (huK : ∀ n, MapsTo (u n) D K)
    (hB : ∀ n z, z ∈ D → ‖fderiv ℝ (u n) z‖ ≤ B)
    (hval : ∀ᵐ z ∂volume.restrict D, Tendsto (fun n => u n z) atTop (𝓝 (v z)))
    (hder : ∀ᵐ z ∂volume.restrict D,
      Tendsto (fun n => fderiv ℝ (u n) z) atTop (𝓝 (fderiv ℝ v z))) :
    Tendsto (fun n => riemannianArea g (r ∘ u n) D) atTop
      (𝓝 (riemannianArea g (r ∘ v) D)) := by
  let J : F × (ℂ →L[ℝ] F) → ℝ := fun q => pullbackAreaDensity g r q.1 q.2
  have hJ : ContinuousOn J (Prod.fst ⁻¹' U) := continuousOn_pullbackAreaDensity g hU hr
  have hcompact : IsCompact (K ×ˢ closedBall (0 : ℂ →L[ℝ] F) B) :=
    hK.prod (isCompact_closedBall 0 B)
  obtain ⟨A, hA⟩ := hcompact.bddAbove_image
    (hJ.norm.mono (fun q hq => hKU hq.1))
  have heq (n : ℕ) (z : ℂ) (hz : z ∈ D) :
      riemannianAreaDensity g (r ∘ u n) z = J (u n z, fderiv ℝ (u n) z) := by
    apply riemannianAreaDensity_comp_eq_pullbackAreaDensity
    · exact ((hr _ (hKU (huK n hz))).mdifferentiableWithinAt (by simp)).mdifferentiableAt
        (hU.mem_nhds (hKU (huK n hz)))
    · exact (hu n z hz).differentiableAt (by simp)
  have hmeas (n : ℕ) : AEStronglyMeasurable (riemannianAreaDensity g (r ∘ u n))
      (volume.restrict D) := by
    have hc : ContinuousOn (fun z => J (u n z, fderiv ℝ (u n) z)) D :=
      hJ.comp (fun z hz => ((hu n z hz).continuousAt.prodMk
        ((hu n z hz).continuousAt_fderiv (by simp))).continuousWithinAt)
        (fun z hz => hKU (huK n hz))
    exact (hc.aestronglyMeasurable hD).congr
      (ae_restrict_of_forall_mem hD (fun z hz => (heq n z hz).symm))
  have hbound (n : ℕ) : ∀ᵐ z ∂volume.restrict D,
      ‖riemannianAreaDensity g (r ∘ u n) z‖ ≤ A := by
    filter_upwards [ae_restrict_mem hD] with z hz
    rw [heq n z hz]
    exact hA (mem_image_of_mem _ ⟨huK n hz, mem_closedBall_zero_iff.mpr (hB n z hz)⟩)
  have hlim : ∀ᵐ z ∂volume.restrict D,
      Tendsto (fun n => riemannianAreaDensity g (r ∘ u n) z) atTop
        (𝓝 (riemannianAreaDensity g (r ∘ v) z)) := by
    filter_upwards [ae_restrict_mem hD, hval, hder, hv] with z hz hvalz hd hvz
    have hvU : v z ∈ U := hKU (hK.isClosed.mem_of_tendsto hvalz
      (Eventually.of_forall (fun n => huK n hz)))
    have hJz : ContinuousAt J (v z, fderiv ℝ v z) :=
      hJ.continuousAt ((hU.preimage continuous_fst).mem_nhds hvU)
    have hlimit := hJz.tendsto.comp (hvalz.prodMk_nhds hd)
    have hveq : riemannianAreaDensity g (r ∘ v) z = J (v z, fderiv ℝ v z) := by
      apply riemannianAreaDensity_comp_eq_pullbackAreaDensity
      · exact ((hr _ hvU).mdifferentiableWithinAt (by simp)).mdifferentiableAt
          (hU.mem_nhds hvU)
      · exact hvz
    rw [hveq]
    exact hlimit.congr (fun n => (heq n z hz).symm)
  exact tendsto_integral_of_dominated_convergence (fun _ : ℂ => A) hmeas
    (integrableOn_const hDfinite) hbound hlim

end DifferentialGeometry.Geometry
end
-- ====== end DifferentialGeometry/Geometry/Measure/Area/Convergence.lean ======
