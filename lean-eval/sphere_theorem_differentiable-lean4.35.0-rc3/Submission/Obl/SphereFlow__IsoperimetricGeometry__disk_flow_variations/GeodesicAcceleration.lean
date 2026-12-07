import Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations.ChartCoordinates

open Set Filter Bundle CovariantDerivative
open scoped Topology Manifold ContDiff

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 100000

namespace Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

variable (φ : PartialDiffeomorph 𝓘(ℝ, ℝ × ℝ) I (ℝ × ℝ) M ∞)
  (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
  [ContMDiffCovariantDerivative cov ∞]

noncomputable def partialChartNormalAcceleration (X : ℝ × ℝ → ℝ × ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  -partialChartChristoffel φ cov p (X p) (X p)

theorem contDiffOn_partialChartNormalAcceleration
    {X : ℝ × ℝ → ℝ × ℝ} (hX : ContDiff ℝ ∞ X) :
    ContDiffOn ℝ ∞ (partialChartNormalAcceleration φ cov X) φ.source :=
  (((contDiffOn_partialChartChristoffel φ cov).clm_apply hX.contDiffOn).clm_apply hX.contDiffOn).neg

theorem fderiv_partialChartNormalAcceleration (htor : cov.torsion = 0)
    {X : ℝ × ℝ → ℝ × ℝ} (hX : ContDiff ℝ ∞ X)
    {p : ℝ × ℝ} (hp : p ∈ φ.source) (v : ℝ × ℝ) :
    fderiv ℝ (partialChartNormalAcceleration φ cov X) p v =
      -(fderiv ℝ (partialChartChristoffel φ cov) p v (X p) (X p) +
        (2 : ℝ) • partialChartChristoffel φ cov p (fderiv ℝ X p v) (X p)) := by
  have hC := ((contDiffOn_partialChartChristoffel φ cov).contDiffAt
    (φ.open_source.mem_nhds hp)).differentiableAt (by simp)
  have h := ((hC.hasFDerivAt.clm_apply (hX.differentiable (by simp)).differentiableAt.hasFDerivAt).clm_apply
    (hX.differentiable (by simp)).differentiableAt.hasFDerivAt).neg
  simp only [Pi.neg_def] at h
  rw [show partialChartNormalAcceleration φ cov X =
    (fun q => -(partialChartChristoffel φ cov q (X q) (X q))) from rfl, h.fderiv]
  simp only [neg_apply, add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply]
  rw [partialChartChristoffel_symm φ cov htor hp (X p) (fderiv ℝ X p v)]
  module

/-- Prescribe a geodesic acceleration germ near any closed subset of the disk
chart, while keeping the parameter vector field globally smooth. -/
theorem exists_partialChart_geodesic_acceleration
    {X : ℝ × ℝ → ℝ × ℝ} (hX : ContDiff ℝ ∞ X)
    {K : Set (ℝ × ℝ)} (hK : IsClosed K) (hKφ : K ⊆ φ.source) :
    ∃ Y : ℝ × ℝ → ℝ × ℝ, ContDiff ℝ ∞ Y ∧
      ∀ p ∈ K, Y =ᶠ[𝓝 p] partialChartNormalAcceleration φ cov X :=
  exists_contDiff_vector_extension_near_closed hK φ.open_source hKφ
    (contDiffOn_partialChartNormalAcceleration φ cov hX)

end Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations
