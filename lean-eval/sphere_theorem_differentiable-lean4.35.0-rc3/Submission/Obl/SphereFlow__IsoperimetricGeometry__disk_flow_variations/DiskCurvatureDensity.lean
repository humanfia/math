import Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations.SymmetricFrame
import Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations.SurfaceCurvature
import Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations.DiskConnection

open Set Filter Bundle CovariantDerivative LeanEval.Geometry.SphereTheorem
open scoped Topology Manifold ContDiff

namespace Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations

open Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound
  (diskGram SurfaceFrame frameConnection partialChartField contMDiffOn_partialChartField partialChartField_apply)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]

variable {φ : PartialDiffeomorph 𝓘(ℝ, ℝ × ℝ) I (ℝ × ℝ) M ∞}
  {s : SurfaceFrame (I := I) φ.target}

theorem IsSymmetricChartFrame.area_orientation (hs : IsSymmetricChartFrame φ s)
    {p : ℝ × ℝ} (hp : p ∈ φ.source) :
    inner ℝ (s.first (φ p)) (mfderiv 𝓘(ℝ, ℝ × ℝ) I φ p (1, 0)) *
        inner ℝ (s.second (φ p)) (mfderiv 𝓘(ℝ, ℝ × ℝ) I φ p (0, 1)) -
      inner ℝ (s.first (φ p)) (mfderiv 𝓘(ℝ, ℝ × ℝ) I φ p (0, 1)) *
        inner ℝ (s.second (φ p)) (mfderiv 𝓘(ℝ, ℝ × ℝ) I φ p (1, 0)) =
    Real.sqrt (diskGram (I := I) RiemannianBundle.g φ p (1, 0) (1, 0) *
      diskGram (I := I) RiemannianBundle.g φ p (0, 1) (0, 1) -
      diskGram (I := I) RiemannianBundle.g φ p (1, 0) (0, 1) ^ 2) := by
  have h1 := hs p hp (1, 0)
  have h2 := hs p hp (0, 1)
  dsimp only at h1 h2
  simp only [mul_one, mul_zero, add_zero, zero_add] at h1 h2
  rw [h1.1, h2.2, h2.1, h1.2]
  have hAD := partialChart_principal_minors φ (φ.map_source hp)
  dsimp only at hAD
  rw [partialChartField_apply φ hp, partialChartField_apply φ hp] at hAD
  exact symmetric_coframe_det hAD.1 hAD.2

variable (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
  [ContMDiffCovariantDerivative cov ∞]

/-- Curvature in the positively oriented disk frame has density -K times
its positive metric area density. -/
theorem IsSymmetricChartFrame.curvature_density (hs : IsSymmetricChartFrame φ s)
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hdim : Module.finrank ℝ E = 2) {p : ℝ × ℝ} (hp : p ∈ φ.source) :
    let P := partialChartField φ ((1, 0) : ℝ × ℝ)
    let Q := partialChartField φ ((0, 1) : ℝ × ℝ)
    inner ℝ (curv cov P Q s.first (φ p)) (s.second (φ p)) =
      -SurfaceFrame.gaussianCurvature cov s (φ p) *
      Real.sqrt (diskGram (I := I) RiemannianBundle.g φ p (1, 0) (1, 0) *
        diskGram (I := I) RiemannianBundle.g φ p (0, 1) (0, 1) -
        diskGram (I := I) RiemannianBundle.g φ p (1, 0) (0, 1) ^ 2) := by
  intro P Q
  have h := SurfaceFrame.curvature_formula cov (s := s) htor hmet hdim φ.open_target
    (contMDiffOn_partialChartField φ (1, 0)) (contMDiffOn_partialChartField φ (0, 1))
    s.smooth_first (φ.map_source hp) (s.second (φ p))
  have hd := hs.area_orientation hp
  rw [← partialChartField_apply φ hp (1, 0), ← partialChartField_apply φ hp (0, 1)] at hd
  rw [real_inner_comm (s.first (φ p)) (Q (φ p)),
    real_inner_comm (s.first (φ p)) (P (φ p))] at h
  rw [← hd]
  rw [h]
  rw [real_inner_comm (s.second (φ p)) (P (φ p)),
    real_inner_comm (s.second (φ p)) (Q (φ p))]
  ring

theorem IsSymmetricChartFrame.connection_curl (hs : IsSymmetricChartFrame φ s)
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hdim : Module.finrank ℝ E = 2) {p : ℝ × ℝ} (hp : p ∈ φ.source) :
    let P := partialChartField φ ((1, 0) : ℝ × ℝ)
    let Q := partialChartField φ ((0, 1) : ℝ × ℝ)
    fderiv ℝ ((fun x => frameConnection cov s x (P x)) ∘ φ) p (0, 1) -
      fderiv ℝ ((fun x => frameConnection cov s x (Q x)) ∘ φ) p (1, 0) =
      SurfaceFrame.gaussianCurvature cov s (φ p) *
      Real.sqrt (diskGram (I := I) RiemannianBundle.g φ p (1, 0) (1, 0) *
        diskGram (I := I) RiemannianBundle.g φ p (0, 1) (0, 1) -
        diskGram (I := I) RiemannianBundle.g φ p (1, 0) (0, 1) ^ 2) := by
  have h := disk_connection_curl cov hdim hmet φ s hp
  dsimp only at h ⊢
  rw [hs.curvature_density cov htor hmet hdim hp] at h
  linarith

end Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations
