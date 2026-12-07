import Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations.CovariantCoordinates
import Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations.VariationEnergy
import Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations.SurfaceCurvature

open Set Filter Bundle CovariantDerivative LeanEval.Geometry.SphereTheorem VectorField
open scoped Topology Manifold ContDiff

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 100000

namespace Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations

open Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound
  (SurfaceFrame partialChartField contMDiffOn_partialChartField partialChartField_apply partialChartField_commute)

open Submission.Obl.constant_curvature_sphere

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

variable (φ : PartialDiffeomorph 𝓘(ℝ, ℝ × ℝ) I (ℝ × ℝ) M ∞)
  (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
  [ContMDiffCovariantDerivative cov ∞]

lemma fderiv_partialChartChristoffel_apply {p : ℝ × ℝ}
    (hp : p ∈ φ.source) (v a b : ℝ × ℝ) :
    fderiv ℝ (fun q => partialChartChristoffel φ cov q a b) p v =
      fderiv ℝ (partialChartChristoffel φ cov) p v a b := by
  have hC := ((contDiffOn_partialChartChristoffel φ cov).contDiffAt
    (φ.open_source.mem_nhds hp)).differentiableAt (by simp)
  have h := (hC.hasFDerivAt.clm_apply (hasFDerivAt_const a p)).clm_apply
    (hasFDerivAt_const b p)
  simpa using DFunLike.congr_fun h.fderiv v

lemma fderiv_partialChartChristoffel_symm (htor : cov.torsion = 0)
    {p : ℝ × ℝ} (hp : p ∈ φ.source) (v a b : ℝ × ℝ) :
    fderiv ℝ (partialChartChristoffel φ cov) p v a b =
      fderiv ℝ (partialChartChristoffel φ cov) p v b a := by
  have he : (fun q => partialChartChristoffel φ cov q a b) =ᶠ[𝓝 p]
      (fun q => partialChartChristoffel φ cov q b a) := by
    filter_upwards [φ.open_source.mem_nhds hp] with q hq
    exact partialChartChristoffel_symm φ cov htor hq a b
  rw [← fderiv_partialChartChristoffel_apply φ cov hp,
    ← fderiv_partialChartChristoffel_apply φ cov hp, he.fderiv_eq]

lemma partialChartCoordinates_cov_cov {p : ℝ × ℝ}
    (hp : p ∈ φ.source) (v w z : ℝ × ℝ) :
    partialChartCoordinates φ
      (fun x => cov (fun y => cov (partialChartField φ z) y (partialChartField φ w y)) x
        (partialChartField φ v x)) (φ p) =
      fderiv ℝ (partialChartChristoffel φ cov) p v w z +
        partialChartChristoffel φ cov p v (partialChartChristoffel φ cov p w z) := by
  let A := fun x => cov (partialChartField φ z) x (partialChartField φ w x)
  have hA := contMDiffOn_cov_apply cov φ.open_target
    (contMDiffOn_partialChartField φ w) (contMDiffOn_partialChartField φ z)
  have he : (partialChartCoordinates φ A ∘ φ) =ᶠ[𝓝 p]
      (fun q => partialChartChristoffel φ cov q w z) := by
    filter_upwards [φ.open_source.mem_nhds hp] with q hq
    exact (partialChartChristoffel_eq_coordinates φ cov hq w z).symm
  have h := cov_partialChartCoordinates φ cov hA hp v
  rw [he.fderiv_eq, ← partialChartChristoffel_eq_coordinates φ cov hp,
    fderiv_partialChartChristoffel_apply φ cov hp] at h
  exact h

/-- The usual Christoffel formula is the coordinate representation of the
actual manifold curvature tensor. -/
theorem partialChartCoordinates_curv {p : ℝ × ℝ}
    (hp : p ∈ φ.source) (v w z : ℝ × ℝ) :
    partialChartCoordinates φ
      (curv cov (partialChartField φ v) (partialChartField φ w) (partialChartField φ z)) (φ p) =
      Variation.curvature (partialChartChristoffel φ cov) p v w z := by
  let R : TangentSpace I (φ p) →L[ℝ] (ℝ × ℝ) :=
    mfderiv I 𝓘(ℝ, ℝ × ℝ) φ.symm (φ p)
  change R
    ((cov (fun x => cov (partialChartField φ z) x (partialChartField φ w x)) (φ p)
        (partialChartField φ v (φ p)) -
      cov (fun x => cov (partialChartField φ z) x (partialChartField φ v x)) (φ p)
        (partialChartField φ w (φ p))) -
      cov (partialChartField φ z) (φ p)
        (mlieBracket I (partialChartField φ v) (partialChartField φ w) (φ p))) = _
  rw [partialChartField_commute φ v w (φ.map_source hp), map_zero, sub_zero, map_sub]
  change partialChartCoordinates φ
      (fun x => cov (fun y => cov (partialChartField φ z) y (partialChartField φ w y)) x
        (partialChartField φ v x)) (φ p) -
    partialChartCoordinates φ
      (fun x => cov (fun y => cov (partialChartField φ z) y (partialChartField φ v y)) x
        (partialChartField φ w x)) (φ p) = _
  rw [partialChartCoordinates_cov_cov φ cov hp, partialChartCoordinates_cov_cov φ cov hp]
  unfold Variation.curvature
  abel

variable [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]

theorem partialChartChristoffel_curvature_pairing (hdim : Module.finrank ℝ E = 2)
    (htor : cov.torsion = 0) (hmet : LeanEval.Geometry.SphereTheorem.IsMetricCompatible cov)
    (s : SurfaceFrame (I := I) φ.target) {p : ℝ × ℝ} (hp : p ∈ φ.source)
    (v w z a : ℝ × ℝ) :
    diskMetricForm (I := I) RiemannianBundle.g φ p
        (Variation.curvature (partialChartChristoffel φ cov) p v w z) a =
      SurfaceFrame.gaussianCurvature cov s (φ p) *
        (diskMetricForm (I := I) RiemannianBundle.g φ p w z *
            diskMetricForm (I := I) RiemannianBundle.g φ p v a -
          diskMetricForm (I := I) RiemannianBundle.g φ p v z *
            diskMetricForm (I := I) RiemannianBundle.g φ p w a) := by
  have h := SurfaceFrame.curvature_formula cov (s := s) htor hmet hdim φ.open_target
    (contMDiffOn_partialChartField φ v) (contMDiffOn_partialChartField φ w)
    (contMDiffOn_partialChartField φ z) (φ.map_source hp)
    (mfderiv 𝓘(ℝ, ℝ × ℝ) I φ p a)
  simp only [partialChartField_apply φ hp] at h
  rw [← partialChartCoordinates_curv φ cov hp]
  simp only [diskMetricForm_apply]
  change inner ℝ
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I φ p
        (mfderiv I 𝓘(ℝ, ℝ × ℝ) φ.symm (φ p)
          (curv cov (partialChartField φ v) (partialChartField φ w) (partialChartField φ z) (φ p))))
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I φ p a) = _
  rw [partialChart_mfderiv_inverse_apply φ hp]
  exact h

end Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations
