import Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations.ChartCoordinates
import Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations.PlaneTrace

open Set Filter Bundle CovariantDerivative
open scoped Topology Manifold ContDiff

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 100000

namespace Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations

open Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound
  (diskGram)

lemma bilinear_gram_det_variation
    (G : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ) (hG : ∀ a b, G a b = G b a)
    (L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) :
    (G (L (1, 0)) (1, 0) + G (1, 0) (L (1, 0))) * G (0, 1) (0, 1) +
      G (1, 0) (1, 0) * (G (L (0, 1)) (0, 1) + G (0, 1) (L (0, 1))) -
      2 * G (1, 0) (0, 1) * (G (L (1, 0)) (0, 1) + G (1, 0) (L (0, 1))) =
      2 * (G (1, 0) (1, 0) * G (0, 1) (0, 1) - G (1, 0) (0, 1) ^ 2) * planeTrace L := by
  rw [hG (L (1, 0)) (1, 0), hG (L (0, 1)) (0, 1), hG (L (1, 0)) (0, 1)]
  rw [plane_clm_apply (G (1, 0)) (L (1, 0)), plane_clm_apply (G (0, 1)) (L (0, 1)),
    plane_clm_apply (G (0, 1)) (L (1, 0)), plane_clm_apply (G (1, 0)) (L (0, 1))]
  simp only [smul_eq_mul, hG (0, 1) (1, 0), planeTrace_apply]
  ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]

variable (φ : PartialDiffeomorph 𝓘(ℝ, ℝ × ℝ) I (ℝ × ℝ) M ∞)

noncomputable def partialChartAreaDensity (p : ℝ × ℝ) : ℝ :=
  let G := diskMetricForm (I := I) RiemannianBundle.g φ p
  Real.sqrt (G (1, 0) (1, 0) * G (0, 1) (0, 1) - G (1, 0) (0, 1) ^ 2)

lemma partialChartAreaDensity_eq (p : ℝ × ℝ) :
    partialChartAreaDensity φ p = Real.sqrt
      (diskGram (I := I) RiemannianBundle.g φ p (1, 0) (1, 0) *
        diskGram (I := I) RiemannianBundle.g φ p (0, 1) (0, 1) -
        diskGram (I := I) RiemannianBundle.g φ p (1, 0) (0, 1) ^ 2) := by
  simp only [partialChartAreaDensity, diskMetricForm_apply]

lemma partialChartAreaDensity_pos {p : ℝ × ℝ} (hp : p ∈ φ.source) :
    0 < partialChartAreaDensity φ p := by
  rw [partialChartAreaDensity_eq]
  exact Real.sqrt_pos.mpr (gram_det_pos_of_injective RiemannianBundle.g _
    ((φ.isLocalDiffeomorphAt _ _ _ hp).isInvertible_mfderiv (by simp)).bijective.1)

variable (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
  [ContMDiffCovariantDerivative cov ∞]

/-- The derivative of the area density is the Christoffel trace times the density. -/
theorem fderiv_partialChartAreaDensity
    (hmet : LeanEval.Geometry.SphereTheorem.IsMetricCompatible cov)
    {p : ℝ × ℝ} (hp : p ∈ φ.source) (v : ℝ × ℝ) :
    fderiv ℝ (partialChartAreaDensity φ) p v =
      partialChartAreaDensity φ p * planeTrace (partialChartChristoffel φ cov p v) := by
  let G := diskMetricForm (I := I) RiemannianBundle.g φ
  have hG := ((contDiffOn_partialChartMetricForm φ).contDiffAt
    (φ.open_source.mem_nhds hp)).differentiableAt (by simp)
  have hA := (hG.hasFDerivAt.clm_apply (hasFDerivAt_const ((1, 0) : ℝ × ℝ) p)).clm_apply
    (hasFDerivAt_const ((1, 0) : ℝ × ℝ) p)
  have hB := (hG.hasFDerivAt.clm_apply (hasFDerivAt_const ((1, 0) : ℝ × ℝ) p)).clm_apply
    (hasFDerivAt_const ((0, 1) : ℝ × ℝ) p)
  have hC := (hG.hasFDerivAt.clm_apply (hasFDerivAt_const ((0, 1) : ℝ × ℝ) p)).clm_apply
    (hasFDerivAt_const ((0, 1) : ℝ × ℝ) p)
  have hdet : 0 < G p (1, 0) (1, 0) * G p (0, 1) (0, 1) - G p (1, 0) (0, 1) ^ 2 := by
    exact Real.sqrt_pos.mp (partialChartAreaDensity_pos φ hp)
  have h := ((hA.mul hC).sub (hB.pow 2)).sqrt hdet.ne'
  have he := DFunLike.congr_fun h.fderiv v
  change fderiv ℝ (partialChartAreaDensity φ) p v = _ at he
  rw [he]
  simp only [sub_apply, add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    zero_apply, map_zero, zero_add, add_zero, smul_apply, smul_eq_mul]
  rw [partialChartChristoffel_compatible φ cov hmet hp,
    partialChartChristoffel_compatible φ cov hmet hp,
    partialChartChristoffel_compatible φ cov hmet hp]
  have hs : partialChartAreaDensity φ p ≠ 0 := (partialChartAreaDensity_pos φ hp).ne'
  have hsq : partialChartAreaDensity φ p ^ 2 =
      G p (1, 0) (1, 0) * G p (0, 1) (0, 1) - G p (1, 0) (0, 1) ^ 2 :=
    Real.sq_sqrt hdet.le
  have hAlg := bilinear_gram_det_variation (G p) (fun a b => planarMetricForm_symm _ _ _ a b)
    (partialChartChristoffel φ cov p v)
  change _ = partialChartAreaDensity φ p * planeTrace (partialChartChristoffel φ cov p v)
  convert_to (2 * (G p (1, 0) (1, 0) * G p (0, 1) (0, 1) - G p (1, 0) (0, 1) ^ 2) *
      planeTrace (partialChartChristoffel φ cov p v)) / (2 * partialChartAreaDensity φ p) = _ using 1
  · rw [← hAlg]
    simp only [partialChartAreaDensity, G, Pi.mul_apply, Pi.sub_apply]
    ring
  rw [← hsq]
  field_simp

end Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations
