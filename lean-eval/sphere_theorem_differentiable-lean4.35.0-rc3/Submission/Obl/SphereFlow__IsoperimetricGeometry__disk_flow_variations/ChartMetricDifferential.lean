import Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations.CovariantChart
import Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations.PlanarMetricForm

open Set Filter Bundle CovariantDerivative LeanEval.Geometry.SphereTheorem
open scoped Topology Manifold ContDiff

namespace Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations

open Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound
  (diskGram partialChartField contMDiffOn_partialChartField partialChartField_apply fderiv_comp_partialChart)

open Submission.Obl.constant_curvature_sphere

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]

variable (φ : PartialDiffeomorph 𝓘(ℝ, ℝ × ℝ) I (ℝ × ℝ) M ∞)

lemma contDiffOn_partialChartGram (a b : ℝ × ℝ) :
    ContDiffOn ℝ ∞ (fun p => diskGram (I := I) RiemannianBundle.g φ p a b) φ.source := by
  have h := ((contMDiffOn_inner_fields φ.open_target
    (contMDiffOn_partialChartField φ a) (contMDiffOn_partialChartField φ b)).comp
    φ.contMDiffOn_toFun (fun _ hp => φ.map_source hp)).contDiffOn
  apply h.congr
  intro p hp
  dsimp only [Function.comp_apply]
  rw [partialChartField_apply φ hp, partialChartField_apply φ hp]
  rfl

lemma contDiffOn_partialChartMetricForm :
    ContDiffOn ℝ ∞ (diskMetricForm (I := I) RiemannianBundle.g φ) φ.source :=
  contDiffOn_planarMetricForm (contDiffOn_partialChartGram φ (1, 0) (1, 0))
    (contDiffOn_partialChartGram φ (1, 0) (0, 1)) (contDiffOn_partialChartGram φ (0, 1) (0, 1))

variable (cov : CovariantDerivative I E (TangentSpace I : M → Type _))

set_option backward.isDefEq.respectTransparency false in
theorem fderiv_partialChartGram (hmet : IsMetricCompatible cov)
    {p : ℝ × ℝ} (hp : p ∈ φ.source) (v a b : ℝ × ℝ) :
    fderiv ℝ (fun q => diskGram (I := I) RiemannianBundle.g φ q a b) p v =
      inner ℝ (cov (partialChartField φ a) (φ p) (mfderiv 𝓘(ℝ, ℝ × ℝ) I φ p v))
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I φ p b) +
        inner ℝ (mfderiv 𝓘(ℝ, ℝ × ℝ) I φ p a)
          (cov (partialChartField φ b) (φ p) (mfderiv 𝓘(ℝ, ℝ × ℝ) I φ p v)) := by
  let f := fun x => inner ℝ (partialChartField φ a x) (partialChartField φ b x)
  have hPa := contMDiffOn_partialChartField φ a
  have hPb := contMDiffOn_partialChartField φ b
  have hf := contMDiffOn_inner_fields φ.open_target hPa hPb
  have he : (fun q => diskGram (I := I) RiemannianBundle.g φ q a b) =ᶠ[𝓝 p] (f ∘ φ) := by
    filter_upwards [φ.open_source.mem_nhds hp] with q hq
    dsimp only [f, Function.comp_apply]
    rw [partialChartField_apply φ hq, partialChartField_apply φ hq]
    rfl
  have hm := metricCompatible_on cov hmet φ.open_target hPa hPb (φ.map_source hp)
    (mfderiv 𝓘(ℝ, ℝ × ℝ) I φ p v)
  rw [partialChartField_apply φ hp a, partialChartField_apply φ hp b] at hm
  calc
    _ = fderiv ℝ (f ∘ φ) p v := DFunLike.congr_fun (he.fderiv_eq (𝕜 := ℝ)) v
    _ = mvfderiv I f (φ p) (partialChartField φ v (φ p)) :=
      fderiv_comp_partialChart φ hp
        ((hf.contMDiffAt (φ.open_target.mem_nhds (φ.map_source hp))).mdifferentiableAt (by simp)) v
    _ = _ := by rw [partialChartField_apply φ hp]; exact hm

end Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations
