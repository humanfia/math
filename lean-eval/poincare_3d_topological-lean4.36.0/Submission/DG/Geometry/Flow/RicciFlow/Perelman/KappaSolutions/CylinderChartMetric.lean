-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Connection/LeviCivita/Koszul/Product.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/CylinderChartMetric.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Add
import Submission.DG.Geometry.Geodesic.Equation.Koszul
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.ShrinkingCylinderMetric
import Submission.DG.Geometry.Connection.ChartFrame.ChartSection
import Submission.DG.Geometry.Connection.LeviCivita.Chart.Metric
import Submission.DG.Analysis.Spectral.Tensor.ChartTensor.Inner.InnerBridge

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Connection/LeviCivita/Koszul/Product.lean ======
section



set_option autoImplicit false
noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

local instance productHorizontalOneNormedGroup : NormedAddCommGroup (E →L[ℝ] ℝ) :=
  inferInstance
local instance productHorizontalOneNormedSpace : NormedSpace ℝ (E →L[ℝ] ℝ) :=
  inferInstance
local instance productHorizontalTwoNormedGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) :=
  inferInstance
local instance productHorizontalTwoNormedSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) :=
  inferInstance
local instance productOneNormedGroup : NormedAddCommGroup ((E × ℝ) →L[ℝ] ℝ) :=
  inferInstance
local instance productOneNormedSpace : NormedSpace ℝ ((E × ℝ) →L[ℝ] ℝ) :=
  inferInstance
local instance productTwoNormedGroup : NormedAddCommGroup ((E × ℝ) →L[ℝ] (E × ℝ) →L[ℝ] ℝ) :=
  inferInstance
local instance productTwoNormedSpace : NormedSpace ℝ ((E × ℝ) →L[ℝ] (E × ℝ) →L[ℝ] ℝ) :=
  inferInstance


def lineProductMetricForm (B : E →L[ℝ] E →L[ℝ] ℝ) (c : ℝ) :
    (E × ℝ) →L[ℝ] (E × ℝ) →L[ℝ] ℝ :=
  c • B.bilinearComp (ContinuousLinearMap.fst ℝ E ℝ) (ContinuousLinearMap.fst ℝ E ℝ) +
    (ContinuousLinearMap.mul ℝ ℝ).bilinearComp
      (ContinuousLinearMap.snd ℝ E ℝ) (ContinuousLinearMap.snd ℝ E ℝ)

@[simp] theorem lineProductMetricForm_apply (B : E →L[ℝ] E →L[ℝ] ℝ)
    (c : ℝ) (v w : E × ℝ) :
    lineProductMetricForm B c v w = c * B v.1 w.1 + v.2 * w.2 := rfl


def lineProductMetricDerivative (D : E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) (c : ℝ) :
    (E × ℝ) →L[ℝ] (E × ℝ) →L[ℝ] (E × ℝ) →L[ℝ] ℝ :=
  let p := ContinuousLinearMap.fst ℝ E ℝ
  let pre : (E →L[ℝ] ℝ) →L[ℝ] (E × ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.compL ℝ (E × ℝ) E ℝ).flip p
  c • (ContinuousLinearMap.compL ℝ (E × ℝ) (E →L[ℝ] ℝ) ((E × ℝ) →L[ℝ] ℝ) pre).comp
    (D.bilinearComp p p)

@[simp] theorem lineProductMetricDerivative_apply
    (D : E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) (c : ℝ) (u v w : E × ℝ) :
    lineProductMetricDerivative D c u v w = c * D u.1 v.1 w.1 := rfl

private def lineProductHorizontalCLM :
    (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] (E × ℝ) →L[ℝ] (E × ℝ) →L[ℝ] ℝ :=
  let p := ContinuousLinearMap.fst ℝ E ℝ
  let pre : (E →L[ℝ] ℝ) →L[ℝ] (E × ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.compL ℝ (E × ℝ) E ℝ).flip p
  (ContinuousLinearMap.compL ℝ (E × ℝ) (E →L[ℝ] ℝ) ((E × ℝ) →L[ℝ] ℝ) pre).comp
    ((ContinuousLinearMap.compL ℝ (E × ℝ) E (E →L[ℝ] ℝ)).flip p)


theorem hasFDerivAt_lineProductMetricForm
    {B : E → E →L[ℝ] E →L[ℝ] ℝ} {D : E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ}
    {x : E × ℝ} (hB : HasFDerivAt B D x.1) (c : ℝ) :
    HasFDerivAt (fun y : E × ℝ => lineProductMetricForm (B y.1) c)
      (lineProductMetricDerivative D c) x := by
  have hfirst : HasFDerivAt (fun y : E × ℝ => B y.1)
      (D.comp (ContinuousLinearMap.fst ℝ E ℝ)) x :=
    hB.comp x (hasFDerivAt_fst (𝕜 := ℝ) (p := x))
  have hhorizontal := (lineProductHorizontalCLM (E := E)).hasFDerivAt.comp x hfirst
  have hproduct := (hhorizontal.const_smul c).add_const
    ((ContinuousLinearMap.mul ℝ ℝ).bilinearComp
      (ContinuousLinearMap.snd ℝ E ℝ) (ContinuousLinearMap.snd ℝ E ℝ))
  exact hproduct


theorem fderiv_lineProductMetricForm
    {B : E → E →L[ℝ] E →L[ℝ] ℝ} {x : E × ℝ}
    (hB : DifferentiableAt ℝ B x.1) (c : ℝ) :
    fderiv ℝ (fun y : E × ℝ => lineProductMetricForm (B y.1) c) x =
      lineProductMetricDerivative (fderiv ℝ B x.1) c :=
  (hasFDerivAt_lineProductMetricForm hB.hasFDerivAt c).fderiv


theorem lineProductMetricForm_isCoercive
    (B : E →L[ℝ] E →L[ℝ] ℝ) (hB : IsCoercive B) (c : ℝ) (hc : 0 < c) :
    IsCoercive (lineProductMetricForm B c) := by
  obtain ⟨mu, hmu, hbound⟩ := hB
  refine ⟨min (c * mu) 1, lt_min (mul_pos hc hmu) zero_lt_one, ?_⟩
  intro v
  have hBnonneg : 0 ≤ B v.1 v.1 :=
    (mul_nonneg (mul_nonneg hmu.le (norm_nonneg _)) (norm_nonneg _)).trans (hbound v.1)
  have hcnonneg : 0 ≤ c * B v.1 v.1 := mul_nonneg hc.le hBnonneg
  have hreal : ‖v.2‖ * ‖v.2‖ = v.2 * v.2 := by
    rw [Real.norm_eq_abs, ← abs_mul, abs_of_nonneg (mul_self_nonneg _)]
  rw [lineProductMetricForm_apply, Prod.norm_def]
  by_cases hnorm : ‖v.1‖ ≤ ‖v.2‖
  · rw [max_eq_right hnorm]
    have hle := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (min_le_right (c * mu) 1) (norm_nonneg v.2))
      (norm_nonneg v.2)
    have hle' : min (c * mu) 1 * ‖v.2‖ * ‖v.2‖ ≤ v.2 * v.2 := by
      simpa only [one_mul, hreal] using hle
    exact hle'.trans (le_add_of_nonneg_left hcnonneg)
  · rw [max_eq_left (le_of_lt (lt_of_not_ge hnorm))]
    calc
      min (c * mu) 1 * ‖v.1‖ * ‖v.1‖ ≤ c * (mu * ‖v.1‖ * ‖v.1‖) := by
        simpa only [mul_assoc] using mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (min_le_left (c * mu) 1) (norm_nonneg v.1))
          (norm_nonneg v.1)
      _ ≤ c * B v.1 v.1 := mul_le_mul_of_nonneg_left (hbound v.1) hc.le
      _ ≤ c * B v.1 v.1 + v.2 * v.2 := le_add_of_nonneg_right (mul_self_nonneg _)


theorem koszulCov_lineProduct
    (D : E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) (c : ℝ) (u v w : E × ℝ) :
    MetricKoszul.koszulCov (lineProductMetricDerivative D c) v w u =
      c * MetricKoszul.koszulCov D v.1 w.1 u.1 := by
  simp only [MetricKoszul.koszul_cov_apply, lineProductMetricDerivative_apply]
  ring

variable [FiniteDimensional ℝ E] [CompleteSpace E]


theorem koszulVec_lineProduct
    (B : E →L[ℝ] E →L[ℝ] ℝ) (hB : IsCoercive B)
    (D : E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) (c : ℝ) (hc : 0 < c) (v w : E × ℝ) :
    MetricKoszul.koszulVec (lineProductMetricForm_isCoercive B hB c hc)
        (lineProductMetricDerivative D c) v w =
      (MetricKoszul.koszulVec hB D v.1 w.1, 0) := by
  apply (lineProductMetricForm_isCoercive B hB c hc).bilin_injective
  apply ContinuousLinearMap.ext
  intro u
  calc
    _ = MetricKoszul.koszulCov (lineProductMetricDerivative D c) v w u :=
      DFunLike.congr_fun (MetricKoszul.apply_koszul_vec
        (lineProductMetricForm_isCoercive B hB c hc) (lineProductMetricDerivative D c) v w) u
    _ = c * MetricKoszul.koszulCov D v.1 w.1 u.1 := koszulCov_lineProduct D c u v w
    _ = c * B (MetricKoszul.koszulVec hB D v.1 w.1) u.1 :=
      congrArg (fun a : ℝ => c * a)
        (DFunLike.congr_fun (MetricKoszul.apply_koszul_vec hB D v.1 w.1) u.1).symm
    _ = lineProductMetricForm B c (MetricKoszul.koszulVec hB D v.1 w.1, 0) u := by
      simp only [lineProductMetricForm_apply, zero_mul, add_zero]


theorem koszulVec_lineProduct_scale_independent
    (B : E →L[ℝ] E →L[ℝ] ℝ) (hB : IsCoercive B)
    (D : E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ)
    (c d : ℝ) (hc : 0 < c) (hd : 0 < d) (v w : E × ℝ) :
    MetricKoszul.koszulVec (lineProductMetricForm_isCoercive B hB c hc)
        (lineProductMetricDerivative D c) v w =
      MetricKoszul.koszulVec (lineProductMetricForm_isCoercive B hB d hd)
        (lineProductMetricDerivative D d) v w :=
  (koszulVec_lineProduct B hB D c hc v w).trans (koszulVec_lineProduct B hB D d hd v w).symm

end DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
end
end
-- ====== end DifferentialGeometry/Geometry/Connection/LeviCivita/Koszul/Product.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/CylinderChartMetric.lean ======
section



set_option autoImplicit false
noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

open Bundle Manifold Set Filter
open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Tensor.Coordinates
  (chartCoordCLM chartGramBilin chartGramBilin_eq_innerJinv)
open DifferentialGeometry.TensorMetric (modelInnerAt_apply)
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor.Tensor0SRiemannian
open scoped Manifold ContDiff _root_.Topology BigOperators

private abbrev SphereModel := EuclideanSpace ℝ (Fin 2)
private abbrev CylinderModel := SphereModel × ℝ

private local instance cylinderSphereOneNormedGroup : NormedAddCommGroup (SphereModel →L[ℝ] ℝ) := inferInstance
private local instance cylinderSphereOneNormedSpace : NormedSpace ℝ (SphereModel →L[ℝ] ℝ) := inferInstance
private local instance cylinderSphereTwoNormedGroup : NormedAddCommGroup (SphereModel →L[ℝ] SphereModel →L[ℝ] ℝ) := inferInstance
private local instance cylinderSphereTwoNormedSpace : NormedSpace ℝ (SphereModel →L[ℝ] SphereModel →L[ℝ] ℝ) := inferInstance
private local instance cylinderOneNormedGroup : NormedAddCommGroup (CylinderModel →L[ℝ] ℝ) := inferInstance
private local instance cylinderOneNormedSpace : NormedSpace ℝ (CylinderModel →L[ℝ] ℝ) := inferInstance
private local instance cylinderTwoNormedGroup : NormedAddCommGroup (CylinderModel →L[ℝ] CylinderModel →L[ℝ] ℝ) := inferInstance
private local instance cylinderTwoNormedSpace : NormedSpace ℝ (CylinderModel →L[ℝ] CylinderModel →L[ℝ] ℝ) := inferInstance

private local instance cylinderChartSphereDimension :
    Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩

private theorem cylinder_chart_source (p x : SpatialNeckCylinder)
    (hx : x.1 ∈ (chartAt SphereModel p.1).source) :
    x ∈ (chartAt (ModelProd SphereModel ℝ) p).source := by
  exact ⟨hx, mem_univ x.2⟩

private theorem cylinder_mfderiv_prodMap_space (x : SpatialNeckCylinder)
    (f : SpatialNeckSphere → SphereModel)
    (hf : MDifferentiableAt (𝓡 2) 𝓘(ℝ, SphereModel) f x.1) :
    mfderiv SpatialNeckCylinderModel 𝓘(ℝ, CylinderModel) (Prod.map f id) x =
      (mfderiv (𝓡 2) 𝓘(ℝ, SphereModel) f x.1).prodMap
        (ContinuousLinearMap.id ℝ ℝ) := by
  rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
  rw [mfderiv_prodMap hf mdifferentiableAt_id, mfderiv_id]
  rfl


theorem cylinder_trivToE (p x : SpatialNeckCylinder)
    (hx : x.1 ∈ (chartAt SphereModel p.1).source)
    (v : TangentSpace SpatialNeckCylinderModel x) :
    trivToE (I := SpatialNeckCylinderModel) p x v =
      (trivToE (I := 𝓡 2) p.1 x.1 v.1, v.2) := by
  have hprod := cylinder_chart_source p x hx
  have hfun : (extChartAt SpatialNeckCylinderModel p : SpatialNeckCylinder → CylinderModel) =
      Prod.map (extChartAt (𝓡 2) p.1) id := by
    rw [extChartAt_prod]
    rfl
  rw [trivToE, TangentBundle.continuousLinearMapAt_trivializationAt hprod, hfun]
  rw [cylinder_mfderiv_prodMap_space x _ (mdifferentiableAt_extChartAt hx)]
  rw [trivToE, TangentBundle.continuousLinearMapAt_trivializationAt hx]
  rfl


theorem cylinder_trivFromE (p x : SpatialNeckCylinder)
    (hx : x.1 ∈ (chartAt SphereModel p.1).source) (v : CylinderModel) :
    trivFromE (I := SpatialNeckCylinderModel) p x v =
      (trivFromE (I := 𝓡 2) p.1 x.1 v.1, v.2) := by
  have hprod : x ∈ (trivializationAt CylinderModel
      (TangentSpace SpatialNeckCylinderModel) p).baseSet := by
    rw [TangentBundle.trivializationAt_baseSet]
    exact cylinder_chart_source p x hx
  have hsphere : x.1 ∈ (trivializationAt SphereModel (TangentSpace (𝓡 2)) p.1).baseSet := by
    rw [TangentBundle.trivializationAt_baseSet]
    exact hx
  let w := trivFromE (I := SpatialNeckCylinderModel) p x v
  have hpair : (trivToE (I := 𝓡 2) p.1 x.1 w.1, w.2) = v :=
    (cylinder_trivToE p x hx w).symm.trans
      (trivToE_trivFromE (I := SpatialNeckCylinderModel) p hprod v)
  have hsecond := congrArg (fun z : CylinderModel => z.2) hpair
  change (w : CylinderModel) = (trivFromE (I := 𝓡 2) p.1 x.1 v.1, v.2)
  apply Prod.ext
  · have hh := congrArg (trivFromE (I := 𝓡 2) p.1 x.1) (congrArg Prod.fst hpair)
    exact (trivFromE_trivToE (I := 𝓡 2) p.1 hsphere w.1).symm.trans hh
  · exact hsecond


theorem shrinkingCylinder_chartGramBilin (s : ℝ) (hs : s < 1)
    (p x : SpatialNeckCylinder) (hx : x.1 ∈ (chartAt SphereModel p.1).source) :
    chartGramBilin (scalarOneShrinkingCylinderMetric s hs) p x =
      lineProductMetricForm
        (chartGramBilin (roundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2)) p.1 x.1)
        (2 * (1 - s)) := by
  apply ContinuousLinearMap.ext
  intro v
  apply ContinuousLinearMap.ext
  intro w
  calc
    _ = (scalarOneShrinkingCylinderMetric s hs).inner x
        (trivFromE (I := SpatialNeckCylinderModel) p x v)
        (trivFromE (I := SpatialNeckCylinderModel) p x w) := by
      simp only [chartGramBilin_eq_innerJinv, modelInnerAt_apply, chartJinv_apply,
        ContinuousLinearEquiv.symm_apply_apply]
    _ = 2 * (1 - s) *
        (roundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2)).inner x.1
          (trivFromE (I := 𝓡 2) p.1 x.1 v.1) (trivFromE (I := 𝓡 2) p.1 x.1 w.1) +
        v.2 * w.2 := by
      rw [cylinder_trivFromE p x hx v, cylinder_trivFromE p x hx w]
      exact scalarOneShrinkingCylinderMetric_inner s hs x.1 x.2 _ _ v.2 w.2
    _ = _ := by
      simp only [lineProductMetricForm_apply, chartGramBilin_eq_innerJinv,
        modelInnerAt_apply, chartJinv_apply, ContinuousLinearEquiv.symm_apply_apply]


theorem shrinkingCylinder_chartGramBilin_in_coordinates (s : ℝ) (hs : s < 1)
    (p : SpatialNeckCylinder) (y : CylinderModel)
    (hy : y ∈ (extChartAt SpatialNeckCylinderModel p).target) :
    chartGramBilin (scalarOneShrinkingCylinderMetric s hs) p
        ((extChartAt SpatialNeckCylinderModel p).symm y) =
      lineProductMetricForm
        (chartGramBilin (roundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2))
          p.1 ((extChartAt (𝓡 2) p.1).symm y.1)) (2 * (1 - s)) := by
  have hsource := (extChartAt SpatialNeckCylinderModel p).map_target hy
  rw [extChartAt_source] at hsource
  have hx : ((extChartAt SpatialNeckCylinderModel p).symm y).1 ∈
      (chartAt SphereModel p.1).source := hsource.1
  have hform := shrinkingCylinder_chartGramBilin s hs p _ hx
  have hfst : ((extChartAt SpatialNeckCylinderModel p).symm y).1 =
      (extChartAt (𝓡 2) p.1).symm y.1 := by
    rw [extChartAt_prod]
    rfl
  rw [hfst] at hform
  exact hform

private theorem chartGramBilin_coordinates_differentiableAt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (g : SmoothRiemannianMetric I M) (p : M) {y : E}
    (hy : y ∈ interior (extChartAt I p).target) :
    DifferentiableAt ℝ (fun u => chartGramBilin g p ((extChartAt I p).symm u)) y := by
  classical
  let : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
  let : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
  let : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
  let : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
  change DifferentiableAt ℝ (fun u =>
    ∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
      chartGramOnE g p i j u • (chartCoordCLM E i).smulRight (chartCoordCLM E j)) y
  refine DifferentiableAt.fun_sum (fun i _ => ?_)
  refine DifferentiableAt.fun_sum (fun j _ => ?_)
  exact (chartGramOnE_differentiableAt_int g p i j hy).smul_const _


theorem shrinkingCylinder_chartGramBilin_hasFDerivAt (s : ℝ) (hs : s < 1)
    (p : SpatialNeckCylinder) (y : CylinderModel)
    (hy : y ∈ (extChartAt SpatialNeckCylinderModel p).target) :
    HasFDerivAt (fun u => chartGramBilin (scalarOneShrinkingCylinderMetric s hs) p
        ((extChartAt SpatialNeckCylinderModel p).symm u))
      (lineProductMetricDerivative
        (fderiv ℝ (fun u => chartGramBilin
          (roundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2)) p.1
          ((extChartAt (𝓡 2) p.1).symm u)) y.1) (2 * (1 - s))) y := by
  have hyprod := hy
  rw [extChartAt_prod] at hyprod
  have hysphere : y.1 ∈ interior (extChartAt (𝓡 2) p.1).target := by
    rw [(isOpen_extChartAt_target (I := 𝓡 2) p.1).interior_eq]
    exact hyprod.1
  have hB := chartGramBilin_coordinates_differentiableAt
    (roundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2)) p.1 hysphere
  apply (hasFDerivAt_lineProductMetricForm (x := y) hB.hasFDerivAt (2 * (1 - s))).congr_of_eventuallyEq
  filter_upwards [(isOpen_extChartAt_target (I := SpatialNeckCylinderModel) p).mem_nhds hy]
    with u hu
  exact shrinkingCylinder_chartGramBilin_in_coordinates s hs p u hu


theorem shrinkingCylinder_chartGramBilin_fderiv (s : ℝ) (hs : s < 1)
    (p : SpatialNeckCylinder) (y : CylinderModel)
    (hy : y ∈ (extChartAt SpatialNeckCylinderModel p).target) :
    fderiv ℝ (fun u => chartGramBilin (scalarOneShrinkingCylinderMetric s hs) p
        ((extChartAt SpatialNeckCylinderModel p).symm u)) y =
      lineProductMetricDerivative
        (fderiv ℝ (fun u => chartGramBilin
          (roundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2)) p.1
          ((extChartAt (𝓡 2) p.1).symm u)) y.1) (2 * (1 - s)) :=
  (shrinkingCylinder_chartGramBilin_hasFDerivAt s hs p y hy).fderiv

end DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/CylinderChartMetric.lean ======
