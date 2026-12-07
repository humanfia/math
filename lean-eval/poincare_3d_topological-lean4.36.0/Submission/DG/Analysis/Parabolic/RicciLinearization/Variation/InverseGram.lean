-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Parabolic/PrincipalSymbol/Defs.lean, DifferentialGeometry/Analysis/Parabolic/DeTurckLinearization/Operator.lean, DifferentialGeometry/Analysis/Parabolic/RicciLinearization/Variation/InverseGram.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Operator.Hessian.TraceFormula
import Submission.DG.Geometry.Metric.LieDerivative.Basic
import Submission.DG.Geometry.Metric.DeTurck.VectorField
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Const

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Parabolic/PrincipalSymbol/Defs.lean ======
section

open DifferentialGeometry.Geometry.Operator


noncomputable section

open Bundle Manifold Set
open scoped Manifold Topology ContDiff Matrix

namespace DifferentialGeometry
namespace PDE
namespace DeTurck

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

abbrev OperatorSymbol (F : M → Type*)
    [∀ x, AddCommGroup (F x)] [∀ x, Module ℝ (F x)] : Type _ :=
  ∀ x : M, E → (F x →ₗ[ℝ] F x)

variable (I M) in
abbrev TensorSymbol : Type _ :=
  OperatorSymbol (E := E)
    (fun x : M => TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ)

variable (M) in
abbrev ScalarSymbol : Type _ :=
  OperatorSymbol (E := E) (fun _ : M => ℝ)

def metricCovectorNormSq (g : SmoothRiemannianMetric I M) (x : M) (ξ : E) : ℝ :=
  ∑ i : Fin (Module.finrank ℝ E),
    ∑ j : Fin (Module.finrank ℝ E),
      chartInvGramMatrix (I := I) g x x i j *
        ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ i) * ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ j)

omit [NeZero (Module.finrank ℝ E)] in
@[simp] lemma metricCovectorNormSq_def (g : SmoothRiemannianMetric I M) (x : M) (ξ : E) :
    metricCovectorNormSq (I := I) g x ξ =
      ∑ i : Fin (Module.finrank ℝ E),
        ∑ j : Fin (Module.finrank ℝ E),
          chartInvGramMatrix (I := I) g x x i j *
            ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ i) * ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ j) := rfl

omit [NeZero (Module.finrank ℝ E)] in
lemma metricCovectorNormSq_zero (g : SmoothRiemannianMetric I M) (x : M) :
    metricCovectorNormSq (I := I) g x 0 = 0 := by
  simp [metricCovectorNormSq]

omit [NeZero (Module.finrank ℝ E)] in
private lemma chartInvGramMatrix_self_posDef (g : SmoothRiemannianMetric I M) (x : M) :
    (chartInvGramMatrix (I := I) g x x).PosDef := by
  have hx : x ∈ (trivializationAt E (TangentSpace I) x).baseSet := by
    rw [trivializationAt_baseSet_eq_chartAt_source]
    exact mem_chart_source H x
  have hG : (DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g x x).PosDef :=
    DifferentialGeometry.Tensor.Coordinates.chartGramMatrix_posDef (I := I) g x hx
  rw [chartInvGramMatrix]
  exact hG.inv

omit [NeZero (Module.finrank ℝ E)] in
private lemma metricCovectorNormSq_eq_dotProduct_mulVec
    (g : SmoothRiemannianMetric I M) (x : M) (ξ : E) :
    metricCovectorNormSq (I := I) g x ξ =
      star (fun i => (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ i) ⬝ᵥ
        (chartInvGramMatrix (I := I) g x x) *ᵥ
          (fun i => (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ i) := by
  classical
  rw [metricCovectorNormSq_def]
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_trivial]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  ring

omit [NeZero (Module.finrank ℝ E)] in
theorem metricCovectorNormSq_nonneg (g : SmoothRiemannianMetric I M) (x : M) (ξ : E) :
    0 ≤ metricCovectorNormSq (I := I) g x ξ := by
  classical
  rw [metricCovectorNormSq_eq_dotProduct_mulVec]
  exact (chartInvGramMatrix_self_posDef (I := I) g x).posSemidef.dotProduct_mulVec_nonneg _

omit [NeZero (Module.finrank ℝ E)] in
theorem metricCovectorNormSq_pos (g : SmoothRiemannianMetric I M) (x : M)
    {ξ : E} (hξ : ξ ≠ 0) :
    0 < metricCovectorNormSq (I := I) g x ξ := by
  classical
  rw [metricCovectorNormSq_eq_dotProduct_mulVec]
  have hcoord : (fun i => (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ i) ≠ 0 := by
    intro hzero
    apply hξ
    have hrepr : (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ = 0 := by
      ext i
      exact congrFun hzero i
    have := congrArg (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr.symm hrepr
    simpa using this
  exact (chartInvGramMatrix_self_posDef (I := I) g x).dotProduct_mulVec_pos hcoord

def isotropicSymbol (F : M → Type*)
    [∀ x, AddCommGroup (F x)] [∀ x, Module ℝ (F x)] (c : M → E → ℝ) :
    OperatorSymbol (E := E) F :=
  fun x ξ => (c x ξ) • LinearMap.id

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    [TopologicalSpace M] in
@[simp] lemma isotropicSymbol_apply (F : M → Type*)
    [∀ x, AddCommGroup (F x)] [∀ x, Module ℝ (F x)] (c : M → E → ℝ) (x : M) (ξ : E) :
    isotropicSymbol (E := E) F c x ξ = (c x ξ) • LinearMap.id := rfl

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    [TopologicalSpace M] in
@[simp] lemma isotropicSymbol_apply_apply (F : M → Type*)
    [∀ x, AddCommGroup (F x)] [∀ x, Module ℝ (F x)] (c : M → E → ℝ) (x : M) (ξ : E)
    (v : F x) :
    isotropicSymbol (E := E) F c x ξ v = (c x ξ) • v := by
  rw [isotropicSymbol_apply]
  rfl

def deTurckSymbolCoeff (g : SmoothRiemannianMetric I M) : M → E → ℝ :=
  fun x ξ => -metricCovectorNormSq (I := I) g x ξ

omit [NeZero (Module.finrank ℝ E)] in
@[simp] lemma deTurckSymbolCoeff_apply (g : SmoothRiemannianMetric I M) (x : M) (ξ : E) :
    deTurckSymbolCoeff (I := I) g x ξ = -metricCovectorNormSq (I := I) g x ξ := rfl

def IsStrictlyParabolic (F : M → Type*)
    [∀ x, AddCommGroup (F x)] [∀ x, Module ℝ (F x)]
    (g : SmoothRiemannianMetric I M) (σ : OperatorSymbol (E := E) F) : Prop :=
  ∀ x : M, ∀ ξ : E, ξ ≠ 0 →
    σ x ξ = isotropicSymbol (E := E) F (deTurckSymbolCoeff (I := I) g) x ξ

omit [NeZero (Module.finrank ℝ E)] in
lemma isStrictlyParabolic_iff (F : M → Type*)
    [∀ x, AddCommGroup (F x)] [∀ x, Module ℝ (F x)]
    (g : SmoothRiemannianMetric I M) (σ : OperatorSymbol (E := E) F) :
    IsStrictlyParabolic (E := E) F g σ ↔
      ∀ x : M, ∀ ξ : E, ξ ≠ 0 →
        σ x ξ = (-metricCovectorNormSq (I := I) g x ξ) • LinearMap.id :=
  Iff.rfl

omit [NeZero (Module.finrank ℝ E)] in
theorem isStrictlyParabolic_isotropic_deTurckSymbolCoeff (F : M → Type*)
    [∀ x, AddCommGroup (F x)] [∀ x, Module ℝ (F x)] (g : SmoothRiemannianMetric I M) :
    IsStrictlyParabolic (E := E) F g
      (isotropicSymbol (E := E) F (deTurckSymbolCoeff (I := I) g)) :=
  fun _ _ _ => rfl

def secondOrderSymbol (F : M → Type*)
    [∀ x, AddCommGroup (F x)] [∀ x, Module ℝ (F x)]
    (a : M → Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ) :
    OperatorSymbol (E := E) F :=
  fun x ξ =>
    (-∑ i : Fin (Module.finrank ℝ E),
        ∑ j : Fin (Module.finrank ℝ E),
          a x i j * ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ i) * ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ j)) •
      LinearMap.id

omit [NeZero (Module.finrank ℝ E)] [TopologicalSpace M] in
@[simp] lemma secondOrderSymbol_apply (F : M → Type*)
    [∀ x, AddCommGroup (F x)] [∀ x, Module ℝ (F x)]
    (a : M → Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ)
    (x : M) (ξ : E) :
    secondOrderSymbol (E := E) F a x ξ =
      (-∑ i : Fin (Module.finrank ℝ E),
          ∑ j : Fin (Module.finrank ℝ E),
            a x i j * ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ i) *
              ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ j)) • LinearMap.id := rfl

omit [NeZero (Module.finrank ℝ E)] [TopologicalSpace M] in
lemma secondOrderSymbol_apply_apply (F : M → Type*)
    [∀ x, AddCommGroup (F x)] [∀ x, Module ℝ (F x)]
    (a : M → Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ)
    (x : M) (ξ : E) (v : F x) :
    secondOrderSymbol (E := E) F a x ξ v =
      (-∑ i : Fin (Module.finrank ℝ E),
          ∑ j : Fin (Module.finrank ℝ E),
            a x i j * ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ i) *
              ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ j)) • v := by
  rw [secondOrderSymbol_apply]
  rfl

omit [NeZero (Module.finrank ℝ E)] in
theorem secondOrderSymbol_invGram_eq_isotropic (F : M → Type*)
    [∀ x, AddCommGroup (F x)] [∀ x, Module ℝ (F x)] (g : SmoothRiemannianMetric I M) :
    secondOrderSymbol (E := E) F (fun x => chartInvGramMatrix (I := I) g x x) =
      isotropicSymbol (E := E) F (deTurckSymbolCoeff (I := I) g) := by
  funext x ξ
  rw [secondOrderSymbol_apply, isotropicSymbol_apply, deTurckSymbolCoeff_apply,
    metricCovectorNormSq_def]

omit [NeZero (Module.finrank ℝ E)] in
theorem secondOrderSymbol_invGram_isStrictlyParabolic (F : M → Type*)
    [∀ x, AddCommGroup (F x)] [∀ x, Module ℝ (F x)] (g : SmoothRiemannianMetric I M) :
    IsStrictlyParabolic (E := E) F g
      (secondOrderSymbol (E := E) F (fun x => chartInvGramMatrix (I := I) g x x)) := by
  rw [secondOrderSymbol_invGram_eq_isotropic]
  exact isStrictlyParabolic_isotropic_deTurckSymbolCoeff (E := E) F g

def laplacianSymbol (g : SmoothRiemannianMetric I M) : ScalarSymbol (E := E) M :=
  secondOrderSymbol (E := E) (fun _ : M => ℝ)
    (fun x => chartInvGramMatrix (I := I) g x x)

omit [NeZero (Module.finrank ℝ E)] in
@[simp] lemma laplacianSymbol_apply (g : SmoothRiemannianMetric I M) (x : M) (ξ : E) :
    laplacianSymbol (I := I) g x ξ =
      (-∑ i : Fin (Module.finrank ℝ E),
          ∑ j : Fin (Module.finrank ℝ E),
            chartInvGramMatrix (I := I) g x x i j *
              ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ i) *
                ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ j)) • LinearMap.id := rfl

omit [NeZero (Module.finrank ℝ E)] in
theorem laplacianSymbol_eq_isotropic (g : SmoothRiemannianMetric I M) :
    laplacianSymbol (I := I) g =
      isotropicSymbol (E := E) (fun _ : M => ℝ) (deTurckSymbolCoeff (I := I) g) := by
  rw [laplacianSymbol, secondOrderSymbol_invGram_eq_isotropic]

omit [NeZero (Module.finrank ℝ E)] in
theorem laplacianSymbol_apply_eq (g : SmoothRiemannianMetric I M) (x : M) (ξ : E) :
    laplacianSymbol (I := I) g x ξ =
      (-metricCovectorNormSq (I := I) g x ξ) • LinearMap.id := by
  rw [laplacianSymbol_eq_isotropic, isotropicSymbol_apply, deTurckSymbolCoeff_apply]

omit [NeZero (Module.finrank ℝ E)] in
theorem laplacianSymbol_apply_apply (g : SmoothRiemannianMetric I M)
    (x : M) (ξ : E) (t : ℝ) :
    laplacianSymbol (I := I) g x ξ t =
      (-metricCovectorNormSq (I := I) g x ξ) • t := by
  rw [laplacianSymbol_apply_eq]
  rfl

omit [NeZero (Module.finrank ℝ E)] in
theorem laplacianSymbol_isStrictlyParabolic (g : SmoothRiemannianMetric I M) :
    IsStrictlyParabolic (E := E) (fun _ : M => ℝ) g (laplacianSymbol (I := I) g) := by
  rw [laplacianSymbol_eq_isotropic]
  exact isStrictlyParabolic_isotropic_deTurckSymbolCoeff (E := E) (fun _ : M => ℝ) g

omit [NeZero (Module.finrank ℝ E)] in
theorem laplacianSymbol_neg_of_ne_zero (g : SmoothRiemannianMetric I M) (x : M)
    {ξ : E} (hξ : ξ ≠ 0) :
    laplacianSymbol (I := I) g x ξ =
        (-metricCovectorNormSq (I := I) g x ξ) • LinearMap.id ∧
      metricCovectorNormSq (I := I) g x ξ > 0 :=
  ⟨laplacianSymbol_apply_eq (I := I) g x ξ,
    metricCovectorNormSq_pos (I := I) g x hξ⟩

end DeTurck
end PDE
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Analysis/Parabolic/PrincipalSymbol/Defs.lean ======

-- ====== begin DifferentialGeometry/Analysis/Parabolic/DeTurckLinearization/Operator.lean ======
section

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator

noncomputable section

open Bundle Manifold Set
open scoped Manifold Topology ContDiff Matrix

namespace DifferentialGeometry
namespace PDE
namespace DeTurck


open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M]

def deTurckOp (g g' : SmoothRiemannianMetric I M) :
    pointwiseBilin (M := M) I :=
  fun x => (-2 : ℝ) • ricciFun (I := I) g x +
    lieDerivMetric (I := I) g (deTurckVF (I := I) g g') x

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
lemma deTurckOp_def (g g' : SmoothRiemannianMetric I M) (x : M) :
    deTurckOp (I := I) g g' x =
      (-2 : ℝ) • ricciFun (I := I) g x +
        lieDerivMetric (I := I) g (deTurckVF (I := I) g g') x := rfl

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
@[simp] theorem deTurckOp_apply (g g' : SmoothRiemannianMetric I M) (x : M)
    (v w : TangentSpace I x) :
    deTurckOp (I := I) g g' x v w =
      -2 * ricciFun (I := I) g x v w +
        lieDerivMetric (I := I) g (deTurckVF (I := I) g g') x v w := by
  rw [deTurckOp_def, LinearMap.add_apply, LinearMap.add_apply,
    LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul]

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem deTurckOp_self [I.Boundaryless] (g : SmoothRiemannianMetric I M) :
    deTurckOp (I := I) g g = fun x => (-2 : ℝ) • ricciFun (I := I) g x := by
  funext x
  rw [deTurckOp_def, deTurckVF_self (I := I) g, lieDerivMetric_zero (I := I) g]
  rw [add_zero]

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem deTurckOp_self_apply [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) (x : M)
    (v w : TangentSpace I x) :
    deTurckOp (I := I) g g x v w = -2 * ricciFun (I := I) g x v w := by
  rw [deTurckOp_apply, deTurckVF_self (I := I) g, lieDerivMetric_zero (I := I) g]
  simp

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem deTurckOp_isPointwiseSymm [I.Boundaryless]
    (g g' : SmoothRiemannianMetric I M) :
    IsPointwiseSymm (deTurckOp (I := I) (M := M) g g') := by
  intro x v w
  rw [deTurckOp_apply, deTurckOp_apply]
  rw [ricciFun_isPointwiseSymm_of_boundaryless (I := I) g x v w,
    lieDerivMetric_isPointwiseSymm (I := I) g (deTurckVF (I := I) g g') x v w]

def chartDeTurckOpMatrix (g g' : SmoothRiemannianMetric I M)
    (i j : Fin (Module.finrank ℝ E)) (x : M) : ℝ :=
  -2 * chartRicciTensor (I := I) g x i j (extChartAt I x x) +
    lieDerivMetricMatrix (I := I) g (deTurckVF (I := I) g g') i j x

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
@[simp] lemma chartDeTurckOpMatrix_def (g g' : SmoothRiemannianMetric I M)
    (i j : Fin (Module.finrank ℝ E)) (x : M) :
    chartDeTurckOpMatrix (I := I) g g' i j x =
      -2 * chartRicciTensor (I := I) g x i j (extChartAt I x x) +
        lieDerivMetricMatrix (I := I) g (deTurckVF (I := I) g g') i j x := rfl

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem deTurckOp_basis_apply (g g' : SmoothRiemannianMetric I M)
    (i j : Fin (Module.finrank ℝ E)) (x : M) :
    deTurckOp (I := I) g g' x
        (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x i)
        (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x j) =
      chartDeTurckOpMatrix (I := I) g g' i j x := by
  rw [deTurckOp_apply, chartDeTurckOpMatrix_def,
    ricciFun_basis_apply (I := I) g x i j,
    lieDerivMetric_basis_apply (I := I) g (deTurckVF (I := I) g g') x i j]

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem chartDeTurckOpMatrix_eq (g g' : SmoothRiemannianMetric I M)
    (i j : Fin (Module.finrank ℝ E)) (x : M) :
    chartDeTurckOpMatrix (I := I) g g' i j x =
      -2 * chartRicciTensor (I := I) g x i j (extChartAt I x x)
      + ((∑ k : Fin (Module.finrank ℝ E),
            chartCoeff (I := I) x (deTurckVF (I := I) g g') k x *
              DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (chartGramOnE (I := I) g x i j)
                (extChartAt I x x))
          + (∑ k : Fin (Module.finrank ℝ E),
              DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g x x k j *
                DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i
                  (chartCoeffOnE (I := I) x (deTurckVF (I := I) g g') k)
                  (extChartAt I x x))
          + (∑ k : Fin (Module.finrank ℝ E),
              DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g x x i k *
                DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j
                  (chartCoeffOnE (I := I) x (deTurckVF (I := I) g g') k)
                  (extChartAt I x x))) := by
  rw [chartDeTurckOpMatrix_def, lieDerivMetricMatrix_def]

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem chartDeTurckOpMatrix_symm [I.Boundaryless]
    (g g' : SmoothRiemannianMetric I M)
    (i j : Fin (Module.finrank ℝ E)) (x : M) :
    chartDeTurckOpMatrix (I := I) g g' i j x =
      chartDeTurckOpMatrix (I := I) g g' j i x := by
  rw [chartDeTurckOpMatrix_def, chartDeTurckOpMatrix_def,
    lieDerivMetricMatrix_symm (I := I) g (deTurckVF (I := I) g g') i j,
    chartRicciTensor_symm_of_boundaryless (I := I) g x i j (mem_chart_source H x)]

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem chartDeTurckOpMatrix_contMDiffOn (g g' : SmoothRiemannianMetric I M)
    (i j : Fin (Module.finrank ℝ E)) (α : M)
    (hRic : ContMDiffOn I 𝓘(ℝ, ℝ) ∞
      (fun x : M => chartRicciTensor (I := I) g x i j (extChartAt I x x))
      (chartAt H α).source)
    (hLie : ContMDiffOn I 𝓘(ℝ, ℝ) ∞
      (lieDerivMetricMatrix (I := I) g (deTurckVF (I := I) g g') i j)
      (chartAt H α).source) :
    ContMDiffOn I 𝓘(ℝ, ℝ) ∞
      (chartDeTurckOpMatrix (I := I) g g' i j) (chartAt H α).source := by
  refine ContMDiffOn.congr ?_ (fun x _ => chartDeTurckOpMatrix_def
    (I := I) g g' i j x)
  exact ((contMDiffOn_const (c := (-2 : ℝ))).mul hRic).add hLie

end DeTurck
end PDE
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Analysis/Parabolic/DeTurckLinearization/Operator.lean ======

-- ====== begin DifferentialGeometry/Analysis/Parabolic/RicciLinearization/Variation/InverseGram.lean ======
section

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator


noncomputable section

open Set Function
open scoped Topology ContDiff Matrix Manifold

namespace DifferentialGeometry
namespace PDE
namespace DeTurck
namespace RicciLinearization

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M]

section PartialDerivAlgebra

variable {i : Fin (Module.finrank ℝ E)} {y : E}

omit [NeZero (Module.finrank ℝ E)] in
lemma partialDeriv_add (u v : E → ℝ)
    (hu : DifferentiableAt ℝ u y) (hv : DifferentiableAt ℝ v y) :
    DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (fun y => u y + v y) y =
      DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i u y + DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i v y := by
  unfold DifferentialGeometry.Tensor.Coordinates.partialDeriv
  rw [fderiv_fun_add hu hv]
  rfl

omit [NeZero (Module.finrank ℝ E)] in
lemma partialDeriv_sub (u v : E → ℝ)
    (hu : DifferentiableAt ℝ u y) (hv : DifferentiableAt ℝ v y) :
    DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (fun y => u y - v y) y =
      DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i u y - DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i v y := by
  unfold DifferentialGeometry.Tensor.Coordinates.partialDeriv
  rw [fderiv_fun_sub hu hv]
  rfl

omit [NeZero (Module.finrank ℝ E)] in
lemma partialDeriv_smul (c u : E → ℝ)
    (hc : DifferentiableAt ℝ c y) (hu : DifferentiableAt ℝ u y) :
    DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (fun y => c y • u y) y =
      c y • DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i u y + DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i c y • u y := by
  unfold DifferentialGeometry.Tensor.Coordinates.partialDeriv
  rw [fderiv_fun_smul hc hu]
  simp [ContinuousLinearMap.smulRight_apply, smul_eq_mul, mul_comm]

omit [NeZero (Module.finrank ℝ E)] in
lemma partialDeriv_const_smul (c : ℝ) (u : E → ℝ)
    (hu : DifferentiableAt ℝ u y) :
    DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (fun y => c • u y) y =
      c • DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i u y := by
  unfold DifferentialGeometry.Tensor.Coordinates.partialDeriv
  rw [fderiv_fun_const_smul hu c]
  rfl

omit [NeZero (Module.finrank ℝ E)] in
lemma partialDeriv_const_mul (c : ℝ) (u : E → ℝ)
    (hu : DifferentiableAt ℝ u y) :
    DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (fun y => c * u y) y =
      c * DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i u y := by
  unfold DifferentialGeometry.Tensor.Coordinates.partialDeriv
  rw [fderiv_const_mul hu c]
  simp [smul_apply, smul_eq_mul]

omit [NeZero (Module.finrank ℝ E)] in
lemma partialDeriv_mul (u v : E → ℝ)
    (hu : DifferentiableAt ℝ u y) (hv : DifferentiableAt ℝ v y) :
    DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (fun y => u y * v y) y =
      DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i u y * v y + u y * DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i v y := by
  unfold DifferentialGeometry.Tensor.Coordinates.partialDeriv
  rw [fderiv_fun_mul hu hv]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

omit [NeZero (Module.finrank ℝ E)] in
lemma partialDeriv_sum {ι : Type*} (s : Finset ι) (A : ι → E → ℝ)
    (hA : ∀ k ∈ s, DifferentiableAt ℝ (A k) y) :
    DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (fun y => ∑ k ∈ s, A k y) y =
      ∑ k ∈ s, DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (A k) y := by
  unfold DifferentialGeometry.Tensor.Coordinates.partialDeriv
  rw [fderiv_fun_sum hA]
  rw [sum_apply]

omit [NeZero (Module.finrank ℝ E)] in
@[simp] lemma partialDeriv_const (c : ℝ) :
    DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (fun _ : E => c) y = 0 := by
  unfold DifferentialGeometry.Tensor.Coordinates.partialDeriv
  rw [show (fun _ : E => c) = Function.const E c from rfl, fderiv_const]
  rfl

end PartialDerivAlgebra

structure ChartMetricPerturbation (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] where
  toFun : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → (E → ℝ)
  symmetric : ∀ i j y, toFun i j y = toFun j i y
  contDiff : ∀ i j, ContDiff ℝ ∞ (toFun i j)

namespace ChartMetricPerturbation

instance : CoeFun (ChartMetricPerturbation E)
    (fun _ => Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → (E → ℝ)) :=
  ⟨ChartMetricPerturbation.toFun⟩

omit [NeZero (Module.finrank ℝ E)] in
lemma symm (h : ChartMetricPerturbation E) (i j : Fin (Module.finrank ℝ E)) (y : E) :
    h i j y = h j i y := h.symmetric i j y

omit [NeZero (Module.finrank ℝ E)] in
lemma symm_fun (h : ChartMetricPerturbation E) (i j : Fin (Module.finrank ℝ E)) :
    h i j = h j i := funext (h.symm i j)

omit [NeZero (Module.finrank ℝ E)] in
lemma smooth (h : ChartMetricPerturbation E) (i j : Fin (Module.finrank ℝ E)) :
    ContDiff ℝ ∞ (h i j) := h.contDiff i j

omit [NeZero (Module.finrank ℝ E)] in
lemma differentiableAt (h : ChartMetricPerturbation E)
    (i j : Fin (Module.finrank ℝ E)) (y : E) :
    DifferentiableAt ℝ (h i j) y :=
  ((h.smooth i j).differentiable (by simp)).differentiableAt

instance : Zero (ChartMetricPerturbation E) :=
  ⟨{ toFun := fun _ _ _ => 0
     symmetric := fun _ _ _ => rfl
     contDiff := fun _ _ => contDiff_const }⟩

omit [NeZero (Module.finrank ℝ E)] in
@[simp] lemma zero_apply (i j : Fin (Module.finrank ℝ E)) (y : E) :
    (0 : ChartMetricPerturbation E) i j y = 0 := rfl

omit [NeZero (Module.finrank ℝ E)] in
@[ext] lemma ext {h h' : ChartMetricPerturbation E}
    (hyperbolic : ∀ i j, (h i j) = (h' i j)) : h = h' := by
  cases h; cases h'; congr 1; funext i j; exact hyperbolic i j

end ChartMetricPerturbation

section TraceAndRaising

def raisedCovectorComp (g : SmoothRiemannianMetric I M) (x : M) (ξ : E)
    (m : Fin (Module.finrank ℝ E)) : ℝ :=
  ∑ n : Fin (Module.finrank ℝ E),
    chartInvGramMatrix (I := I) g x x m n * (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ n

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
@[simp] lemma raisedCovectorComp_def (g : SmoothRiemannianMetric I M) (x : M) (ξ : E)
    (m : Fin (Module.finrank ℝ E)) :
    raisedCovectorComp (I := I) g x ξ m =
      ∑ n : Fin (Module.finrank ℝ E),
        chartInvGramMatrix (I := I) g x x m n * (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ n := rfl

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
lemma raisedCovectorComp_zero (g : SmoothRiemannianMetric I M) (x : M)
    (m : Fin (Module.finrank ℝ E)) :
    raisedCovectorComp (I := I) g x (0 : E) m = 0 := by
  simp [raisedCovectorComp]

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
lemma sum_raisedCovectorComp_mul_repr
    (g : SmoothRiemannianMetric I M) (x : M) (ξ : E) :
    ∑ m : Fin (Module.finrank ℝ E),
        raisedCovectorComp (I := I) g x ξ m * (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ m =
      metricCovectorNormSq (I := I) g x ξ := by
  rw [metricCovectorNormSq_def]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  rw [raisedCovectorComp_def, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun n _ => ?_)
  ring

def metricTrace (g : SmoothRiemannianMetric I M) (x : M)
    (h : ChartMetricPerturbation E) : ℝ :=
  ∑ m : Fin (Module.finrank ℝ E),
    ∑ n : Fin (Module.finrank ℝ E),
      chartInvGramMatrix (I := I) g x x m n * h m n (extChartAt I x x)

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
@[simp] lemma metricTrace_def (g : SmoothRiemannianMetric I M) (x : M)
    (h : ChartMetricPerturbation E) :
    metricTrace (I := I) g x h =
      ∑ m : Fin (Module.finrank ℝ E),
        ∑ n : Fin (Module.finrank ℝ E),
          chartInvGramMatrix (I := I) g x x m n * h m n (extChartAt I x x) := rfl

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
lemma metricTrace_zero (g : SmoothRiemannianMetric I M) (x : M) :
    metricTrace (I := I) g x (0 : ChartMetricPerturbation E) = 0 := by
  simp [metricTrace]

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
lemma metricTrace_congr (g : SmoothRiemannianMetric I M) (x : M)
    {h h' : ChartMetricPerturbation E}
    (hyperbolic : ∀ m n, h m n (extChartAt I x x) = h' m n (extChartAt I x x)) :
    metricTrace (I := I) g x h = metricTrace (I := I) g x h' := by
  rw [metricTrace_def, metricTrace_def]
  exact Finset.sum_congr rfl (fun m _ =>
    Finset.sum_congr rfl (fun n _ => by rw [hyperbolic m n]))

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
lemma metricTrace_eq_sum (g : SmoothRiemannianMetric I M) (x : M)
    (h : ChartMetricPerturbation E) :
    metricTrace (I := I) g x h =
      ∑ p : Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E),
        chartInvGramMatrix (I := I) g x x p.1 p.2 *
          h p.1 p.2 (extChartAt I x x) := by
  rw [metricTrace_def, ← Finset.sum_product', Finset.univ_product_univ]

end TraceAndRaising

section InvGramPerturbation

def invGramPerturbation (g : SmoothRiemannianMetric I M) (α : M)
    (h : ChartMetricPerturbation E) (l m : Fin (Module.finrank ℝ E)) (y : E) : ℝ :=
  -∑ a : Fin (Module.finrank ℝ E),
    ∑ b : Fin (Module.finrank ℝ E),
      chartInvGramOnE (I := I) g α l a y *
        chartInvGramOnE (I := I) g α b m y * h a b y

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
@[simp] lemma invGramPerturbation_def (g : SmoothRiemannianMetric I M) (α : M)
    (h : ChartMetricPerturbation E) (l m : Fin (Module.finrank ℝ E)) (y : E) :
    invGramPerturbation (I := I) g α h l m y =
      -∑ a : Fin (Module.finrank ℝ E),
        ∑ b : Fin (Module.finrank ℝ E),
          chartInvGramOnE (I := I) g α l a y *
            chartInvGramOnE (I := I) g α b m y * h a b y := rfl

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
lemma invGramPerturbation_zero (g : SmoothRiemannianMetric I M) (α : M)
    (l m : Fin (Module.finrank ℝ E)) (y : E) :
    invGramPerturbation (I := I) g α (0 : ChartMetricPerturbation E) l m y = 0 := by
  simp [invGramPerturbation]

omit [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
lemma invGramPerturbation_symm (g : SmoothRiemannianMetric I M) (α : M)
    (h : ChartMetricPerturbation E) (l m : Fin (Module.finrank ℝ E)) (y : E) :
    invGramPerturbation (I := I) g α h l m y =
      invGramPerturbation (I := I) g α h m l y := by
  rw [invGramPerturbation_def, invGramPerturbation_def]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  refine Finset.sum_congr rfl (fun b _ => ?_)
  rw [chartInvGramOnE_symm (I := I) g α l b y,
    chartInvGramOnE_symm (I := I) g α a m y, h.symm b a y]
  ring

end InvGramPerturbation

end RicciLinearization
end DeTurck
end PDE
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Analysis/Parabolic/RicciLinearization/Variation/InverseGram.lean ======
