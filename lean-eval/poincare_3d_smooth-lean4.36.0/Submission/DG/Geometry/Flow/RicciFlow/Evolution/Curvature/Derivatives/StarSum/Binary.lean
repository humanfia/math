-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Flow/RicciFlow/Evolution/Curvature/Derivatives/StarSum/RoughLaplacian.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Evolution/Curvature/Derivatives/StarSum/Reaction.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Evolution/Curvature/Derivatives/StarSum/Binary.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Flow.RicciFlow.Evolution.Curvature.IteratedCovariantDerivativeFields
import Submission.DG.Geometry.Connection.MetricTrace.CovariantDerivative
import Submission.DG.Geometry.Flow.RicciFlow.Evolution.Curvature.Derivatives.Frame.Invariant
import Submission.DG.Geometry.Metric.TensorInner.Tensor0S.Calculus.FrozenSlot
import Submission.DG.Geometry.Connection.TensorNabla.Tensor0S.Algebra.ProductLeibniz
import Submission.DG.Geometry.Flow.RicciFlow.Estimates.Uhlenbeck.CurvatureEvolution

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Evolution/Curvature/Derivatives/StarSum/RoughLaplacian.lean ======
section

open DifferentialGeometry.Tensor.RSTensor
open DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow

open Bundle DifferentialGeometry.Tensor0SBundle

open scoped Manifold ContDiff BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [IsManifold I 1 M] [IsManifold I 2 M]
variable [CompleteSpace E] [SigmaCompactSpace M] [T2Space M]

omit [I.Boundaryless] in
omit [Module.Finite ℝ E] in
omit [SigmaCompactSpace M] in
theorem nabla_roughLap0S_nablaKRm
    [FiniteDimensional Real E]
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (t : Real) (k : ℕ)
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    {x : M} (basis : Module.Basis Idx Real (TangentSpace I x))
    (gInv : Idx -> Idx -> Real)
    (hinv : MetricInverseInBasis (I := I) (M := M) (S.base.metric t) x basis gInv)
    (X : TangentSpace I x) (tail : Fin (4 + k) -> TangentSpace I x) :
    totalNabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        (4 + k) (S.family.connection t)
        (metricTraceFirstTwoField (I := I) (M := M) (S.base.metric t)
          (nablaKRm04Field (I := I) S t (k + 2))) x (Fin.cons X tail) =
      ∑ i : Idx, ∑ j : Idx,
        gInv i j *
          nablaKRm04Field (I := I) S t (k + 3) x
            (Fin.cons X (metricTraceInput (I := I) (basis i) (basis j) tail)) := by
  have hmc : DifferentialGeometry.Geometry.Connection.IsMetricCompatible (I := I)
      (S.family.connection t) (S.base.metric t) := by
    simpa [SolutionFamily.connection, metricCov] using
      leviCivitaConnectionOfMetric_isMetricCompatible (I := I) (S.base.metric t)
  refine (nabla_metricTraceFirstTwo0S (I := I) (M := M) (S.family.connection t)
    (S.base.metric t) hmc (nablaKRm04Field (I := I) S t (k + 2)) basis gInv hinv X
    tail).trans ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1

omit [I.Boundaryless] in
omit [Module.Finite ℝ E] in
omit [SigmaCompactSpace M] in
theorem spatialComm_nablaKRm_traceDiff
    [FiniteDimensional Real E]
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (t : Real) (k : ℕ)
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    {x : M} (basis : Module.Basis Idx Real (TangentSpace I x))
    (gInv : Idx -> Idx -> Real)
    (hinv : MetricInverseInBasis (I := I) (M := M) (S.base.metric t) x basis gInv)
    (X : TangentSpace I x) (tail : Fin (4 + k) -> TangentSpace I x) :
    metricTraceFirstTwo0STensor (I := I) (S.base.metric t)
        (nablaKRm04Field (I := I) S t (k + 3) x)
        (Fin.cons X tail) -
      totalNabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        (4 + k) (S.family.connection t)
        (metricTraceFirstTwoField (I := I) (M := M) (S.base.metric t)
          (nablaKRm04Field (I := I) S t (k + 2))) x (Fin.cons X tail) =
      ∑ i : Idx, ∑ j : Idx,
        gInv i j *
          (nablaKRm04Field (I := I) S t (k + 3) x
              (metricTraceInput (I := I) (basis i) (basis j) (Fin.cons X tail)) -
            nablaKRm04Field (I := I) S t (k + 3) x
              (Fin.cons X (metricTraceInput (I := I) (basis i) (basis j) tail))) := by
  rw [metricTraceFirstTwo0STensor_apply (I := I) (S.base.metric t)
    (nablaKRm04Field (I := I) S t (k + 3) x) (Fin.cons X tail)]
  rw [metricTraceFirstTwo0SAt_eq_sum_basis (I := I) (S.base.metric t) basis gInv hinv
    (nablaKRm04Field (I := I) S t (k + 3) x) (Fin.cons X tail)]
  rw [metricTrace0S2InBasis]
  rw [nabla_roughLap0S_nablaKRm (I := I) (M := M) S t k basis gInv hinv X tail]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_sub]

omit [I.Boundaryless] in
omit [Module.Finite ℝ E] in
omit [SigmaCompactSpace M] in
theorem spatialComm_nablaKRm_split
    [FiniteDimensional Real E]
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D)
    (k : ℕ)
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    {x : M} (basis : Module.Basis Idx Real (TangentSpace I x))
    (gInv : Idx -> Idx -> Real)
    (hinv : MetricInverseInBasis (I := I) (M := M) (S.base.metric (t : Real)) x basis gInv)
    (X : TangentSpace I x) (tail : Fin (4 + k) -> TangentSpace I x) :
    metricTraceFirstTwo0STensor (I := I) (S.base.metric (t : Real))
        (nablaKRm04Field (I := I) S (t : Real) (k + 3) x)
        (Fin.cons X tail) -
      totalNabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        (4 + k) (S.family.connection (t : Real))
        (metricTraceFirstTwoField (I := I) (M := M) (S.base.metric (t : Real))
          (nablaKRm04Field (I := I) S (t : Real) (k + 2))) x (Fin.cons X tail) =
      ∑ i : Idx, ∑ j : Idx,
        gInv i j *
          ((nablaKRm04Field (I := I) S (t : Real) (k + 3) x
                (metricTraceInput (I := I) (basis i) (basis j) (Fin.cons X tail)) -
              nablaKRm04Field (I := I) S (t : Real) (k + 3) x
                (metricTraceInput (I := I) (basis i) X (Fin.cons (basis j) tail))) +
            curvatureAction0SAt (I := I) (S.base.rm13 (t : Real))
              (nablaKRm04Field (I := I) S (t : Real) (k + 1) x)
              (basis i) X (Fin.cons (basis j) tail)) := by
  rw [spatialComm_nablaKRm_traceDiff (I := I) S (t : Real) k basis gInv hinv X tail]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  have h := (nablaKRm04_ricciIdentityAt (I := I) S t (k + 1) x)
    (basis i) X (Fin.cons (basis j) tail)
  have hCC :
      (nablaKRm04Field (I := I) S (t : Real) (k + 3) x)
          (Fin.cons X (metricTraceInput (I := I) (basis i) (basis j) tail)) =
        (nablaKRm04Field (I := I) S (t : Real) (k + 3) x)
          (metricTraceInput (I := I) X (basis i) (Fin.cons (basis j) tail)) := rfl
  rw [hCC]
  linarith [h]

end DifferentialGeometry.PDE.RicciFlow
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Evolution/Curvature/Derivatives/StarSum/RoughLaplacian.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Evolution/Curvature/Derivatives/StarSum/Reaction.lean ======
section

open DifferentialGeometry.Tensor.RSTensor
open DifferentialGeometry.Tensor.RicciIdentity
open DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow

open Bundle DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Tensor.Coordinates DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [IsManifold I 1 M] [IsManifold I 2 M]
variable [CompleteSpace E] [SigmaCompactSpace M] [T2Space M]

def nablaKRmFrozenSlotField
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (t : Real) (k : ℕ) (q : Fin (4 + k))
    (Y : Fin (4 + k) → ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M → Type _)) :
    Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 1 :=
  freezeAllBut0SField (I := I) (M := M) (nablaKRm04Field (I := I) S t k) q Y

omit [I.Boundaryless] in
omit [SigmaCompactSpace M] in
theorem nablaKRmFrozenSlotField_apply_vec
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (t : Real) (k : ℕ) (q : Fin (4 + k))
    (Y : Fin (4 + k) → ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M → Type _))
    (x : M) (W : TangentSpace I x) :
    nablaKRmFrozenSlotField (I := I) S t k q Y x (fun _ : Fin 1 => W) =
      nablaKRm04Field (I := I) S t k x (Function.update (fun i : Fin (4 + k) => Y i x) q W) :=
  freezeAllBut0SField_apply_vec (I := I) (M := M) (nablaKRm04Field (I := I) S t k) q Y x W

def nablaKRmNablaFrozenSlotField
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (t : Real) (k : ℕ) (q : Fin (4 + k))
    (Y : Fin (4 + k) → ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M → Type _)) :
    Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 2 :=
  totalNabla0S (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
    1 (S.family.connection t) (nablaKRmFrozenSlotField (I := I) S t k q Y)
    (totalNabla0S_regularity (E := E) (H := H) (I := I) (M := M)
      1 (S.family.connection t) (connSmoothInf (I := I) S t)
      (nablaKRmFrozenSlotField (I := I) S t k q Y))

omit [I.Boundaryless] in
omit [SigmaCompactSpace M] in
theorem nablaKRmNablaFrozenSlotField_realizes
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (t : Real) (k : ℕ) (q : Fin (4 + k))
    (Y : Fin (4 + k) → ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M → Type _)) :
    TotalNabla0SRealizes (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      1 (S.family.connection t) (nablaKRmFrozenSlotField (I := I) S t k q Y)
      (nablaKRmNablaFrozenSlotField (I := I) S t k q Y) :=
  totalNabla0S_realizes (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
    1 (S.family.connection t) (nablaKRmFrozenSlotField (I := I) S t k q Y)
    (totalNabla0S_regularity (E := E) (H := H) (I := I) (M := M)
      1 (S.family.connection t) (connSmoothInf (I := I) S t)
      (nablaKRmFrozenSlotField (I := I) S t k q Y))


omit [I.Boundaryless] in
omit [SigmaCompactSpace M] in
theorem nablaKRmFrozenSlot_chartBasis_contMDiffOn
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (t : Real) (k : ℕ) (q : Fin (4 + k))
    (Y : Fin (4 + k) → ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M → Type _))
    (α : M) (j : Fin (Module.finrank Real E)) :
    ContMDiffOn I 𝓘(Real) ∞
      (fun b : M =>
        nablaKRmFrozenSlotField (I := I) S t k q Y b
          (fun _ : Fin 1 => DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α j b))
      (chartAt H α).source := by
  intro x₀ hx₀
  refine ContMDiffAt.contMDiffWithinAt ?_
  have hv_at :
      ContMDiffAt I (I.prod 𝓘(Real, E)) ∞
        (fun b : M =>
          TotalSpace.mk' E (E := fun y : M => TangentSpace I y) b
            (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α j b)) x₀ :=
    (DifferentialGeometry.Tensor.Coordinates.chartBasisVec_contMDiffOn (I := I) α j).contMDiffAt
      ((trivializationAt E (TangentSpace I) α).open_baseSet.mem_nhds
        (by
          rw [trivializationAt_baseSet_eq_chartAt_source (I := I) (M := M)]
          exact hx₀))
  have h_eval := TensorMultilinear.contMDiffAt_section_apply
    (𝕜 := Real) (I := I) (M := M) (n := 1) (x₀ := x₀)
    (T := fun b : M => (freezeAllBut0SField (I := I) (M := M) (nablaKRm04Field (I := I) S t k) q Y)
      b)
    ((freezeAllBut0SField (I := I) (M := M) (nablaKRm04Field (I := I) S t k) q Y).contMDiff x₀)
    (v := fun _ : Fin 1 => fun b : M => DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α j b)
    (fun _ => hv_at)
  with_unfolding_all exact h_eval

open DifferentialGeometry.Integral.DivergenceTheorem in
def nablaKRmFrozenSlotSharpSection
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (t : Real) (k : ℕ) (q : Fin (4 + k))
    (Y : Fin (4 + k) → ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M → Type _)) :
    ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M → Type _) :=
  ContMDiffSection.mk
    (fun y : M =>
      cotangentSharp (I := I) (S.base.metric t) y
        (nablaKRmFrozenSlotField (I := I) S t k q Y y))
    (cotangentSharp_gen_contMDiff_total (I := I) (S.base.metric t)
      (β := fun y : M => nablaKRmFrozenSlotField (I := I) S t k q Y y)
      (fun α j => nablaKRmFrozenSlot_chartBasis_contMDiffOn (I := I) S t k q Y α j))

omit [Module.Finite ℝ E] in
omit [SigmaCompactSpace M] in
omit [I.Boundaryless] in
@[simp] theorem nablaKRmFrozenSlotSharpSection_apply
    [FiniteDimensional Real E]
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (t : Real) (k : ℕ) (q : Fin (4 + k))
    (Y : Fin (4 + k) → ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M → Type _))
    (y : M) :
    nablaKRmFrozenSlotSharpSection (I := I) S t k q Y y =
      cotangentSharp (I := I) (S.base.metric t) y
        (nablaKRmFrozenSlotField (I := I) S t k q Y y) :=
  rfl

open DifferentialGeometry.Integral.DivergenceTheorem in
omit [Module.Finite ℝ E] in
omit [SigmaCompactSpace M] in
omit [I.Boundaryless] in
theorem nablaKRmFrozenSlotSharp_mdiffAt
    [FiniteDimensional Real E]
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (t : Real) (k : ℕ) (q : Fin (4 + k))
    (Y : Fin (4 + k) → ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M → Type _))
    (x : M) :
    MDiffAt
      (T% (fun y : M =>
        cotangentSharp (I := I) (S.base.metric t) y
          (nablaKRmFrozenSlotField (I := I) S t k q Y y))) x :=
  cotangentSharp_gen_mdiffAt (I := I) (S.base.metric t)
    (β := fun y : M => nablaKRmFrozenSlotField (I := I) S t k q Y y)
    (fun α j => nablaKRmFrozenSlot_chartBasis_contMDiffOn (I := I) S t k q Y α j) x

omit [SigmaCompactSpace M] in
omit [I.Boundaryless] in
theorem nablaKRmFrozenSlot_eval
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D)
    (k : ℕ) (q : Fin (4 + k))
    (X : ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M → Type _))
    (Y : Fin (4 + k) → ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M → Type _))
    (x₀ : M)
    (hYzero : ∀ i : Fin (4 + k), i ≠ q →
      ((S.family.connection (t : Real) (fun p : M => Y i p) x₀) (X x₀)) = 0)
    (U : TangentSpace I x₀) :
    nablaKRmNablaFrozenSlotField (I := I) S (t : Real) k q Y x₀
        (vec2 (I := I) (X x₀) U) =
      nablaKRm04Field (I := I) S (t : Real) (k + 1) x₀
        (Fin.cons (X x₀)
          (Function.update (fun i : Fin (4 + k) => Y i x₀) q U)) := by
  have hBval :
      nablaKRmNablaFrozenSlotField (I := I) S (t : Real) k q Y x₀
          (vec2 (I := I) (X x₀) U) =
        totalNabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
          1 (S.family.connection (t : Real))
          (nablaKRmFrozenSlotField (I := I) S (t : Real) k q Y) x₀
          (vec2 (I := I) (X x₀) U) := rfl
  have hAval :
      nablaKRm04Field (I := I) S (t : Real) (k + 1) x₀
          (Fin.cons (X x₀)
            (Function.update (fun i : Fin (4 + k) => Y i x₀) q U)) =
        totalNabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
          (4 + k) (S.family.connection (t : Real)) (nablaKRm04Field (I := I) S (t : Real) k) x₀
          (Fin.cons (X x₀)
            (Function.update (fun i : Fin (4 + k) => Y i x₀) q U)) := rfl
  rw [hBval, hAval]
  exact allBut0SFreezeNabla (I := I) (S.family.connection (t : Real))
    (nablaKRm04Field (I := I) S (t : Real) k) q X Y hYzero U

def nablaKRmRaiseSlotSections
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (t : Real) (k : ℕ) (q : Fin (4 + k))
    (Vb Vc : ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M → Type _))
    (Vm : Fin (4 + k) → ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M → Type _)) :
    Fin 4 → ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M → Type _) :=
  ![Vb, Vc, Vm q, nablaKRmFrozenSlotSharpSection (I := I) S t k q Vm]

open DifferentialGeometry.Integral.DivergenceTheorem in
omit [Module.Finite ℝ E] in
omit [SigmaCompactSpace M] in
omit [I.Boundaryless] in
theorem nablaKRmRaise_summand_covDeriv
    [FiniteDimensional Real E]
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D)
    (x₀ : M) (k : ℕ) (q : Fin (4 + k))
    (X : ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M → Type _))
    (Vb Vc : ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M → Type _))
    (Vm : Fin (4 + k) → ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M → Type _))
    (hVb : ((S.family.connection (t : Real) (fun p : M => Vb p) x₀) (X x₀)) = 0)
    (hVc : ((S.family.connection (t : Real) (fun p : M => Vc p) x₀) (X x₀)) = 0)
    (hVm : ∀ i : Fin (4 + k),
      ((S.family.connection (t : Real) (fun p : M => Vm i p) x₀) (X x₀)) = 0) :
    mvfderiv (I := I)
        (fun y : M =>
          S.base.rm04 (t : Real) y
            (vec4 (I := I) (Vb y) (Vc y) (Vm q y)
              (cotangentSharp (I := I) (S.base.metric (t : Real)) y
                (nablaKRmFrozenSlotField (I := I) S (t : Real) k q Vm y))))
        x₀ (X x₀) =
      nablaRm04Field (I := I) S (t : Real) x₀
          (vec5 (I := I) (X x₀) (Vb x₀) (Vc x₀) (Vm q x₀)
            (cotangentSharp (I := I) (S.base.metric (t : Real)) x₀
              (nablaKRmFrozenSlotField (I := I) S (t : Real) k q Vm x₀))) +
        S.base.rm04 (t : Real) x₀
          (vec4 (I := I) (Vb x₀) (Vc x₀) (Vm q x₀)
            (cotangentSharp (I := I) (S.base.metric (t : Real)) x₀
              (tensor0SCurry (I := I) (𝕜 := Real) (M := M) 1 x₀
                (nablaKRmNablaFrozenSlotField (I := I) S (t : Real) k q Vm x₀) (X x₀)))) := by
  classical
  set cov := S.family.connection (t : Real) with hcov_def
  set W : Fin 4 → ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M → Type _) :=
    nablaKRmRaiseSlotSections (I := I) S (t : Real) k q Vb Vc Vm with hW_def
  have hW0 : W 0 = Vb := rfl
  have hW1 : W 1 = Vc := rfl
  have hW2 : W 2 = Vm q := rfl
  have hW3 : W 3 = nablaKRmFrozenSlotSharpSection (I := I) S (t : Real) k q Vm := rfl
  have heval :=
    (nablaRm04Field_realizes (I := I) S (t : Real)).eval_smooth_slots X W x₀
  have hscalar :
      (fun y : M => S.base.rm04 (t : Real) y (fun a : Fin 4 => W a y)) =
        fun y : M =>
          S.base.rm04 (t : Real) y
            (vec4 (I := I) (Vb y) (Vc y) (Vm q y)
              (cotangentSharp (I := I) (S.base.metric (t : Real)) y
                (nablaKRmFrozenSlotField (I := I) S (t : Real) k q Vm y))) := by
    funext y
    congr 1
    funext a
    fin_cases a <;>
      simp [hW_def, nablaKRmRaiseSlotSections, vec4, nablaKRmFrozenSlotSharpSection_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one]
  have hcons :
      (Fin.cons (X x₀) (fun a : Fin 4 => W a x₀) : Fin 5 → TangentSpace I x₀) =
        vec5 (I := I) (X x₀) (Vb x₀) (Vc x₀) (Vm q x₀)
          (cotangentSharp (I := I) (S.base.metric (t : Real)) x₀
            (nablaKRmFrozenSlotField (I := I) S (t : Real) k q Vm x₀)) := by
    funext a
    refine Fin.cases ?_ (fun j => ?_) a
    · rfl
    · rw [Fin.cons_succ]
      fin_cases j <;>
        simp [hW_def, nablaKRmRaiseSlotSections, vec5, nablaKRmFrozenSlotSharpSection_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one]
  have hcorr :
      (∑ a : Fin 4,
          S.base.rm04 (t : Real) x₀
            (Function.update (fun b : Fin 4 => W b x₀) a
              ((cov (fun p : M => W a p) x₀) (X x₀)))) =
        S.base.rm04 (t : Real) x₀
          (vec4 (I := I) (Vb x₀) (Vc x₀) (Vm q x₀)
            (cotangentSharp (I := I) (S.base.metric (t : Real)) x₀
              (tensor0SCurry (I := I) (𝕜 := Real) (M := M) 1 x₀
                (nablaKRmNablaFrozenSlotField (I := I) S (t : Real) k q Vm x₀) (X x₀)))) := by
    rw [Fin.sum_univ_four]
    have hc0 : (cov (fun p : M => W 0 p) x₀) (X x₀) = 0 := by rw [hW0]; exact hVb
    have hc1 : (cov (fun p : M => W 1 p) x₀) (X x₀) = 0 := by rw [hW1]; exact hVc
    have hc2 : (cov (fun p : M => W 2 p) x₀) (X x₀) = 0 := by rw [hW2]; exact hVm q
    have hc3 :
        (cov (fun p : M => W 3 p) x₀) (X x₀) =
          cotangentSharp (I := I) (S.base.metric (t : Real)) x₀
            (tensor0SCurry (I := I) (𝕜 := Real) (M := M) 1 x₀
              (nablaKRmNablaFrozenSlotField (I := I) S (t : Real) k q Vm x₀) (X x₀)) := by
      have hsharp :=
        cotangentSharp_cov_eq_sharp_curry_of_mdiffAt (I := I)
          cov (S.base.metric (t : Real))
          (solution_isMetricCompatible (I := I) S (t : Real))
          (nablaKRmFrozenSlotField (I := I) S (t : Real) k q Vm)
          (nablaKRmNablaFrozenSlotField (I := I) S (t : Real) k q Vm)
          (nablaKRmNablaFrozenSlotField_realizes (I := I) S (t : Real) k q Vm)
          X x₀
          (nablaKRmFrozenSlotSharp_mdiffAt (I := I) S (t : Real) k q Vm x₀)
      rw [hW3]
      simpa [nablaKRmFrozenSlotSharpSection_apply] using hsharp
    rw [hc0, hc1, hc2, hc3]
    rw [show
        S.base.rm04 (t : Real) x₀
            (Function.update (fun b : Fin 4 => W b x₀) 0 (0 : TangentSpace I x₀)) = 0 from
      (S.base.rm04 (t : Real) x₀).map_update_zero _ 0]
    rw [show
        S.base.rm04 (t : Real) x₀
            (Function.update (fun b : Fin 4 => W b x₀) 1 (0 : TangentSpace I x₀)) = 0 from
      (S.base.rm04 (t : Real) x₀).map_update_zero _ 1]
    rw [show
        S.base.rm04 (t : Real) x₀
            (Function.update (fun b : Fin 4 => W b x₀) 2 (0 : TangentSpace I x₀)) = 0 from
      (S.base.rm04 (t : Real) x₀).map_update_zero _ 2]
    simp only [zero_add, add_zero]
    congr 1
    funext b
    fin_cases b <;>
      simp [hW_def, nablaKRmRaiseSlotSections, vec4, Function.update]
  rw [← hscalar]
  rw [hcons] at heval
  rw [hcorr] at heval
  linarith [heval]

def nablaKSlotSections {k : ℕ}
    (Vb Vc : ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M → Type _))
    (Vm : Fin (4 + k) → ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M → Type _)) :
    Fin (4 + (k + 2)) → ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M → Type _) :=
  Fin.cons Vb (Fin.cons Vc Vm)

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M]
    [IsManifold I 2 M] [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
theorem nablaKSlotSections_apply {k : ℕ}
    (Vb Vc : ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M → Type _))
    (Vm : Fin (4 + k) → ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M → Type _)) (y : M) :
    (fun a : Fin (4 + (k + 2)) => nablaKSlotSections (I := I) Vb Vc Vm a y) =
      metricTraceInput (I := I) (Vb y) (Vc y) (fun i : Fin (4 + k) => Vm i y) := by
  funext a
  refine Fin.cases ?_ (fun j => ?_) a
  · rfl
  · refine Fin.cases ?_ (fun l => ?_) j
    · rfl
    · rfl

omit [Module.Finite ℝ E] in
omit [I.Boundaryless] in
omit [SigmaCompactSpace M] in
theorem nablaK_antisym_eq_covDeriv_curvatureAction
    [FiniteDimensional Real E]
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D)
    (k : ℕ) (x₀ : M)
    (X : ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M → Type _))
    (Vb Vc : ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M → Type _))
    (Vm : Fin (4 + k) → ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M → Type _))
    (hVb : ((S.family.connection (t : Real) (fun p : M => Vb p) x₀) (X x₀)) = 0)
    (hVc : ((S.family.connection (t : Real) (fun p : M => Vc p) x₀) (X x₀)) = 0)
    (hVm : ∀ i : Fin (4 + k),
      ((S.family.connection (t : Real) (fun p : M => Vm i p) x₀) (X x₀)) = 0) :
    nablaKRm04Field (I := I) S (t : Real) (k + 3) x₀
        (Fin.cons (X x₀)
          (metricTraceInput (I := I) (Vb x₀) (Vc x₀) (fun i : Fin (4 + k) => Vm i x₀))) -
      nablaKRm04Field (I := I) S (t : Real) (k + 3) x₀
        (Fin.cons (X x₀)
          (metricTraceInput (I := I) (Vc x₀) (Vb x₀) (fun i : Fin (4 + k) => Vm i x₀))) =
      mvfderiv (I := I)
        (fun y : M =>
          curvatureAction0SAt (I := I) (S.base.rm13 (t : Real))
            (nablaKRm04Field (I := I) S (t : Real) k y)
            (Vb y) (Vc y) (fun i : Fin (4 + k) => Vm i y))
        x₀ (X x₀) := by
  classical
  set cov := S.family.connection (t : Real) with hcov_def
  set Wbc := nablaKSlotSections (I := I) (k := k) Vb Vc Vm with hWbc_def
  set Wcb := nablaKSlotSections (I := I) (k := k) Vc Vb Vm with hWcb_def
  have hWbc_cov : ∀ a : Fin (4 + (k + 2)), (cov (fun p : M => Wbc a p) x₀) (X x₀) = 0 := by
    intro a
    refine Fin.cases ?_ (fun j => ?_) a
    · simpa [hWbc_def, nablaKSlotSections] using hVb
    · refine Fin.cases ?_ (fun l => ?_) j
      · simpa [hWbc_def, nablaKSlotSections] using hVc
      · simpa [hWbc_def, nablaKSlotSections] using hVm l
  have hWcb_cov : ∀ a : Fin (4 + (k + 2)), (cov (fun p : M => Wcb a p) x₀) (X x₀) = 0 := by
    intro a
    refine Fin.cases ?_ (fun j => ?_) a
    · simpa [hWcb_def, nablaKSlotSections] using hVc
    · refine Fin.cases ?_ (fun l => ?_) j
      · simpa [hWcb_def, nablaKSlotSections] using hVb
      · simpa [hWcb_def, nablaKSlotSections] using hVm l
  have hbc :=
    (nablaKRm04Field_realizes (I := I) S (t : Real) (k + 2)).eval_smooth_slots X Wbc x₀
  have hcb :=
    (nablaKRm04Field_realizes (I := I) S (t : Real) (k + 2)).eval_smooth_slots X Wcb x₀
  rw [← hcov_def] at hbc hcb
  have hbc_correction :
      (∑ a : Fin (4 + (k + 2)),
          nablaKRm04Field (I := I) S (t : Real) (k + 2) x₀
            (Function.update (fun b : Fin (4 + (k + 2)) => Wbc b x₀) a
              ((cov (fun p : M => Wbc a p) x₀) (X x₀)))) = 0 := by
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [hWbc_cov a]
    exact (nablaKRm04Field (I := I) S (t : Real) (k + 2) x₀).map_update_zero _ a
  have hcb_correction :
      (∑ a : Fin (4 + (k + 2)),
          nablaKRm04Field (I := I) S (t : Real) (k + 2) x₀
            (Function.update (fun b : Fin (4 + (k + 2)) => Wcb b x₀) a
              ((cov (fun p : M => Wcb a p) x₀) (X x₀)))) = 0 := by
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [hWcb_cov a]
    exact (nablaKRm04Field (I := I) S (t : Real) (k + 2) x₀).map_update_zero _ a
  have hWbc_x : (fun a : Fin (4 + (k + 2)) => Wbc a x₀) =
      metricTraceInput (I := I) (Vb x₀) (Vc x₀) (fun i : Fin (4 + k) => Vm i x₀) :=
    nablaKSlotSections_apply (I := I) (k := k) Vb Vc Vm x₀
  have hWcb_x : (fun a : Fin (4 + (k + 2)) => Wcb a x₀) =
      metricTraceInput (I := I) (Vc x₀) (Vb x₀) (fun i : Fin (4 + k) => Vm i x₀) :=
    nablaKSlotSections_apply (I := I) (k := k) Vc Vb Vm x₀
  rw [hbc_correction, sub_zero] at hbc
  rw [hcb_correction, sub_zero] at hcb
  rw [hWbc_x] at hbc
  rw [hWcb_x] at hcb
  have ebc :
      nablaKRm04Field (I := I) S (t : Real) (k + 3) x₀
          (Fin.cons (X x₀)
            (metricTraceInput (I := I) (Vb x₀) (Vc x₀) (fun i : Fin (4 + k) => Vm i x₀))) =
        mvfderiv (I := I)
          (fun p : M =>
            nablaKRm04Field (I := I) S (t : Real) (k + 2) p (fun a : Fin (4 + (k + 2)) => Wbc a p))
          x₀ (X x₀) := hbc
  have ecb :
      nablaKRm04Field (I := I) S (t : Real) (k + 3) x₀
          (Fin.cons (X x₀)
            (metricTraceInput (I := I) (Vc x₀) (Vb x₀) (fun i : Fin (4 + k) => Vm i x₀))) =
        mvfderiv (I := I)
          (fun p : M =>
            nablaKRm04Field (I := I) S (t : Real) (k + 2) p (fun a : Fin (4 + (k + 2)) => Wcb a p))
          x₀ (X x₀) := hcb
  rw [ebc, ecb]
  have hmdiff_bc :
      MDifferentiableAt I 𝓘(Real, Real)
        (fun p : M =>
          nablaKRm04Field (I := I) S (t : Real) (k + 2) p (fun a : Fin (4 + (k + 2)) => Wbc a p))
            x₀ :=
    (tensor0SField_eval_smooth_slots_contMDiffAt
      (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (nablaKRm04Field (I := I) S (t : Real) (k + 2)) Wbc x₀).mdifferentiableAt (by simp)
  have hmdiff_cb :
      MDifferentiableAt I 𝓘(Real, Real)
        (fun p : M =>
          nablaKRm04Field (I := I) S (t : Real) (k + 2) p (fun a : Fin (4 + (k + 2)) => Wcb a p))
            x₀ :=
    (tensor0SField_eval_smooth_slots_contMDiffAt
      (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (nablaKRm04Field (I := I) S (t : Real) (k + 2)) Wcb x₀).mdifferentiableAt (by simp)
  rw [← mvfderiv_sub_at (I := I) (X x₀) hmdiff_bc hmdiff_cb]
  have hfield :
      (fun y : M =>
          nablaKRm04Field (I := I) S (t : Real) (k + 2) y (fun a : Fin (4 + (k + 2)) => Wbc a y) -
            nablaKRm04Field (I := I) S (t : Real) (k + 2) y (fun a : Fin (4 + (k + 2)) => Wcb a y))
              =
        fun y : M =>
          curvatureAction0SAt (I := I) (S.base.rm13 (t : Real))
            (nablaKRm04Field (I := I) S (t : Real) k y)
            (Vb y) (Vc y) (fun i : Fin (4 + k) => Vm i y) := by
    funext y
    rw [nablaKSlotSections_apply (I := I) (k := k) Vb Vc Vm y,
      nablaKSlotSections_apply (I := I) (k := k) Vc Vb Vm y]
    exact nablaKRm04_ricciIdentityAt (I := I) S t k y
      (Vb y) (Vc y) (fun i : Fin (4 + k) => Vm i y)
  rw [hfield]

omit [Module.Finite ℝ E] in
omit [SigmaCompactSpace M] in
omit [I.Boundaryless] in
theorem nablaK_antisym_eq_rm04_raise_leibniz
    [FiniteDimensional Real E]
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D)
    (k : ℕ) (x₀ : M)
    (X : ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M → Type _))
    (Vb Vc : ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M → Type _))
    (Vm : Fin (4 + k) → ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M → Type _))
    (hVb : ((S.family.connection (t : Real) (fun p : M => Vb p) x₀) (X x₀)) = 0)
    (hVc : ((S.family.connection (t : Real) (fun p : M => Vc p) x₀) (X x₀)) = 0)
    (hVm : ∀ i : Fin (4 + k),
      ((S.family.connection (t : Real) (fun p : M => Vm i p) x₀) (X x₀)) = 0) :
    nablaKRm04Field (I := I) S (t : Real) (k + 3) x₀
        (Fin.cons (X x₀)
          (metricTraceInput (I := I) (Vb x₀) (Vc x₀) (fun i : Fin (4 + k) => Vm i x₀))) -
      nablaKRm04Field (I := I) S (t : Real) (k + 3) x₀
        (Fin.cons (X x₀)
          (metricTraceInput (I := I) (Vc x₀) (Vb x₀) (fun i : Fin (4 + k) => Vm i x₀))) =
      -∑ q : Fin (4 + k),
        (nablaRm04Field (I := I) S (t : Real) x₀
            (vec5 (I := I) (X x₀) (Vb x₀) (Vc x₀) (Vm q x₀)
              (cotangentSharp (I := I) (S.base.metric (t : Real)) x₀
                (nablaKRmFrozenSlotField (I := I) S (t : Real) k q Vm x₀))) +
          S.base.rm04 (t : Real) x₀
            (vec4 (I := I) (Vb x₀) (Vc x₀) (Vm q x₀)
              (cotangentSharp (I := I) (S.base.metric (t : Real)) x₀
                (tensor0SCurry (I := I) (𝕜 := Real) (M := M) 1 x₀
                  (nablaKRmNablaFrozenSlotField (I := I) S (t : Real) k q Vm x₀) (X x₀))))) := by
  classical
  rw [nablaK_antisym_eq_covDeriv_curvatureAction (I := I) S t k x₀ X Vb Vc Vm hVb hVc hVm]
  have hKfield :
      (fun y : M =>
          curvatureAction0SAt (I := I) (S.base.rm13 (t : Real))
            (nablaKRm04Field (I := I) S (t : Real) k y) (Vb y) (Vc y)
            (fun i : Fin (4 + k) => Vm i y)) =
        fun y : M =>
          -∑ q : Fin (4 + k),
            S.base.rm04 (t : Real) y
              (vec4 (I := I) (Vb y) (Vc y) (Vm q y)
                (cotangentSharp (I := I) (S.base.metric (t : Real)) y
                  (nablaKRmFrozenSlotField (I := I) S (t : Real) k q Vm y))) := by
    funext y
    rw [curvatureAction0SAt_eq_rm04_raise (I := I) (S.base.metric (t : Real))
      (S.base.rm13 (t : Real)) (S.base.rm04 (t : Real) y)
      (solution_rm04LowersRm13At (I := I) S (t : Real) y)
      (nablaKRm04Field (I := I) S (t : Real) k y) (Vb y) (Vc y)
      (fun i : Fin (4 + k) => Vm i y)]
    rfl
  rw [hKfield]
  set g : Fin (4 + k) → M → Real := fun q y =>
    S.base.rm04 (t : Real) y
      (vec4 (I := I) (Vb y) (Vc y) (Vm q y)
        (cotangentSharp (I := I) (S.base.metric (t : Real)) y
          (nablaKRmFrozenSlotField (I := I) S (t : Real) k q Vm y))) with hg_def
  have hmdiff_q : ∀ q : Fin (4 + k),
      MDifferentiableAt I 𝓘(Real, Real) (g q) x₀ := by
    intro q
    have h := (tensor0SField_eval_smooth_slots_contMDiffAt
      (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (S.base.rm04 (t : Real))
      (nablaKRmRaiseSlotSections (I := I) S (t : Real) k q Vb Vc Vm) x₀).mdifferentiableAt (by simp)
    refine h.congr_of_eventuallyEq ?_
    filter_upwards with y
    rw [hg_def]
    dsimp only
    congr 1
    funext a
    fin_cases a <;>
      simp [nablaKRmRaiseSlotSections, vec4, nablaKRmFrozenSlotSharpSection_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one]
  have hstep3 :
      mvfderiv (I := I) (fun y : M => -∑ q : Fin (4 + k), g q y) x₀ (X x₀) =
        -∑ q : Fin (4 + k), mvfderiv (I := I) (g q) x₀ (X x₀) := by
    have hsumfun : (fun y : M => ∑ q : Fin (4 + k), g q y) =
        (Finset.univ : Finset (Fin (4 + k))).sum g := by
      funext y; simp [Finset.sum_apply]
    have hneg :
        mvfderiv (I := I) (fun y : M => -∑ q : Fin (4 + k), g q y) x₀ (X x₀) =
          -mvfderiv (I := I) (fun y : M => ∑ q : Fin (4 + k), g q y) x₀ (X x₀) :=
      mvfderiv_neg_at (I := I) (f := fun y : M => ∑ q : Fin (4 + k), g q y) (X x₀)
        (by
          rw [hsumfun]
          exact MDifferentiableAt.sum (𝕜 := Real) (I := I)
            (t := (Finset.univ : Finset (Fin (4 + k)))) (fun q _ => hmdiff_q q))
    rw [hneg, hsumfun]
    rw [DifferentialGeometry.Tensor.Coordinates.mvfderiv_finset_sum_real (I := I)
      (t := (Finset.univ : Finset (Fin (4 + k)))) g (X x₀) (fun q _ => hmdiff_q q)]
  rw [hstep3]
  congr 1
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [hg_def]
  exact nablaKRmRaise_summand_covDeriv (I := I) S t x₀ k q X Vb Vc Vm hVb hVc (fun i => hVm i)

section AllKBound

variable {n : ℕ}

omit [Module.Finite ℝ E] in
omit [SigmaCompactSpace M] in
omit [I.Boundaryless] in
theorem abs_nablaK_antisym_covConst_le
    [FiniteDimensional Real E]
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D)
    (k : ℕ) (x₀ : M)
    (basis : Module.Basis (Fin n) Real (TangentSpace I x₀))
    (horth : ∀ i j : Fin n,
      (S.base.metric (t : Real)).inner x₀ (basis i) (basis j) =
        if i = j then (1 : Real) else 0)
    (X : ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M → Type _))
    (Vb Vc : ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M → Type _))
    (Vm : Fin (4 + k) → ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M → Type _))
    (a b c : Fin n) (m : Fin (4 + k) → Fin n)
    (hXa : X x₀ = basis a) (hVb : Vb x₀ = basis b) (hVc : Vc x₀ = basis c)
    (hVm : ∀ i : Fin (4 + k), Vm i x₀ = basis (m i))
    (hVbcov : ((S.family.connection (t : Real) (fun p : M => Vb p) x₀) (X x₀)) = 0)
    (hVccov : ((S.family.connection (t : Real) (fun p : M => Vc p) x₀) (X x₀)) = 0)
    (hVmcov : ∀ i : Fin (4 + k),
      ((S.family.connection (t : Real) (fun p : M => Vm i p) x₀) (X x₀)) = 0) :
    |nablaKRm04Field (I := I) S (t : Real) (k + 3) x₀
          (Fin.cons (X x₀)
            (metricTraceInput (I := I) (Vb x₀) (Vc x₀) (fun i : Fin (4 + k) => Vm i x₀))) -
        nablaKRm04Field (I := I) S (t : Real) (k + 3) x₀
          (Fin.cons (X x₀)
            (metricTraceInput (I := I) (Vc x₀) (Vb x₀) (fun i : Fin (4 + k) => Vm i x₀)))| ≤
      ((4 + k : ℕ) : Real) * (Fintype.card (Fin n) : Real) *
        (Real.sqrt (compNormSqMulti (fun idx : Fin 5 → Fin n =>
              nablaRm04Field (I := I) S (t : Real) x₀ (fun p => basis (idx p)))) *
            Real.sqrt (compNormSqMulti (fun idx : Fin (4 + k) → Fin n =>
              nablaKRm04Field (I := I) S (t : Real) k x₀ (fun p => basis (idx p)))) +
          Real.sqrt (compNormSqMulti (fun idx : Fin 4 → Fin n =>
              S.base.rm04 (t : Real) x₀ (fun p => basis (idx p)))) *
            Real.sqrt (compNormSqMulti (fun idx : Fin (4 + (k + 1)) → Fin n =>
              nablaKRm04Field (I := I) S (t : Real) (k + 1) x₀ (fun p => basis (idx p))))) := by
  classical
  set g := S.base.metric (t : Real) with hg_def
  set Nnab : Real := Real.sqrt (compNormSqMulti (fun idx : Fin 5 → Fin n =>
      nablaRm04Field (I := I) S (t : Real) x₀ (fun p => basis (idx p)))) with hNnab
  set NRm : Real := Real.sqrt (compNormSqMulti (fun idx : Fin 4 → Fin n =>
      S.base.rm04 (t : Real) x₀ (fun p => basis (idx p)))) with hNRm
  set Nk : Real := Real.sqrt (compNormSqMulti (fun idx : Fin (4 + k) → Fin n =>
      nablaKRm04Field (I := I) S (t : Real) k x₀ (fun p => basis (idx p)))) with hNk
  set Nk1 : Real := Real.sqrt (compNormSqMulti (fun idx : Fin (4 + (k + 1)) → Fin n =>
      nablaKRm04Field (I := I) S (t : Real) (k + 1) x₀ (fun p => basis (idx p)))) with hNk1
  have hNnabnn : 0 ≤ Nnab := Real.sqrt_nonneg _
  have hNRmnn : 0 ≤ NRm := Real.sqrt_nonneg _
  have hNknn : 0 ≤ Nk := Real.sqrt_nonneg _
  have hNk1nn : 0 ≤ Nk1 := Real.sqrt_nonneg _
  have hcardnn : (0 : Real) ≤ (Fintype.card (Fin n) : Real) := by positivity
  rw [nablaK_antisym_eq_rm04_raise_leibniz (I := I) S t k x₀ X Vb Vc Vm
    hVbcov hVccov hVmcov]
  rw [abs_neg]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  have hper : ∀ q : Fin (4 + k),
      |nablaRm04Field (I := I) S (t : Real) x₀
            (vec5 (I := I) (X x₀) (Vb x₀) (Vc x₀) (Vm q x₀)
              (cotangentSharp (I := I) g x₀
                (nablaKRmFrozenSlotField (I := I) S (t : Real) k q Vm x₀))) +
          S.base.rm04 (t : Real) x₀
            (vec4 (I := I) (Vb x₀) (Vc x₀) (Vm q x₀)
              (cotangentSharp (I := I) g x₀
                (tensor0SCurry (I := I) (𝕜 := Real) (M := M) 1 x₀
                  (nablaKRmNablaFrozenSlotField (I := I) S (t : Real) k q Vm x₀) (X x₀))))| ≤
        (Fintype.card (Fin n) : Real) * (Nnab * Nk) +
          (Fintype.card (Fin n) : Real) * (NRm * Nk1) := by
    intro q
    refine le_trans (abs_add_le _ _) ?_
    have hT1a :
        |nablaRm04Field (I := I) S (t : Real) x₀
            (vec5 (I := I) (X x₀) (Vb x₀) (Vc x₀) (Vm q x₀)
              (cotangentSharp (I := I) g x₀
                (nablaKRmFrozenSlotField (I := I) S (t : Real) k q Vm x₀)))| ≤
          (Fintype.card (Fin n) : Real) * (Nnab * Nk) := by
      have hCS := abs_tensor05_sharp_last_le (I := I) g basis horth
        (nablaRm04Field (I := I) S (t : Real) x₀)
        (X x₀) (Vb x₀) (Vc x₀) (Vm q x₀)
        (nablaKRmFrozenSlotField (I := I) S (t : Real) k q Vm x₀)
      refine le_trans hCS ?_
      have hf1 :
          Real.sqrt (∑ e : Fin n,
              (nablaRm04Field (I := I) S (t : Real) x₀
                (vec5 (I := I) (X x₀) (Vb x₀) (Vc x₀) (Vm q x₀) (basis e))) ^ 2) ≤ Nnab := by
        rw [hNnab]
        refine Real.sqrt_le_sqrt ?_
        rw [hXa, hVb, hVc, hVm q]
        have hidx : ∀ e : Fin n,
            vec5 (I := I) (basis a) (basis b) (basis c) (basis (m q)) (basis e) =
              fun p : Fin 5 => basis ((Function.update ![a, b, c, m q, a] 4 e) p) := by
          intro e; funext p; fin_cases p <;> simp [vec5, Function.update]
        simp only [hidx]
        exact sum_sq_update_le_compNormSqMulti (I := I)
          (nablaRm04Field (I := I) S (t : Real) x₀) basis ![a, b, c, m q, a] 4
      have hf2 :
          Real.sqrt (∑ e : Fin n,
              (nablaKRmFrozenSlotField (I := I) S (t : Real) k q Vm x₀
                (fun _ : Fin 1 => basis e)) ^ 2) ≤ Nk := by
        rw [hNk]
        refine Real.sqrt_le_sqrt ?_
        have hβ : ∀ e : Fin n,
            (nablaKRmFrozenSlotField (I := I) S (t : Real) k q Vm x₀
                (fun _ : Fin 1 => basis e)) ^ 2 =
              (nablaKRm04Field (I := I) S (t : Real) k x₀
                (fun p : Fin (4 + k) => basis ((Function.update m q e) p))) ^ 2 := by
          intro e
          rw [nablaKRmFrozenSlotField_apply_vec (I := I) S (t : Real) k q Vm x₀ (basis e)]
          congr 2
          funext p
          by_cases hp : p = q
          · subst hp; simp [Function.update]
          · simp [Function.update, hp, hVm p]
        rw [Finset.sum_congr rfl (fun e _ => hβ e)]
        exact sum_sq_update_le_compNormSqMulti (I := I)
          (nablaKRm04Field (I := I) S (t : Real) k x₀) basis m q
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul hf1 hf2 (Real.sqrt_nonneg _) hNnabnn) hcardnn
    have hT1b :
        |S.base.rm04 (t : Real) x₀
            (vec4 (I := I) (Vb x₀) (Vc x₀) (Vm q x₀)
              (cotangentSharp (I := I) g x₀
                (tensor0SCurry (I := I) (𝕜 := Real) (M := M) 1 x₀
                  (nablaKRmNablaFrozenSlotField (I := I) S (t : Real) k q Vm x₀) (X x₀))))| ≤
          (Fintype.card (Fin n) : Real) * (NRm * Nk1) := by
      have hCS := abs_tensor04_sharp_last_le (I := I) g basis horth
        (S.base.rm04 (t : Real) x₀)
        (Vb x₀) (Vc x₀) (Vm q x₀)
        (tensor0SCurry (I := I) (𝕜 := Real) (M := M) 1 x₀
          (nablaKRmNablaFrozenSlotField (I := I) S (t : Real) k q Vm x₀) (X x₀))
      refine le_trans hCS ?_
      have hf1 :
          Real.sqrt (∑ e : Fin n,
              (S.base.rm04 (t : Real) x₀
                (vec4 (I := I) (Vb x₀) (Vc x₀) (Vm q x₀) (basis e))) ^ 2) ≤ NRm := by
        rw [hNRm]
        refine Real.sqrt_le_sqrt ?_
        rw [hVb, hVc, hVm q]
        have hidx : ∀ e : Fin n,
            vec4 (I := I) (basis b) (basis c) (basis (m q)) (basis e) =
              fun p : Fin 4 => basis ((Function.update ![b, c, m q, b] 3 e) p) := by
          intro e; funext p; fin_cases p <;> simp [vec4, Function.update]
        simp only [hidx]
        exact sum_sq_update_le_compNormSqMulti (I := I)
          (S.base.rm04 (t : Real) x₀) basis ![b, c, m q, b] 3
      have hf2 :
          Real.sqrt (∑ e : Fin n,
              (tensor0SCurry (I := I) (𝕜 := Real) (M := M) 1 x₀
                (nablaKRmNablaFrozenSlotField (I := I) S (t : Real) k q Vm x₀) (X x₀)
                (fun _ : Fin 1 => basis e)) ^ 2) ≤ Nk1 := by
        have hcomb : ∀ e : Fin n,
            (tensor0SCurry (I := I) (𝕜 := Real) (M := M) 1 x₀
                (nablaKRmNablaFrozenSlotField (I := I) S (t : Real) k q Vm x₀) (X x₀)
                (fun _ : Fin 1 => basis e)) ^ 2 =
              (nablaKRm04Field (I := I) S (t : Real) (k + 1) x₀
                (fun p : Fin (4 + k + 1) =>
                  basis ((Function.update (Fin.cons a m : Fin (4 + k + 1) → Fin n)
                    q.succ e) p))) ^ 2 := by
          intro e
          rw [tensor0S_curry_apply_cons]
          have hcons2 :
              (Fin.cons (X x₀) (fun _ : Fin 1 => basis e) : Fin 2 → TangentSpace I x₀) =
                vec2 (I := I) (X x₀) (basis e) := by
            funext p; fin_cases p <;> rfl
          rw [hcons2, nablaKRmFrozenSlot_eval (I := I) S t k q X Vm x₀
            (fun i _ => hVmcov i) (basis e)]
          have htuple :
              (Fin.cons (X x₀)
                  (Function.update (fun i : Fin (4 + k) => Vm i x₀) q (basis e)) :
                    Fin (4 + k + 1) → TangentSpace I x₀) =
                fun p : Fin (4 + k + 1) =>
                  basis ((Function.update (Fin.cons a m : Fin (4 + k + 1) → Fin n)
                    q.succ e) p) := by
            funext p
            refine Fin.cases ?_ (fun j => ?_) p
            · simp only [Fin.cons_zero]
              rw [Function.update_of_ne (Fin.succ_ne_zero q).symm, Fin.cons_zero, hXa]
            · simp only [Fin.cons_succ]
              by_cases hj : j = q
              · subst hj; rw [Function.update_self, Function.update_self]
              · rw [Function.update_of_ne hj,
                  Function.update_of_ne (fun h => hj (Fin.succ_injective _ h)),
                  Fin.cons_succ, hVm j]
          rw [htuple]
        rw [hNk1]
        refine Real.sqrt_le_sqrt ?_
        rw [Finset.sum_congr rfl (fun e (_ : e ∈ (Finset.univ : Finset (Fin n))) => hcomb e)]
        exact sum_sq_update_le_compNormSqMulti (I := I)
          (nablaKRm04Field (I := I) S (t : Real) (k + 1) x₀) basis (Fin.cons a m) q.succ
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul hf1 hf2 (Real.sqrt_nonneg _) hNRmnn) hcardnn
    exact add_le_add hT1a hT1b
  refine le_trans (Finset.sum_le_sum fun q _ => hper q) ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  refine le_of_eq ?_
  push_cast
  ring

omit [Module.Finite ℝ E] in
omit [SigmaCompactSpace M] in
omit [I.Boundaryless] in
theorem abs_nablaK_antisym_basis_le
    [FiniteDimensional Real E]
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D)
    (k : ℕ) (x₀ : M)
    (basis : Module.Basis (Fin n) Real (TangentSpace I x₀))
    (horth : ∀ i j : Fin n,
      (S.base.metric (t : Real)).inner x₀ (basis i) (basis j) =
        if i = j then (1 : Real) else 0)
    (a b c : Fin n) (m : Fin (4 + k) → Fin n) :
    |nablaKRm04Field (I := I) S (t : Real) (k + 3) x₀
          (Fin.cons (basis a)
            (metricTraceInput (I := I) (basis b) (basis c) (fun i : Fin (4 + k) => basis (m i)))) -
        nablaKRm04Field (I := I) S (t : Real) (k + 3) x₀
          (Fin.cons (basis a)
            (metricTraceInput (I := I) (basis c) (basis b) (fun i : Fin (4 + k) => basis (m i))))| ≤
      ((4 + k : ℕ) : Real) * (Fintype.card (Fin n) : Real) *
        (Real.sqrt (compNormSqMulti (fun idx : Fin 5 → Fin n =>
              nablaRm04Field (I := I) S (t : Real) x₀ (fun p => basis (idx p)))) *
            Real.sqrt (compNormSqMulti (fun idx : Fin (4 + k) → Fin n =>
              nablaKRm04Field (I := I) S (t : Real) k x₀ (fun p => basis (idx p)))) +
          Real.sqrt (compNormSqMulti (fun idx : Fin 4 → Fin n =>
              S.base.rm04 (t : Real) x₀ (fun p => basis (idx p)))) *
            Real.sqrt (compNormSqMulti (fun idx : Fin (4 + (k + 1)) → Fin n =>
              nablaKRm04Field (I := I) S (t : Real) (k + 1) x₀ (fun p => basis (idx p))))) := by
  classical
  obtain ⟨Xa, hXa, hXacov⟩ := TensorLieDeriv.exists_cov_zero_at_apply (I := I)
    (S.family.connection (t : Real)) x₀ (basis a)
  obtain ⟨Vb, hVb, hVbcov⟩ := TensorLieDeriv.exists_cov_zero_at_apply (I := I)
    (S.family.connection (t : Real)) x₀ (basis b)
  obtain ⟨Vc, hVc, hVccov⟩ := TensorLieDeriv.exists_cov_zero_at_apply (I := I)
    (S.family.connection (t : Real)) x₀ (basis c)
  choose Vm hVm hVmcov using fun i : Fin (4 + k) =>
    TensorLieDeriv.exists_cov_zero_at_apply (I := I)
      (S.family.connection (t : Real)) x₀ (basis (m i))
  rw [show (basis a) = Xa x₀ from hXa.symm, show (basis b) = Vb x₀ from hVb.symm,
    show (basis c) = Vc x₀ from hVc.symm,
    show (fun i : Fin (4 + k) => basis (m i)) = (fun i : Fin (4 + k) => Vm i x₀) from
      funext fun i => (hVm i).symm]
  exact abs_nablaK_antisym_covConst_le (I := I) S t k x₀ basis horth Xa Vb Vc Vm
    a b c m hXa hVb hVc hVm (hVbcov Xa) (hVccov Xa) (fun i => hVmcov i Xa)

omit [Module.Finite ℝ E] in
omit [SigmaCompactSpace M] in
omit [I.Boundaryless] in
theorem abs_spatialBracket_nablaKRm_ortho_le
    [FiniteDimensional Real E]
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D)
    (k : ℕ) (x₀ : M)
    (basis : Module.Basis (Fin n) Real (TangentSpace I x₀))
    (horth : ∀ i j : Fin n,
      (S.base.metric (t : Real)).inner x₀ (basis i) (basis j) =
        if i = j then (1 : Real) else 0)
    (i j c' : Fin n) (m' : Fin (4 + k) → Fin n) :
    |(nablaKRm04Field (I := I) S (t : Real) (k + 3) x₀
            (metricTraceInput (I := I) (basis i) (basis j)
              (Fin.cons (basis c') (fun p : Fin (4 + k) => basis (m' p)))) -
          nablaKRm04Field (I := I) S (t : Real) (k + 3) x₀
            (metricTraceInput (I := I) (basis i) (basis c')
              (Fin.cons (basis j) (fun p : Fin (4 + k) => basis (m' p))))) +
        curvatureAction0SAt (I := I) (S.base.rm13 (t : Real))
          (nablaKRm04Field (I := I) S (t : Real) (k + 1) x₀)
          (basis i) (basis c')
          (Fin.cons (basis j) (fun p : Fin (4 + k) => basis (m' p)))| ≤
      ((4 + k : ℕ) : Real) * (Fintype.card (Fin n) : Real) *
          (Real.sqrt (compNormSqMulti (fun idx : Fin 5 → Fin n =>
                nablaRm04Field (I := I) S (t : Real) x₀ (fun p => basis (idx p)))) *
              Real.sqrt (compNormSqMulti (fun idx : Fin (4 + k) → Fin n =>
                nablaKRm04Field (I := I) S (t : Real) k x₀ (fun p => basis (idx p)))) +
            Real.sqrt (compNormSqMulti (fun idx : Fin 4 → Fin n =>
                S.base.rm04 (t : Real) x₀ (fun p => basis (idx p)))) *
              Real.sqrt (compNormSqMulti (fun idx : Fin (4 + (k + 1)) → Fin n =>
                nablaKRm04Field (I := I) S (t : Real) (k + 1) x₀ (fun p => basis (idx p))))) +
        ((4 + (k + 1) : ℕ) : Real) * (Fintype.card (Fin n) : Real) *
          (Real.sqrt (compNormSqMulti (fun idx : Fin 4 → Fin n =>
                S.base.rm04 (t : Real) x₀ (fun p => basis (idx p)))) *
            Real.sqrt (compNormSqMulti (fun idx : Fin (4 + (k + 1)) → Fin n =>
              nablaKRm04Field (I := I) S (t : Real) (k + 1) x₀ (fun p => basis (idx p))))) := by
  classical
  refine le_trans (abs_add_le _ _) ?_
  have hAB1 := congrArg (nablaKRm04Field (I := I) S (t : Real) (k + 3) x₀)
    (show metricTraceInput (I := I) (basis i) (basis j)
          (Fin.cons (basis c') (fun p : Fin (4 + k) => basis (m' p)))
        = Fin.cons (basis i)
          (metricTraceInput (I := I) (basis j) (basis c') (fun p : Fin (4 + k) => basis (m' p)))
      from rfl)
  have hAB2 := congrArg (nablaKRm04Field (I := I) S (t : Real) (k + 3) x₀)
    (show metricTraceInput (I := I) (basis i) (basis c')
          (Fin.cons (basis j) (fun p : Fin (4 + k) => basis (m' p)))
        = Fin.cons (basis i)
          (metricTraceInput (I := I) (basis c') (basis j) (fun p : Fin (4 + k) => basis (m' p)))
      from rfl)
  rw [hAB1, hAB2]
  refine add_le_add (abs_nablaK_antisym_basis_le (I := I) S t k x₀ basis horth i j c' m') ?_
  have hslot :
      (Fin.cons (basis j) (fun p : Fin (4 + k) => basis (m' p)) :
          Fin (4 + k + 1) → TangentSpace I x₀) =
        fun p : Fin (4 + k + 1) =>
          basis ((Fin.cons j m' : Fin (4 + k + 1) → Fin n) p) := by
    funext p; refine Fin.cases ?_ (fun q => ?_) p <;> rfl
  rw [hslot]
  have hC :=
    abs_curvatureAction0SAt_orthoBasis_le (I := I) (S.base.metric (t : Real))
      (S.base.rm13 (t : Real)) (S.base.rm04 (t : Real) x₀)
      (solution_rm04LowersRm13At (I := I) S (t : Real) x₀) basis horth
      (nablaKRm04Field (I := I) S (t : Real) (k + 1) x₀) i c'
      (Fin.cons j m')
  rw [← compNormSqMulti_eq_compNormSq4_basis (I := I) (S.base.rm04 (t : Real) x₀) basis] at hC
  exact hC

omit [I.Boundaryless] in
omit [Module.Finite ℝ E] in
omit [SigmaCompactSpace M] in
theorem abs_spatialComm_nablaKRm_ortho_le
    [FiniteDimensional Real E]
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D)
    (k : ℕ) (x₀ : M)
    (basis : Module.Basis (Fin n) Real (TangentSpace I x₀))
    (horth : ∀ i j : Fin n,
      (S.base.metric (t : Real)).inner x₀ (basis i) (basis j) =
        if i = j then (1 : Real) else 0)
    (c' : Fin n) (m' : Fin (4 + k) → Fin n) :
    |metricTraceFirstTwo0STensor (I := I) (S.base.metric (t : Real))
          (nablaKRm04Field (I := I) S (t : Real) (k + 3) x₀)
          (Fin.cons (basis c') (fun p : Fin (4 + k) => basis (m' p))) -
        totalNabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
          (4 + k) (S.family.connection (t : Real))
          (metricTraceFirstTwoField (I := I) (M := M) (S.base.metric (t : Real))
            (nablaKRm04Field (I := I) S (t : Real) (k + 2))) x₀
          (Fin.cons (basis c') (fun p : Fin (4 + k) => basis (m' p)))| ≤
      (Fintype.card (Fin n) : Real) *
        (((4 + k : ℕ) : Real) * (Fintype.card (Fin n) : Real) *
            (Real.sqrt (compNormSqMulti (fun idx : Fin 5 → Fin n =>
                  nablaRm04Field (I := I) S (t : Real) x₀ (fun p => basis (idx p)))) *
                Real.sqrt (compNormSqMulti (fun idx : Fin (4 + k) → Fin n =>
                  nablaKRm04Field (I := I) S (t : Real) k x₀ (fun p => basis (idx p)))) +
              Real.sqrt (compNormSqMulti (fun idx : Fin 4 → Fin n =>
                  S.base.rm04 (t : Real) x₀ (fun p => basis (idx p)))) *
                Real.sqrt (compNormSqMulti (fun idx : Fin (4 + (k + 1)) → Fin n =>
                  nablaKRm04Field (I := I) S (t : Real) (k + 1) x₀ (fun p => basis (idx p))))) +
          ((4 + (k + 1) : ℕ) : Real) * (Fintype.card (Fin n) : Real) *
            (Real.sqrt (compNormSqMulti (fun idx : Fin 4 → Fin n =>
                  S.base.rm04 (t : Real) x₀ (fun p => basis (idx p)))) *
              Real.sqrt (compNormSqMulti (fun idx : Fin (4 + (k + 1)) → Fin n =>
                nablaKRm04Field (I := I) S (t : Real) (k + 1) x₀ (fun p => basis (idx p)))))) := by
  classical
  set gInv : Fin n → Fin n → Real := fun i j => if i = j then (1 : Real) else 0 with hgInv
  have hdiag : ∀ i : Fin n, gInv i i = 1 := by intro i; simp [hgInv]
  have hoff : ∀ i l : Fin n, i ≠ l → gInv i l = 0 := by intro i l hl; simp [hgInv, hl]
  have hinv : MetricInverseInBasis (I := I) (M := M) (S.base.metric (t : Real)) x₀ basis
      gInv := by
    intro i j
    refine ⟨?_, ?_⟩
    · rw [Finset.sum_eq_single i]
      · rw [hdiag i, one_mul]; exact horth i j
      · intro l _ hl; rw [hoff i l (fun h => hl h.symm), zero_mul]
      · intro h; exact absurd (Finset.mem_univ i) h
    · rw [Finset.sum_eq_single j]
      · rw [hdiag j, mul_one]; exact horth i j
      · intro l _ hl; rw [hoff l j hl, mul_zero]
      · intro h; exact absurd (Finset.mem_univ j) h
  rw [spatialComm_nablaKRm_split (I := I) S t k basis gInv hinv (basis c')
    (fun p : Fin (4 + k) => basis (m' p))]
  simp only [hgInv, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  refine le_trans (Finset.sum_le_sum fun i _ =>
    abs_spatialBracket_nablaKRm_ortho_le (I := I) S t k x₀ basis horth i i c' m') ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

end AllKBound

end DifferentialGeometry.PDE.RicciFlow
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Evolution/Curvature/Derivatives/StarSum/Reaction.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Evolution/Curvature/Derivatives/StarSum/Binary.lean ======
section

open DifferentialGeometry.Tensor.RSTensor
open DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow

open Bundle DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Tensor.Coordinates DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [IsManifold I 1 M] [IsManifold I 2 M]
variable [CompleteSpace E] [SigmaCompactSpace M] [T2Space M]

variable {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
variable {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}

omit [I.Boundaryless] [IsManifold I 2 M] in
omit [SigmaCompactSpace M] [T2Space M] in
private theorem stMetricCompat
    (S : SolutionOn (I := I) (M := M) D) (t : Real) :
    DifferentialGeometry.Geometry.Connection.IsMetricCompatible (I := I)
      (S.family.connection t) (S.family.metric t) := by
  simpa [SolutionFamily.connection, SolutionOn.family_metric] using
    DifferentialGeometry.Geometry.Connection.leviCivitaConnectionOfMetric_isMetricCompatible
      (I := I) (S.base.metric t)


def starProd (S : SolutionOn (I := I) (M := M) D) (t : Real) (a b : ℕ) :
    (r : ℕ) → Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) (((4 + a) + (4 + b)) + 2 * r)
  | 0 => tensor0SFieldProduct (𝕜 := Real) (E := E) (I := I) (n := (∞ : WithTop ℕ∞)) (s := 4 + a) (q := 4 + b)
      (nablaKRm04Field (I := I) S t a) (nablaKRm04Field (I := I) S t b)
  | (r + 1) => tensor0SFieldProduct (𝕜 := Real) (E := E) (I := I) (n := (∞ : WithTop ℕ∞))
      (s := ((4 + a) + (4 + b)) + 2 * r) (q := 2)
      (starProd S t a b r) (metricTensorField (I := I) (S.family.metric t))

def mtIter (g : SmoothRiemannianMetric I M) {s : ℕ} :
    (τ : ℕ) → Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) (s + 2 * τ) →
      Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        (n := (∞ : WithTop ℕ∞)) s
  | 0, A => A
  | (τ + 1), A => mtIter g τ
      (metricTraceFirstTwoField (I := I) (M := M) (s := s + 2 * τ) g A)

omit [I.Boundaryless] [IsManifold I 2 M] [CompleteSpace E]
    [SigmaCompactSpace M] [T2Space M] in
theorem mtIter_add (g : SmoothRiemannianMetric I M) {s : ℕ} (τ : ℕ) :
    ∀ A B : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) (s + 2 * τ),
      mtIter (I := I) g τ (A + B) = mtIter (I := I) g τ A + mtIter (I := I) g τ B := by
  induction τ with
  | zero => intro A B; rfl
  | succ τ ih =>
      intro A B
      change mtIter (I := I) g τ
          (metricTraceFirstTwoField (I := I) (M := M) (s := s + 2 * τ) g (A + B)) = _
      rw [metricTraceFirstTwoField_add, ih]
      rfl


def starBaseField
    (S : SolutionOn (I := I) (M := M) D) (t : Real) (k a b r : ℕ)
    (σ : Fin (((4 + a) + (4 + b)) + 2 * r) ≃ Fin ((4 + k) + 2 * (2 + r))) :
    Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) (4 + k) :=
  mtIter (I := I) (S.family.metric t) (2 + r)
    (Tensor0SField.domDomCongr (𝕜 := Real) (E := E) (I := I) (∞ : WithTop ℕ∞) σ (starProd (I := I) S t a b r))


inductive StarSum2 (S : SolutionOn (I := I) (M := M) D) (t : Real) :
    (k : ℕ) → Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) (4 + k) → Prop
  | zero (k : ℕ) :
      StarSum2 S t k
        (0 : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
          (n := (∞ : WithTop ℕ∞)) (4 + k))
  | add {k : ℕ}
      {A B : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        (n := (∞ : WithTop ℕ∞)) (4 + k)} :
      StarSum2 S t k A → StarSum2 S t k B → StarSum2 S t k (A + B)
  | smul {k : ℕ} (c : Real)
      {A : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        (n := (∞ : WithTop ℕ∞)) (4 + k)} :
      StarSum2 S t k A → StarSum2 S t k (c • A)
  | base (k a b r : ℕ)
      (σ : Fin (((4 + a) + (4 + b)) + 2 * r) ≃ Fin ((4 + k) + 2 * (2 + r))) :
      StarSum2 S t k (starBaseField (I := I) S t k a b r σ)


inductive StarSum2Cost (Idx : Type*) [Fintype Idx]
    (S : SolutionOn (I := I) (M := M) D) (t : Real) :
    (k : ℕ) → Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) (4 + k) → Real → Prop
  | zero (k : ℕ) :
      StarSum2Cost Idx S t k
        (0 : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
          (n := (∞ : WithTop ℕ∞)) (4 + k)) 0
  | add {k : ℕ}
      {A B : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        (n := (∞ : WithTop ℕ∞)) (4 + k)} {Ca Cb : Real} :
      StarSum2Cost Idx S t k A Ca → StarSum2Cost Idx S t k B Cb →
        StarSum2Cost Idx S t k (A + B) (Ca + Cb)
  | smul {k : ℕ} (c : Real)
      {A : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        (n := (∞ : WithTop ℕ∞)) (4 + k)} {C : Real} :
      StarSum2Cost Idx S t k A C → StarSum2Cost Idx S t k (c • A) (|c| * C)
  | base (k a b r : ℕ)
      (σ : Fin (((4 + a) + (4 + b)) + 2 * r) ≃ Fin ((4 + k) + 2 * (2 + r))) :
      StarSum2Cost Idx S t k (starBaseField (I := I) S t k a b r σ)
        ((Fintype.card Idx : Real) ^ (2 + r))

omit [I.Boundaryless] in
omit [SigmaCompactSpace M] in
theorem StarSum2Cost.mem {Idx : Type*} [Fintype Idx]
    {S : SolutionOn (I := I) (M := M) D} {t : Real} {k : ℕ}
    {T : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) (4 + k)} {C : Real}
    (hT : StarSum2Cost (I := I) Idx S t k T C) :
    StarSum2 (I := I) S t k T := by
  induction hT with
  | zero => exact StarSum2.zero _
  | add _ _ ihA ihB => exact StarSum2.add ihA ihB
  | smul c _ ih => exact StarSum2.smul c ih
  | base a b r σ => exact StarSum2.base _ a b r σ

omit [I.Boundaryless] in
omit [SigmaCompactSpace M] in
theorem StarSum2Cost.nonneg {Idx : Type*} [Fintype Idx]
    {S : SolutionOn (I := I) (M := M) D} {t : Real} {k : ℕ}
    {T : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) (4 + k)} {C : Real}
    (hT : StarSum2Cost (I := I) Idx S t k T C) : 0 ≤ C := by
  induction hT with
  | zero => exact le_rfl
  | add _ _ ihA ihB => exact add_nonneg ihA ihB
  | smul _ _ ih => exact mul_nonneg (abs_nonneg _) ih
  | base => positivity

omit [I.Boundaryless] in
omit [SigmaCompactSpace M] in
theorem StarSum2.cost {Idx : Type*} [Fintype Idx]
    {S : SolutionOn (I := I) (M := M) D} {t : Real} {k : ℕ}
    {T : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) (4 + k)}
    (hT : StarSum2 (I := I) S t k T) :
    ∃ C : Real, StarSum2Cost (I := I) Idx S t k T C := by
  induction hT with
  | zero => exact ⟨0, StarSum2Cost.zero _⟩
  | add _ _ ihA ihB =>
      obtain ⟨Ca, hCa⟩ := ihA
      obtain ⟨Cb, hCb⟩ := ihB
      exact ⟨Ca + Cb, StarSum2Cost.add hCa hCb⟩
  | smul c _ ih =>
      obtain ⟨C, hC⟩ := ih
      exact ⟨|c| * C, StarSum2Cost.smul c hC⟩
  | base a b r σ => exact ⟨_, StarSum2Cost.base _ a b r σ⟩

omit [I.Boundaryless] in
omit [SigmaCompactSpace M] in
theorem starSum2_sum {S : SolutionOn (I := I) (M := M) D} {t : Real} {k : ℕ}
    {ι : Type*} (s : Finset ι)
    (T : ι → Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) (4 + k))
    (h : ∀ q ∈ s, StarSum2 (I := I) S t k (T q)) :
    StarSum2 (I := I) S t k (∑ q ∈ s, T q) := by
  classical
  induction s using Finset.induction with
  | empty =>
      rw [Finset.sum_empty]
      exact StarSum2.zero k
  | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact StarSum2.add (h a (Finset.mem_insert_self a s))
        (ih (fun q hq => h q (Finset.mem_insert_of_mem hq)))


omit [I.Boundaryless] in
omit [SigmaCompactSpace M] in
theorem starSum2Cost_sum {Idx : Type*} [Fintype Idx]
    {S : SolutionOn (I := I) (M := M) D} {t : Real} {k : ℕ}
    {ι : Type*} (s : Finset ι)
    (T : ι → Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) (4 + k)) (C : ι → Real)
    (h : ∀ q ∈ s, StarSum2Cost (I := I) Idx S t k (T q) (C q)) :
    StarSum2Cost (I := I) Idx S t k (∑ q ∈ s, T q) (∑ q ∈ s, C q) := by
  classical
  induction s using Finset.induction with
  | empty =>
      simp only [Finset.sum_empty]
      exact StarSum2Cost.zero k
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact StarSum2Cost.add (h a (Finset.mem_insert_self a s))
        (ih (fun q hq => h q (Finset.mem_insert_of_mem hq)))


def stNabla (S : SolutionOn (I := I) (M := M) D) (t : Real) {k : ℕ}
    (T : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) (4 + k)) :
    Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) (4 + (k + 1)) :=
  totalNabla0S (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
    (4 + k) (S.family.connection t) T
    (totalNabla0S_regularity (E := E) (H := H) (I := I) (M := M)
      (4 + k) (S.family.connection t) (connSmoothInf (I := I) S t) T)

omit [I.Boundaryless] in
omit [SigmaCompactSpace M] in
theorem stNabla_realizes (S : SolutionOn (I := I) (M := M) D) (t : Real) {k : ℕ}
    (T : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) (4 + k)) :
    TotalNabla0SRealizes (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (4 + k) (S.family.connection t) T (stNabla (I := I) S t T) :=
  totalNabla0S_realizes (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
    (4 + k) (S.family.connection t) T
    (totalNabla0S_regularity (E := E) (H := H) (I := I) (M := M)
      (4 + k) (S.family.connection t) (connSmoothInf (I := I) S t) T)

omit [Module.Finite ℝ E] in
omit [I.Boundaryless] in
omit [SigmaCompactSpace M] in
theorem stNabla_zero
    [Module.Finite ℝ E]
    (S : SolutionOn (I := I) (M := M) D) (t : Real) {k : ℕ} :
    stNabla (I := I) S t
        (0 : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
          (n := (∞ : WithTop ℕ∞)) (4 + k))
      = 0 := by
  have hc := stNabla_realizes (I := I) S t
    (0 : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) (4 + k))
  have h2 := hc.smul (0 : Real)
  rw [smul_zero] at h2
  have h3 := totalNabla0SRealizes_unique (I := I) hc h2
  rw [h3, zero_smul]

omit [Module.Finite ℝ E] in
omit [I.Boundaryless] in
omit [SigmaCompactSpace M] in
theorem stNabla_add
    [Module.Finite ℝ E]
    (S : SolutionOn (I := I) (M := M) D) (t : Real) {k : ℕ}
    (A B : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) (4 + k)) :
    stNabla (I := I) S t (A + B) = stNabla (I := I) S t A + stNabla (I := I) S t B :=
  totalNabla0SRealizes_unique (I := I) (stNabla_realizes (I := I) S t (A + B))
    ((stNabla_realizes (I := I) S t A).add (stNabla_realizes (I := I) S t B))

omit [Module.Finite ℝ E] in
omit [I.Boundaryless] in
omit [SigmaCompactSpace M] in
theorem stNabla_smul
    [Module.Finite ℝ E]
    (S : SolutionOn (I := I) (M := M) D) (t : Real) {k : ℕ} (c : Real)
    (A : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) (4 + k)) :
    stNabla (I := I) S t (c • A) = c • stNabla (I := I) S t A :=
  totalNabla0SRealizes_unique (I := I) (stNabla_realizes (I := I) S t (c • A))
    ((stNabla_realizes (I := I) S t A).smul c)


omit [Module.Finite ℝ E] in
omit [I.Boundaryless] in
omit [SigmaCompactSpace M] in
theorem starProdNabla
    [Module.Finite ℝ E]
    (S : SolutionOn (I := I) (M := M) D) (t : Real) (a b : ℕ) :
    ∀ r : ℕ,
      ∃ (e₁ : Fin (((4 + (a + 1)) + (4 + b)) + 2 * r)
            ≃ Fin ((((4 + a) + (4 + b)) + 2 * r) + 1))
        (e₂ : Fin (((4 + a) + (4 + (b + 1))) + 2 * r)
            ≃ Fin ((((4 + a) + (4 + b)) + 2 * r) + 1)),
        TotalNabla0SRealizes (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
          (((4 + a) + (4 + b)) + 2 * r) (S.family.connection t)
          (starProd (I := I) S t a b r)
          (Tensor0SField.domDomCongr (𝕜 := Real) (E := E) (I := I) (∞ : WithTop ℕ∞) e₁
              (starProd (I := I) S t (a + 1) b r)
            + Tensor0SField.domDomCongr (𝕜 := Real) (E := E) (I := I) (∞ : WithTop ℕ∞) e₂
              (starProd (I := I) S t a (b + 1) r)) := by
  intro r
  induction r with
  | zero =>
      exact ⟨leibnizLeftEquiv (4 + a) (4 + b), leibnizRightEquiv (4 + a) (4 + b),
        nabla0S_product_realizes (I := I) (M := M) (S.family.connection t)
          (nablaKRm04Field (I := I) S t a) (nablaKRm04Field (I := I) S t b)
          (nablaKRm04Field (I := I) S t (a + 1)) (nablaKRm04Field (I := I) S t (b + 1))
          (nablaKRm04Field_realizes (I := I) S t a)
          (nablaKRm04Field_realizes (I := I) S t b)⟩
  | succ r ih =>
      obtain ⟨e₁, e₂, hr⟩ := ih
      have h0 := zero_realizes_metric (I := I) (S.family.connection t)
        (S.family.metric t) (stMetricCompat (I := I) S t)
      have hp := nabla0S_product_realizes (I := I) (M := M) (S.family.connection t)
        (starProd (I := I) S t a b r)
        (metricTensorField (I := I) (S.family.metric t)) _ 0 hr h0
      rw [tensor0SField_product_zero, Tensor0SField.domDomCongr_zero, add_zero,
        tensor0SField_product_add_left, tensor0SField_product_domDomCongr_left,
        tensor0SField_product_domDomCongr_left, Tensor0SField.domDomCongr_add,
        Tensor0SField.domDomCongr_trans, Tensor0SField.domDomCongr_trans] at hp
      exact ⟨_, _, hp⟩


omit [I.Boundaryless] [CompleteSpace E] in
omit [SigmaCompactSpace M] in
theorem stNablaMtIter
    (g : SmoothRiemannianMetric I M)
    (cov : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (hmc : DifferentialGeometry.Geometry.Connection.IsMetricCompatible (I := I) cov g)
    {s : ℕ} (τ : ℕ) :
    ∀ (A : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        (n := (∞ : WithTop ℕ∞)) (s + 2 * τ))
      (nablaA : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        (n := (∞ : WithTop ℕ∞)) ((s + 2 * τ) + 1)),
      TotalNabla0SRealizes (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        (s + 2 * τ) cov A nablaA →
      ∃ ρ : Fin ((s + 2 * τ) + 1) ≃ Fin ((s + 1) + 2 * τ),
        TotalNabla0SRealizes (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
          s cov (mtIter (I := I) g τ A)
          (mtIter (I := I) g τ
            (Tensor0SField.domDomCongr (𝕜 := Real) (E := E) (I := I) (∞ : WithTop ℕ∞) ρ nablaA)) := by
  induction τ with
  | zero =>
      intro A nablaA h
      refine ⟨Equiv.refl _, ?_⟩
      rw [Tensor0SField.domDomCongr_refl]
      exact h
  | succ τ ih =>
      intro A nablaA h
      have h1 := nablaRealizes_metricTraceFirstTwo (I := I) (M := M) (s := s + 2 * τ)
        cov g hmc A nablaA h
      obtain ⟨ρ', h2⟩ := ih
        (metricTraceFirstTwoField (I := I) (M := M) (s := s + 2 * τ) g A)
        (metricTraceFirstTwoField (I := I) (M := M) (s := (s + 2 * τ) + 1) g
          (Tensor0SField.domDomCongr (𝕜 := Real) (E := E) (I := I) (∞ : WithTop ℕ∞)
            (traceNablaShuffle (s + 2 * τ)) nablaA)) h1
      rw [← metricTraceFirstTwoField_domDomCongr_frontExtendEquiv (I := I) (M := M) g ρ'
            (Tensor0SField.domDomCongr (𝕜 := Real) (E := E) (I := I) (∞ : WithTop ℕ∞)
              (traceNablaShuffle (s + 2 * τ)) nablaA),
          Tensor0SField.domDomCongr_trans] at h2
      exact ⟨_, h2⟩


omit [I.Boundaryless] in
omit [Module.Finite ℝ E] in
omit [SigmaCompactSpace M] in
theorem stNabla_starBase
    [Module.Finite ℝ E]
    (S : SolutionOn (I := I) (M := M) D) (t : Real)
    (k a b r : ℕ)
    (σ : Fin (((4 + a) + (4 + b)) + 2 * r) ≃ Fin ((4 + k) + 2 * (2 + r))) :
    ∃ (σL : Fin (((4 + (a + 1)) + (4 + b)) + 2 * r) ≃ Fin ((4 + (k + 1)) + 2 * (2 + r)))
      (σR : Fin (((4 + a) + (4 + (b + 1))) + 2 * r) ≃ Fin ((4 + (k + 1)) + 2 * (2 + r))),
      stNabla (I := I) S t (starBaseField (I := I) S t k a b r σ)
    = starBaseField (I := I) S t (k + 1) (a + 1) b r σL
        + starBaseField (I := I) S t (k + 1) a (b + 1) r σR := by
  classical
  obtain ⟨e₁, e₂, hP⟩ := starProdNabla (I := I) S t a b r
  have h2 := totalNabla0SRealizes_domDomCongr (I := I) (S.family.connection t) σ _ _ hP
  obtain ⟨ρ, h3⟩ := stNablaMtIter (I := I) (S.family.metric t) (S.family.connection t)
    (stMetricCompat (I := I) S t) (s := 4 + k) (2 + r) _ _ h2
  have heq := totalNabla0SRealizes_unique (I := I)
    (stNabla_realizes (I := I) S t (starBaseField (I := I) S t k a b r σ)) h3
  refine ⟨e₁.trans ((frontExtendEquiv σ).trans ρ),
    e₂.trans ((frontExtendEquiv σ).trans ρ), ?_⟩
  rw [heq]
  simp only [Tensor0SField.domDomCongr_add, Tensor0SField.domDomCongr_trans,
    Equiv.trans_assoc, starBaseField]
  rw [mtIter_add]

omit [I.Boundaryless] in
omit [Module.Finite ℝ E] in
omit [SigmaCompactSpace M] in
theorem StarSum2.nabla
    [Module.Finite ℝ E]
    {S : SolutionOn (I := I) (M := M) D} {t : Real}
    {k : ℕ}
    {T : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) (4 + k)}
    (hT : StarSum2 (I := I) S t k T) :
    StarSum2 (I := I) S t (k + 1) (stNabla (I := I) S t T) := by
  induction hT with
  | zero =>
      rw [stNabla_zero]
      exact StarSum2.zero _
  | add hA hB ihA ihB =>
      rw [stNabla_add]
      exact StarSum2.add ihA ihB
  | smul c hA ih =>
      rw [stNabla_smul]
      exact StarSum2.smul c ih
  | base a b r σ =>
      obtain ⟨σL, σR, h⟩ := stNabla_starBase (I := I) S t _ a b r σ
      rw [h]
      exact StarSum2.add (StarSum2.base _ (a + 1) b r σL)
        (StarSum2.base _ a (b + 1) r σR)


omit [I.Boundaryless] in
omit [Module.Finite ℝ E] in
omit [SigmaCompactSpace M] in
theorem StarSum2Cost.nabla
    [Module.Finite ℝ E]
    {Idx : Type*} [Fintype Idx]
    {S : SolutionOn (I := I) (M := M) D} {t : Real} {k : ℕ}
    {T : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) (4 + k)} {C : Real}
    (hT : StarSum2Cost (I := I) Idx S t k T C) :
    StarSum2Cost (I := I) Idx S t (k + 1) (stNabla (I := I) S t T) (2 * C) := by
  induction hT with
  | zero =>
      rw [stNabla_zero]
      simpa using (StarSum2Cost.zero (I := I) (Idx := Idx) (S := S) (t := t) (k + 1))
  | add hA hB ihA ihB =>
      rw [stNabla_add]
      simpa [mul_add] using StarSum2Cost.add ihA ihB
  | smul c hA ih =>
      rw [stNabla_smul]
      simpa [mul_assoc, mul_left_comm, mul_comm] using StarSum2Cost.smul c ih
  | base a b r σ =>
      obtain ⟨σL, σR, h⟩ := stNabla_starBase (I := I) S t _ a b r σ
      rw [h]
      simpa [two_mul] using
        (StarSum2Cost.add
          (StarSum2Cost.base (I := I) (Idx := Idx) (S := S) (t := t)
            _ (a + 1) b r σL)
          (StarSum2Cost.base (I := I) (Idx := Idx) (S := S) (t := t)
            _ a (b + 1) r σR))


def stNormSq (S : SolutionOn (I := I) (M := M) D) (t : Real) (j : ℕ) (x : M)
    {Idx : Type*} [Fintype Idx]
    (basis : Module.Basis Idx Real (TangentSpace I x)) : Real :=
  compNormSqMulti (fun m : Fin (4 + j) → Idx =>
    nablaKRm04Field (I := I) S t j x (fun p => basis (m p)))

private theorem sumIdentityDiag {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (X : Idx → Idx → Real) :
    (∑ i : Idx, ∑ j : Idx, identityInvMetric (Idx := Idx) i j * X i j)
      = ∑ i : Idx, X i i := by
  classical
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · rw [identityInvMetric_apply_self, one_mul]
  · intro j _ hj
    rw [identityInvMetric, diagonalInvMetric_eq_zero_of_ne (fun h => hj h.symm), zero_mul]
  · intro h; exact absurd (Finset.mem_univ i) h

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M]
    [IsManifold I 1 M] [IsManifold I 2 M] [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
private theorem mtInputBasis {x : M} {Idx : Type*} {s' : ℕ}
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (r r' : Idx) (mm : Fin s' → Idx) :
    ∃ mIdx : Fin (s' + 2) → Idx,
      metricTraceInput (I := I) (basis r) (basis r') (fun p => basis (mm p))
        = fun q => basis (mIdx q) := by
  refine ⟨fun q => if h0 : (q : ℕ) = 0 then r else if h1 : (q : ℕ) = 1 then r'
    else mm ⟨(q : ℕ) - 2, by have := q.isLt; omega⟩, ?_⟩
  funext q
  simp only [metricTraceInput_apply]
  split_ifs <;> rfl


omit [Module.Finite ℝ E] in
omit [I.Boundaryless] [IsManifold I 2 M] [CompleteSpace E]
    [SigmaCompactSpace M] [T2Space M] in
private theorem mtfOrthoBd
    [Module.Finite ℝ E]
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (g : SmoothRiemannianMetric I M) {x : M} {s' : ℕ}
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (horth : ∀ i j : Idx,
      g.inner x (basis i) (basis j) = if i = j then (1 : Real) else 0)
    (X : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) (s' + 2))
    (c : Real)
    (hX : ∀ mm : Fin (s' + 2) → Idx, |X x (fun q => basis (mm q))| ≤ c)
    (mm : Fin s' → Idx) :
    |metricTraceFirstTwoField (I := I) (M := M) g X x (fun q => basis (mm q))| ≤
      (Fintype.card Idx : Real) * c := by
  classical
  have hinv := Tensor0SBundle.metricInverseInBasis_identity_of_orthonormal
    (I := I) g basis horth
  rw [metricTraceFirstTwoField_apply, metricTraceFirstTwo0STensor_apply,
    metricTraceFirstTwo0SAt_eq_sum_basis (I := I) g basis
      (identityInvMetric (Idx := Idx)) hinv (X x) (fun q => basis (mm q))]
  unfold metricTrace0S2InBasis
  rw [sumIdentityDiag (fun i j => (X x)
    (metricTraceInput (I := I) (basis i) (basis j) (fun q => basis (mm q))))]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  rw [show (Fintype.card Idx : Real) * c = ∑ _i : Idx, c from by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]]
  refine Finset.sum_le_sum fun i _ => ?_
  obtain ⟨mIdx, hmt⟩ := mtInputBasis (I := I) basis i i mm
  rw [hmt]
  exact hX _


omit [Module.Finite ℝ E] in
omit [I.Boundaryless] [IsManifold I 2 M] [CompleteSpace E]
    [SigmaCompactSpace M] [T2Space M] in
private theorem mtIterOrthoBd
    [Module.Finite ℝ E]
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (g : SmoothRiemannianMetric I M) {x : M}
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (horth : ∀ i j : Idx,
      g.inner x (basis i) (basis j) = if i = j then (1 : Real) else 0)
    {s' : ℕ} (τ : ℕ) :
    ∀ (X : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        (n := (∞ : WithTop ℕ∞)) (s' + 2 * τ)) (c : Real),
      (∀ mm : Fin (s' + 2 * τ) → Idx, |X x (fun q => basis (mm q))| ≤ c) →
      ∀ mm : Fin s' → Idx,
        |mtIter (I := I) g τ X x (fun q => basis (mm q))| ≤
          (Fintype.card Idx : Real) ^ τ * c := by
  induction τ with
  | zero =>
      intro X c hX mm
      unfold mtIter
      change ∀ mm : Fin s' → Idx, |X x (fun q => basis (mm q))| ≤ c at hX
      rw [pow_zero, one_mul]
      exact hX mm
  | succ τ ih =>
      intro X c hX mm
      have h1 : ∀ mm' : Fin ((s' + 2 * τ) + 2) → Idx,
          |X x (fun q => basis (mm' q))| ≤ c := fun mm' => hX mm'
      have h2 := ih (metricTraceFirstTwoField (I := I) (M := M) (s := s' + 2 * τ) g X)
        ((Fintype.card Idx : Real) * c)
        (fun mm' => mtfOrthoBd (I := I) g basis horth (s' := s' + 2 * τ) X c h1 mm') mm
      refine le_trans h2 (le_of_eq ?_)
      ring


omit [I.Boundaryless] in
omit [SigmaCompactSpace M] in
private theorem starProdBd {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (S : SolutionOn (I := I) (M := M) D) (t : Real) (a b : ℕ) {x : M}
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (horth : ∀ i j : Idx,
      (S.family.metric t).inner x (basis i) (basis j) = if i = j then (1 : Real) else 0) :
    ∀ (r : ℕ) (mm : Fin ((((4 + a) + (4 + b)) + 2 * r)) → Idx),
      |starProd (I := I) S t a b r x (fun q => basis (mm q))| ≤
        Real.sqrt (stNormSq (I := I) S t a x basis) *
          Real.sqrt (stNormSq (I := I) S t b x basis) := by
  intro r
  induction r with
  | zero =>
      intro mm
      have hpf := Bundle.continuousMultilinearMap.product_fun_apply
        (𝕜 := Real) (B := M) (F := E) (E := TangentSpace I)
        (s := 4 + a) (q := 4 + b) (x := x)
        (nablaKRm04Field (I := I) S t a x) (nablaKRm04Field (I := I) S t b x)
        (fun q => basis (mm q))
      refine le_trans (le_of_eq (congrArg abs hpf)) ?_
      rw [abs_mul]
      refine mul_le_mul ?_ ?_ (abs_nonneg _) (Real.sqrt_nonneg _)
      · exact Real.abs_le_sqrt (sq_le_compNormSqMulti
          (fun m' : Fin (4 + a) → Idx =>
            nablaKRm04Field (I := I) S t a x (fun p => basis (m' p))) _)
      · exact Real.abs_le_sqrt (sq_le_compNormSqMulti
          (fun m' : Fin (4 + b) → Idx =>
            nablaKRm04Field (I := I) S t b x (fun p => basis (m' p))) _)
  | succ r ih =>
      intro mm
      have hpf := Bundle.continuousMultilinearMap.product_fun_apply
        (𝕜 := Real) (B := M) (F := E) (E := TangentSpace I)
        (s := (4 + a) + (4 + b) + 2 * r) (q := 2) (x := x)
        (starProd (I := I) S t a b r x)
        (metricTensorField (I := I) (S.family.metric t) x)
        (fun q => basis (mm q))
      refine le_trans (le_of_eq (congrArg abs hpf)) ?_
      rw [abs_mul]
      change
        |Tensor0SSpace.eval (starProd (I := I) S t a b r x)
            ((fun q => basis (mm q)) ∘ Fin.castAdd 2)| *
          |Tensor0SSpace.eval (metricTensorField (I := I) (S.family.metric t) x)
            ((fun q => basis (mm q)) ∘ Fin.natAdd (((4 + a) + (4 + b)) + 2 * r))| ≤ _
      rw [metricTensorField_eval]
      refine le_trans (mul_le_mul (ih _) ?_ (abs_nonneg _)
        (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))) (le_of_eq (mul_one _))
      change |(S.family.metric t).inner x
          (basis (mm (Fin.natAdd (((4 + a) + (4 + b)) + 2 * r) (0 : Fin 2))))
          (basis (mm (Fin.natAdd (((4 + a) + (4 + b)) + 2 * r) (1 : Fin 2))))| ≤ 1
      rw [horth]
      split_ifs <;> simp


omit [Module.Finite ℝ E] in
omit [I.Boundaryless] in
omit [SigmaCompactSpace M] in
theorem StarSum2Cost.bound
    [Module.Finite ℝ E]
    {S : SolutionOn (I := I) (M := M) D} {t : Real}
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    {k : ℕ}
    {T : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) (4 + k)} {C : Real}
    (hT : StarSum2Cost (I := I) Idx S t k T C) :
    ∀ (x : M) (basis : Module.Basis Idx Real (TangentSpace I x)),
      (∀ i j : Idx, (S.family.metric t).inner x (basis i) (basis j)
          = if i = j then (1 : Real) else 0) →
      ∀ m : Fin (4 + k) → Idx,
        |T x (fun p => basis (m p))| ≤
          C * ∑ j ∈ Finset.range (k + 1),
            Real.sqrt (stNormSq (I := I) S t j x basis) *
              Real.sqrt (stNormSq (I := I) S t (k - j) x basis) := by
  classical
  induction hT with
  | zero =>
      intro x basis _ m
      simp [ContMDiffSection.coe_zero]
  | @add A B Ca Cb hA hB ihA ihB =>
      intro x basis horth m
      have h1 := ihA x basis horth m
      have h2 := ihB x basis horth m
      have hval : (A + B) x (fun p => basis (m p))
          = A x (fun p => basis (m p)) + B x (fun p => basis (m p)) := rfl
      rw [hval]
      refine le_trans (abs_add_le _ _) (le_trans (add_le_add h1 h2) (le_of_eq (by ring)))
  | @smul c A C hA ih =>
      intro x basis horth m
      have h1 := ih x basis horth m
      have hval : (c • A) x (fun p => basis (m p))
          = c * (A x (fun p => basis (m p))) := rfl
      rw [hval, abs_mul]
      exact le_trans (mul_le_mul_of_nonneg_left h1 (abs_nonneg c)) (le_of_eq (by ring))
  | base a b r σ =>
      intro x basis horth m
      have hcard := Fintype.card_congr σ
      simp only [Fintype.card_fin] at hcard
      have hab : a + b = k := by omega
      have hinner : ∀ mm : Fin ((4 + k) + 2 * (2 + r)) → Idx,
          |(Tensor0SField.domDomCongr (𝕜 := Real) (E := E) (I := I) (∞ : WithTop ℕ∞) σ
              (starProd (I := I) S t a b r)) x (fun q => basis (mm q))| ≤
            Real.sqrt (stNormSq (I := I) S t a x basis) *
              Real.sqrt (stNormSq (I := I) S t b x basis) := by
        intro mm
        change
          |Tensor0SSpace.eval
              ((Tensor0SField.domDomCongr (𝕜 := Real) (E := E) (I := I)
                (∞ : WithTop ℕ∞) σ (starProd (I := I) S t a b r)) x)
              (fun q => basis (mm q))| ≤ _
        rw [Tensor0SField.domDomCongr_apply, Tensor0SSpace.eval_domDomCongr]
        exact starProdBd (I := I) S t a b basis horth r (fun p => mm (σ p))
      have htop := mtIterOrthoBd (I := I) (S.family.metric t) basis horth
        (s' := 4 + k) (2 + r) _ _ hinner m
      have hmem : a ∈ Finset.range (k + 1) := Finset.mem_range.mpr (by omega)
      have hb : k - a = b := by omega
      have hsingle : Real.sqrt (stNormSq (I := I) S t a x basis) *
            Real.sqrt (stNormSq (I := I) S t b x basis) ≤
          ∑ j ∈ Finset.range (k + 1),
            Real.sqrt (stNormSq (I := I) S t j x basis) *
              Real.sqrt (stNormSq (I := I) S t (k - j) x basis) := by
        have hs := Finset.single_le_sum
          (f := fun j => Real.sqrt (stNormSq (I := I) S t j x basis) *
            Real.sqrt (stNormSq (I := I) S t (k - j) x basis))
          (fun j _ => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hmem
        simp only [hb] at hs
        exact hs
      exact le_trans htop (mul_le_mul_of_nonneg_left hsingle (by positivity))


omit [Module.Finite ℝ E] in
omit [I.Boundaryless] in
omit [SigmaCompactSpace M] in
theorem StarSum2.bound
    [Module.Finite ℝ E]
    {S : SolutionOn (I := I) (M := M) D} {t : Real}
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    {k : ℕ}
    {T : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) (4 + k)}
    (hT : StarSum2 (I := I) S t k T) :
    ∃ C : Real, 0 ≤ C ∧
      ∀ (x : M) (basis : Module.Basis Idx Real (TangentSpace I x)),
        (∀ i j : Idx, (S.family.metric t).inner x (basis i) (basis j)
            = if i = j then (1 : Real) else 0) →
        ∀ m : Fin (4 + k) → Idx,
          |T x (fun p => basis (m p))| ≤
            C * ∑ j ∈ Finset.range (k + 1),
              Real.sqrt (stNormSq (I := I) S t j x basis) *
                Real.sqrt (stNormSq (I := I) S t (k - j) x basis) := by
  classical
  induction hT with
  | zero =>
      refine ⟨0, le_refl 0, fun x basis _ m => ?_⟩
      simp [ContMDiffSection.coe_zero]
  | @add A B hA hB ihA ihB =>
      obtain ⟨Ca, hCa0, hCa⟩ := ihA
      obtain ⟨Cb, hCb0, hCb⟩ := ihB
      refine ⟨Ca + Cb, add_nonneg hCa0 hCb0, fun x basis horth m => ?_⟩
      have h1 := hCa x basis horth m
      have h2 := hCb x basis horth m
      have hval : (A + B) x (fun p => basis (m p))
          = A x (fun p => basis (m p)) + B x (fun p => basis (m p)) := rfl
      rw [hval]
      refine le_trans (abs_add_le _ _) (le_trans (add_le_add h1 h2) (le_of_eq (by ring)))
  | @smul c A hA ih =>
      obtain ⟨Ca, hCa0, hCa⟩ := ih
      refine ⟨|c| * Ca, mul_nonneg (abs_nonneg c) hCa0, fun x basis horth m => ?_⟩
      have h1 := hCa x basis horth m
      have hval : (c • A) x (fun p => basis (m p))
          = c * (A x (fun p => basis (m p))) := rfl
      rw [hval, abs_mul]
      exact le_trans (mul_le_mul_of_nonneg_left h1 (abs_nonneg c)) (le_of_eq (by ring))
  | base a b r σ =>
      have hcard := Fintype.card_congr σ
      simp only [Fintype.card_fin] at hcard
      have hab : a + b = k := by omega
      refine ⟨(Fintype.card Idx : Real) ^ (2 + r), by positivity,
        fun x basis horth m => ?_⟩
      have hinner : ∀ mm : Fin ((4 + k) + 2 * (2 + r)) → Idx,
          |(Tensor0SField.domDomCongr (𝕜 := Real) (E := E) (I := I) (∞ : WithTop ℕ∞) σ
              (starProd (I := I) S t a b r)) x (fun q => basis (mm q))| ≤
            Real.sqrt (stNormSq (I := I) S t a x basis) *
              Real.sqrt (stNormSq (I := I) S t b x basis) := by
        intro mm
        change
          |Tensor0SSpace.eval
              ((Tensor0SField.domDomCongr (𝕜 := Real) (E := E) (I := I)
                (∞ : WithTop ℕ∞) σ (starProd (I := I) S t a b r)) x)
              (fun q => basis (mm q))| ≤ _
        rw [Tensor0SField.domDomCongr_apply, Tensor0SSpace.eval_domDomCongr]
        exact starProdBd (I := I) S t a b basis horth r (fun p => mm (σ p))
      have htop := mtIterOrthoBd (I := I) (S.family.metric t) basis horth
        (s' := 4 + k) (2 + r) _ _ hinner m
      have hmem : a ∈ Finset.range (k + 1) := Finset.mem_range.mpr (by omega)
      have hb : k - a = b := by omega
      have hsingle : Real.sqrt (stNormSq (I := I) S t a x basis) *
            Real.sqrt (stNormSq (I := I) S t b x basis) ≤
          ∑ j ∈ Finset.range (k + 1),
            Real.sqrt (stNormSq (I := I) S t j x basis) *
              Real.sqrt (stNormSq (I := I) S t (k - j) x basis) := by
        have hs := Finset.single_le_sum
          (f := fun j => Real.sqrt (stNormSq (I := I) S t j x basis) *
            Real.sqrt (stNormSq (I := I) S t (k - j) x basis))
          (fun j _ => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hmem
        simp only [hb] at hs
        exact hs
      exact le_trans htop (mul_le_mul_of_nonneg_left hsingle (by positivity))


omit [Module.Finite ℝ E] in
omit [I.Boundaryless] [IsManifold I 2 M] [CompleteSpace E]
    [SigmaCompactSpace M] [T2Space M] in
private theorem mtfDiag
    [Module.Finite ℝ E]
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (g : SmoothRiemannianMetric I M) {x : M} {s' : ℕ}
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (horth : ∀ i j : Idx,
      g.inner x (basis i) (basis j) = if i = j then (1 : Real) else 0)
    (X : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) (s' + 2))
    (mm : Fin s' → Idx) :
    metricTraceFirstTwoField (I := I) (M := M) g X x (fun q => basis (mm q))
      = ∑ i : Idx, X x
          (metricTraceInput (I := I) (basis i) (basis i) (fun q => basis (mm q))) := by
  classical
  have hinv := Tensor0SBundle.metricInverseInBasis_identity_of_orthonormal
    (I := I) g basis horth
  rw [metricTraceFirstTwoField_apply, metricTraceFirstTwo0STensor_apply,
    metricTraceFirstTwo0SAt_eq_sum_basis (I := I) g basis
      (identityInvMetric (Idx := Idx)) hinv (X x) (fun q => basis (mm q))]
  unfold metricTrace0S2InBasis
  rw [sumIdentityDiag (fun i j => (X x)
    (metricTraceInput (I := I) (basis i) (basis j) (fun q => basis (mm q))))]


omit [Module.Finite ℝ E] in
omit [I.Boundaryless] in
omit [SigmaCompactSpace M] in
theorem starBase_comp_eq
    [Module.Finite ℝ E]
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (S : SolutionOn (I := I) (M := M) D) (t : Real) (k a b : ℕ) {x : M}
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (horth : ∀ i j : Idx,
      (S.family.metric t).inner x (basis i) (basis j) = if i = j then (1 : Real) else 0)
    (σ : Fin (((4 + a) + (4 + b)) + 2 * 0) ≃ Fin ((4 + k) + 2 * (2 + 0)))
    (m : Fin (4 + k) → Idx) :
    starBaseField (I := I) S t k a b 0 σ x (fun p => basis (m p))
      = ∑ j : Idx, ∑ i : Idx,
          (Tensor0SField.domDomCongr (𝕜 := Real) (E := E) (I := I) (∞ : WithTop ℕ∞) σ (starProd (I := I) S t a b 0)) x
            (metricTraceInput (I := I) (basis i) (basis i)
              (metricTraceInput (I := I) (basis j) (basis j)
                (fun p => basis (m p)))) := by
  classical
  rw [starBaseField]
  set A := Tensor0SField.domDomCongr (𝕜 := Real) (E := E) (I := I) (∞ : WithTop ℕ∞) σ (starProd (I := I) S t a b 0) with hA
  rw [show mtIter (I := I) (S.family.metric t) (2 + 0) A
      = metricTraceFirstTwoField (I := I) (M := M) (S.family.metric t)
          (metricTraceFirstTwoField (I := I) (M := M) (S.family.metric t) A) from rfl]
  rw [mtfDiag (I := I) (S.family.metric t) basis horth
    (metricTraceFirstTwoField (I := I) (M := M) (S.family.metric t) A) m]
  refine Finset.sum_congr rfl fun j _ => ?_
  obtain ⟨mIdx, hmIdx⟩ := mtInputBasis (I := I) basis j j m
  rw [hmIdx, mtfDiag (I := I) (S.family.metric t) basis horth A mIdx, ← hmIdx]


omit [Module.Finite ℝ E] in
omit [I.Boundaryless] in
omit [SigmaCompactSpace M] in
theorem starBaseProd_eq
    [Module.Finite ℝ E]
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (S : SolutionOn (I := I) (M := M) D) (t : Real) (k a b : ℕ) {x : M}
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (horth : ∀ i j : Idx,
      (S.family.metric t).inner x (basis i) (basis j) = if i = j then (1 : Real) else 0)
    (σ : Fin (((4 + a) + (4 + b)) + 2 * 0) ≃ Fin ((4 + k) + 2 * (2 + 0)))
    (m : Fin (4 + k) → Idx) :
    starBaseField (I := I) S t k a b 0 σ x (fun p => basis (m p))
      = ∑ j : Idx, ∑ i : Idx,
          nablaKRm04Field (I := I) S t a x
              (fun p => metricTraceInput (I := I) (basis i) (basis i)
                (metricTraceInput (I := I) (basis j) (basis j) (fun p => basis (m p)))
                (σ (Fin.castAdd (4 + b) p)))
            * nablaKRm04Field (I := I) S t b x
              (fun p => metricTraceInput (I := I) (basis i) (basis i)
                (metricTraceInput (I := I) (basis j) (basis j) (fun p => basis (m p)))
                (σ (Fin.natAdd (4 + a) p))) := by
  rw [starBase_comp_eq (I := I) S t k a b basis horth σ m]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  change Tensor0SSpace.eval
      ((Tensor0SField.domDomCongr (𝕜 := Real) (E := E) (I := I)
        (∞ : WithTop ℕ∞) σ (starProd (I := I) S t a b 0)) x)
      (metricTraceInput (I := I) (basis i) (basis i)
        (metricTraceInput (I := I) (basis j) (basis j) (fun p => basis (m p)))) =
    Tensor0SSpace.eval (nablaKRm04Field (I := I) S t a x)
        (fun p => metricTraceInput (I := I) (basis i) (basis i)
          (metricTraceInput (I := I) (basis j) (basis j) (fun p => basis (m p)))
          (σ (Fin.castAdd (4 + b) p))) *
      Tensor0SSpace.eval (nablaKRm04Field (I := I) S t b x)
        (fun p => metricTraceInput (I := I) (basis i) (basis i)
          (metricTraceInput (I := I) (basis j) (basis j) (fun p => basis (m p)))
          (σ (Fin.natAdd (4 + a) p)))
  rw [Tensor0SField.domDomCongr_apply, Tensor0SSpace.eval_domDomCongr,
    show starProd (I := I) S t a b 0 =
        tensor0SFieldProduct (𝕜 := Real) (E := E) (I := I) (∞ : WithTop ℕ∞)
          (nablaKRm04Field (I := I) S t a) (nablaKRm04Field (I := I) S t b) from rfl,
    tensor0SField_product_eval]
  rfl

def btPermE : Fin (((4 + 0) + (4 + 0)) + 2 * 0) ≃ Fin ((4 + 0) + 2 * (2 + 0)) :=
  Equiv.ofBijective ![4, 0, 5, 2, 6, 1, 7, 3] (by decide)


omit [Module.Finite ℝ E] in
omit [I.Boundaryless] in
omit [SigmaCompactSpace M] in
theorem btStar_eq
    [Module.Finite ℝ E]
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (S : SolutionOn (I := I) (M := M) D) (t : Real) {x : M}
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (horth : ∀ i j : Idx,
      (S.family.metric t).inner x (basis i) (basis j) = if i = j then (1 : Real) else 0)
    (m : Fin (4 + 0) → Idx) :
    starBaseField (I := I) S t 0 0 0 0 btPermE x (fun p => basis (m p))
      = ∑ e : Idx, ∑ f : Idx,
          nablaKRm04Field (I := I) S t 0 x (fun p => basis (![m 0, e, m 1, f] p))
            * nablaKRm04Field (I := I) S t 0 x (fun p => basis (![m 2, e, m 3, f] p)) := by
  classical
  rw [starBaseProd_eq (I := I) S t 0 0 0 basis horth btPermE m, Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun f _ => ?_
  have hL : (fun p => metricTraceInput (I := I) (basis e) (basis e)
        (metricTraceInput (I := I) (basis f) (basis f) (fun p => basis (m p)))
        (btPermE (Fin.castAdd (4 + 0) p)))
      = (fun p => basis (![m 0, e, m 1, f] p)) := by
    funext p
    fin_cases p <;>
      simp [btPermE, Equiv.ofBijective, Fin.castAdd, Fin.castLE, metricTraceInput_apply]
  have hR : (fun p => metricTraceInput (I := I) (basis e) (basis e)
        (metricTraceInput (I := I) (basis f) (basis f) (fun p => basis (m p)))
        (btPermE (Fin.natAdd (4 + 0) p)))
      = (fun p => basis (![m 2, e, m 3, f] p)) := by
    funext p
    fin_cases p <;>
      simp [btPermE, Equiv.ofBijective, Fin.natAdd, metricTraceInput_apply]
  rw [hL, hR]

def σBt2 : Fin (((4 + 0) + (4 + 0)) + 2 * 0) ≃ Fin ((4 + 0) + 2 * (2 + 0)) :=
  Equiv.ofBijective ![4, 0, 5, 2, 7, 1, 6, 3] (by decide)

def σBt3 : Fin (((4 + 0) + (4 + 0)) + 2 * 0) ≃ Fin ((4 + 0) + 2 * (2 + 0)) :=
  Equiv.ofBijective ![4, 0, 6, 2, 5, 1, 7, 3] (by decide)

def σBt4 : Fin (((4 + 0) + (4 + 0)) + 2 * 0) ≃ Fin ((4 + 0) + 2 * (2 + 0)) :=
  Equiv.ofBijective ![4, 0, 7, 2, 5, 1, 6, 3] (by decide)

def σD1 : Fin (((4 + 0) + (4 + 0)) + 2 * 0) ≃ Fin ((4 + 0) + 2 * (2 + 0)) :=
  Equiv.ofBijective ![4, 0, 2, 1, 3, 5, 6, 7] (by decide)

def σD2 : Fin (((4 + 0) + (4 + 0)) + 2 * 0) ≃ Fin ((4 + 0) + 2 * (2 + 0)) :=
  Equiv.ofBijective ![5, 0, 2, 1, 4, 3, 6, 7] (by decide)

def σD3 : Fin (((4 + 0) + (4 + 0)) + 2 * 0) ≃ Fin ((4 + 0) + 2 * (2 + 0)) :=
  Equiv.ofBijective ![6, 0, 2, 1, 4, 5, 3, 7] (by decide)

def σD4 : Fin (((4 + 0) + (4 + 0)) + 2 * 0) ≃ Fin ((4 + 0) + 2 * (2 + 0)) :=
  Equiv.ofBijective ![7, 0, 2, 1, 4, 5, 6, 3] (by decide)


def e0Field (S : SolutionOn (I := I) (M := M) D) (t : Real) :
    Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) (4 + 0) :=
  (-2 : Real) • starBaseField (I := I) S t 0 0 0 0 btPermE
    + (2 : Real) • starBaseField (I := I) S t 0 0 0 0 σBt2
    + (-2 : Real) • starBaseField (I := I) S t 0 0 0 0 σBt3
    + (2 : Real) • starBaseField (I := I) S t 0 0 0 0 σBt4
    + starBaseField (I := I) S t 0 0 0 0 σD1
    + starBaseField (I := I) S t 0 0 0 0 σD2
    + starBaseField (I := I) S t 0 0 0 0 σD3
    + starBaseField (I := I) S t 0 0 0 0 σD4

omit [I.Boundaryless] in
omit [SigmaCompactSpace M] in
theorem e0Field_mem (S : SolutionOn (I := I) (M := M) D) (t : Real) :
    StarSum2 (I := I) S t 0 (e0Field (I := I) S t) := by
  unfold e0Field
  refine StarSum2.add (StarSum2.add (StarSum2.add (StarSum2.add (StarSum2.add
    (StarSum2.add (StarSum2.add ?_ ?_) ?_) ?_) ?_) ?_) ?_) ?_
  · exact StarSum2.smul (-2) (StarSum2.base 0 0 0 0 btPermE)
  · exact StarSum2.smul 2 (StarSum2.base 0 0 0 0 σBt2)
  · exact StarSum2.smul (-2) (StarSum2.base 0 0 0 0 σBt3)
  · exact StarSum2.smul 2 (StarSum2.base 0 0 0 0 σBt4)
  · exact StarSum2.base 0 0 0 0 σD1
  · exact StarSum2.base 0 0 0 0 σD2
  · exact StarSum2.base 0 0 0 0 σD3
  · exact StarSum2.base 0 0 0 0 σD4


omit [I.Boundaryless] in
omit [SigmaCompactSpace M] in
theorem e0Field_cost (S : SolutionOn (I := I) (M := M) D) (t : Real) :
    StarSum2Cost (I := I) (Fin 3) S t 0 (e0Field (I := I) S t) 108 := by
  unfold e0Field
  convert StarSum2Cost.add (StarSum2Cost.add (StarSum2Cost.add (StarSum2Cost.add
    (StarSum2Cost.add (StarSum2Cost.add (StarSum2Cost.add
      (StarSum2Cost.smul (-2) (StarSum2Cost.base 0 0 0 0 btPermE))
      (StarSum2Cost.smul 2 (StarSum2Cost.base 0 0 0 0 σBt2)))
      (StarSum2Cost.smul (-2) (StarSum2Cost.base 0 0 0 0 σBt3)))
      (StarSum2Cost.smul 2 (StarSum2Cost.base 0 0 0 0 σBt4)))
      (StarSum2Cost.base 0 0 0 0 σD1))
      (StarSum2Cost.base 0 0 0 0 σD2))
      (StarSum2Cost.base 0 0 0 0 σD3))
      (StarSum2Cost.base 0 0 0 0 σD4) using 1
  all_goals try norm_num
  all_goals infer_instance

section ComponentIdentity

open DifferentialGeometry.Dim3Reaction


omit [Module.Finite ℝ E] in
omit [I.Boundaryless] in
omit [SigmaCompactSpace M] in
theorem rmComp_eq_rm
    [Module.Finite ℝ E]
    (S : SolutionOn (I := I) (M := M) D) (t : Real) {x : M}
    (hdim : Module.finrank Real (TangentSpace I x) = 3)
    (basis : Fin 3 → TangentSpace I x)
    (horth : ∀ i j : Fin 3,
      (S.base.metric t).inner x (basis i) (basis j) = if i = j then (1 : Real) else 0)
    (R : Fin 3 → Fin 3 → Real)
    (hR : ∀ i j : Fin 3, R i j = S.ricciAt t x (vec2 (I := I) (basis i) (basis j)))
    (htr : S.scalar t x = sc R)
    (n : Fin 4 → Fin 3) :
    nablaKRm04Field (I := I) S t 0 x (fun p => basis (n p))
      = rm R (n 0) (n 1) (n 2) (n 3) := by
  have : NeZero (Module.finrank Real E) :=
    ⟨by have h : Module.finrank Real E = 3 := hdim; omega⟩
  rw [nablaKRm04Field_zero,
    solution_rm04_kn_all (I := I) S t x hdim (fun p => basis (n p))]
  simp only [← hR, horth, htr, rm, sc, kd]

theorem ricTrace (R : Fin 3 → Fin 3 → Real) (a c : Fin 3) :
    ∑ b : Fin 3, rm R a b c b = - R a c := by
  fin_cases a <;> fin_cases c <;>
    simp only [Fin.sum_univ_three, rm, sc, kd, Fin.isValue, Fin.reduceFinMk, Fin.reduceEq,
      reduceIte] <;>
    ring

theorem driftPiece (R : Fin 3 → Fin 3 → Real) (a : Fin 3) (g : Fin 3 → Real) :
    (∑ e : Fin 3, ∑ f : Fin 3, rm R a e f e * g f) = - ∑ p : Fin 3, R a p * g p := by
  rw [Finset.sum_comm]
  have h : ∀ f : Fin 3, (∑ e : Fin 3, rm R a e f e * g f) = -(R a f * g f) := by
    intro f
    rw [← Finset.sum_mul, ricTrace, neg_mul]
  simp only [h, Finset.sum_neg_distrib]

section TermIdentities
variable {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
variable (S : SolutionOn (I := I) (M := M) D) (t : Real) {x : M}
variable (basis : Module.Basis Idx Real (TangentSpace I x))
variable (horth : ∀ i j : Idx,
  (S.family.metric t).inner x (basis i) (basis j) = if i = j then (1 : Real) else 0)
variable (m : Fin (4 + 0) → Idx)

include horth

omit [I.Boundaryless] in
omit [SigmaCompactSpace M] in
theorem btStar2
    :
    starBaseField (I := I) S t 0 0 0 0 σBt2 x (fun p => basis (m p))
      = ∑ e : Idx, ∑ f : Idx,
          nablaKRm04Field (I := I) S t 0 x (fun p => basis (![m 0, e, m 1, f] p))
            * nablaKRm04Field (I := I) S t 0 x (fun p => basis (![m 3, e, m 2, f] p)) := by
  classical
  rw [starBaseProd_eq (I := I) S t 0 0 0 basis horth σBt2 m, Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun f _ => ?_
  have hL : (fun p => metricTraceInput (I := I) (basis e) (basis e)
        (metricTraceInput (I := I) (basis f) (basis f) (fun p => basis (m p)))
        (σBt2 (Fin.castAdd (4 + 0) p))) = (fun p => basis (![m 0, e, m 1, f] p)) := by
    funext p
    fin_cases p <;>
      simp [σBt2, Equiv.ofBijective, Fin.castAdd, Fin.castLE, metricTraceInput_apply]
  have hR : (fun p => metricTraceInput (I := I) (basis e) (basis e)
        (metricTraceInput (I := I) (basis f) (basis f) (fun p => basis (m p)))
        (σBt2 (Fin.natAdd (4 + 0) p))) = (fun p => basis (![m 3, e, m 2, f] p)) := by
    funext p
    fin_cases p <;>
      simp [σBt2, Equiv.ofBijective, Fin.natAdd, metricTraceInput_apply]
  rw [hL, hR]

omit [I.Boundaryless] in
omit [SigmaCompactSpace M] in
theorem btStar3
    :
    starBaseField (I := I) S t 0 0 0 0 σBt3 x (fun p => basis (m p))
      = ∑ e : Idx, ∑ f : Idx,
          nablaKRm04Field (I := I) S t 0 x (fun p => basis (![m 0, e, m 2, f] p))
            * nablaKRm04Field (I := I) S t 0 x (fun p => basis (![m 1, e, m 3, f] p)) := by
  classical
  rw [starBaseProd_eq (I := I) S t 0 0 0 basis horth σBt3 m, Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun f _ => ?_
  have hL : (fun p => metricTraceInput (I := I) (basis e) (basis e)
        (metricTraceInput (I := I) (basis f) (basis f) (fun p => basis (m p)))
        (σBt3 (Fin.castAdd (4 + 0) p))) = (fun p => basis (![m 0, e, m 2, f] p)) := by
    funext p
    fin_cases p <;>
      simp [σBt3, Equiv.ofBijective, Fin.castAdd, Fin.castLE, metricTraceInput_apply]
  have hR : (fun p => metricTraceInput (I := I) (basis e) (basis e)
        (metricTraceInput (I := I) (basis f) (basis f) (fun p => basis (m p)))
        (σBt3 (Fin.natAdd (4 + 0) p))) = (fun p => basis (![m 1, e, m 3, f] p)) := by
    funext p
    fin_cases p <;>
      simp [σBt3, Equiv.ofBijective, Fin.natAdd, metricTraceInput_apply]
  rw [hL, hR]

omit [I.Boundaryless] in
omit [SigmaCompactSpace M] in
theorem btStar4
    :
    starBaseField (I := I) S t 0 0 0 0 σBt4 x (fun p => basis (m p))
      = ∑ e : Idx, ∑ f : Idx,
          nablaKRm04Field (I := I) S t 0 x (fun p => basis (![m 0, e, m 3, f] p))
            * nablaKRm04Field (I := I) S t 0 x (fun p => basis (![m 1, e, m 2, f] p)) := by
  classical
  rw [starBaseProd_eq (I := I) S t 0 0 0 basis horth σBt4 m, Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun f _ => ?_
  have hL : (fun p => metricTraceInput (I := I) (basis e) (basis e)
        (metricTraceInput (I := I) (basis f) (basis f) (fun p => basis (m p)))
        (σBt4 (Fin.castAdd (4 + 0) p))) = (fun p => basis (![m 0, e, m 3, f] p)) := by
    funext p
    fin_cases p <;>
      simp [σBt4, Equiv.ofBijective, Fin.castAdd, Fin.castLE, metricTraceInput_apply]
  have hR : (fun p => metricTraceInput (I := I) (basis e) (basis e)
        (metricTraceInput (I := I) (basis f) (basis f) (fun p => basis (m p)))
        (σBt4 (Fin.natAdd (4 + 0) p))) = (fun p => basis (![m 1, e, m 2, f] p)) := by
    funext p
    fin_cases p <;>
      simp [σBt4, Equiv.ofBijective, Fin.natAdd, metricTraceInput_apply]
  rw [hL, hR]

omit [I.Boundaryless] in
omit [SigmaCompactSpace M] in
theorem drStar1
    :
    starBaseField (I := I) S t 0 0 0 0 σD1 x (fun p => basis (m p))
      = ∑ e : Idx, ∑ f : Idx,
          nablaKRm04Field (I := I) S t 0 x (fun p => basis (![m 0, e, f, e] p))
            * nablaKRm04Field (I := I) S t 0 x (fun p => basis (![f, m 1, m 2, m 3] p)) := by
  classical
  rw [starBaseProd_eq (I := I) S t 0 0 0 basis horth σD1 m, Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun f _ => ?_
  have hL : (fun p => metricTraceInput (I := I) (basis e) (basis e)
        (metricTraceInput (I := I) (basis f) (basis f) (fun p => basis (m p)))
        (σD1 (Fin.castAdd (4 + 0) p))) = (fun p => basis (![m 0, e, f, e] p)) := by
    funext p
    fin_cases p <;>
      simp [σD1, Equiv.ofBijective, Fin.castAdd, Fin.castLE, metricTraceInput_apply]
  have hR : (fun p => metricTraceInput (I := I) (basis e) (basis e)
        (metricTraceInput (I := I) (basis f) (basis f) (fun p => basis (m p)))
        (σD1 (Fin.natAdd (4 + 0) p))) = (fun p => basis (![f, m 1, m 2, m 3] p)) := by
    funext p
    fin_cases p <;>
      simp [σD1, Equiv.ofBijective, Fin.natAdd, metricTraceInput_apply]
  rw [hL, hR]

omit [I.Boundaryless] in
omit [SigmaCompactSpace M] in
theorem drStar2
    :
    starBaseField (I := I) S t 0 0 0 0 σD2 x (fun p => basis (m p))
      = ∑ e : Idx, ∑ f : Idx,
          nablaKRm04Field (I := I) S t 0 x (fun p => basis (![m 1, e, f, e] p))
            * nablaKRm04Field (I := I) S t 0 x (fun p => basis (![m 0, f, m 2, m 3] p)) := by
  classical
  rw [starBaseProd_eq (I := I) S t 0 0 0 basis horth σD2 m, Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun f _ => ?_
  have hL : (fun p => metricTraceInput (I := I) (basis e) (basis e)
        (metricTraceInput (I := I) (basis f) (basis f) (fun p => basis (m p)))
        (σD2 (Fin.castAdd (4 + 0) p))) = (fun p => basis (![m 1, e, f, e] p)) := by
    funext p
    fin_cases p <;>
      simp [σD2, Equiv.ofBijective, Fin.castAdd, Fin.castLE, metricTraceInput_apply]
  have hR : (fun p => metricTraceInput (I := I) (basis e) (basis e)
        (metricTraceInput (I := I) (basis f) (basis f) (fun p => basis (m p)))
        (σD2 (Fin.natAdd (4 + 0) p))) = (fun p => basis (![m 0, f, m 2, m 3] p)) := by
    funext p
    fin_cases p <;>
      simp [σD2, Equiv.ofBijective, Fin.natAdd, metricTraceInput_apply]
  rw [hL, hR]

omit [I.Boundaryless] in
omit [SigmaCompactSpace M] in
theorem drStar3
    :
    starBaseField (I := I) S t 0 0 0 0 σD3 x (fun p => basis (m p))
      = ∑ e : Idx, ∑ f : Idx,
          nablaKRm04Field (I := I) S t 0 x (fun p => basis (![m 2, e, f, e] p))
            * nablaKRm04Field (I := I) S t 0 x (fun p => basis (![m 0, m 1, f, m 3] p)) := by
  classical
  rw [starBaseProd_eq (I := I) S t 0 0 0 basis horth σD3 m, Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun f _ => ?_
  have hL : (fun p => metricTraceInput (I := I) (basis e) (basis e)
        (metricTraceInput (I := I) (basis f) (basis f) (fun p => basis (m p)))
        (σD3 (Fin.castAdd (4 + 0) p))) = (fun p => basis (![m 2, e, f, e] p)) := by
    funext p
    fin_cases p <;>
      simp [σD3, Equiv.ofBijective, Fin.castAdd, Fin.castLE, metricTraceInput_apply]
  have hR : (fun p => metricTraceInput (I := I) (basis e) (basis e)
        (metricTraceInput (I := I) (basis f) (basis f) (fun p => basis (m p)))
        (σD3 (Fin.natAdd (4 + 0) p))) = (fun p => basis (![m 0, m 1, f, m 3] p)) := by
    funext p
    fin_cases p <;>
      simp [σD3, Equiv.ofBijective, Fin.natAdd, metricTraceInput_apply]
  rw [hL, hR]

omit [I.Boundaryless] in
omit [SigmaCompactSpace M] in
theorem drStar4
    :
    starBaseField (I := I) S t 0 0 0 0 σD4 x (fun p => basis (m p))
      = ∑ e : Idx, ∑ f : Idx,
          nablaKRm04Field (I := I) S t 0 x (fun p => basis (![m 3, e, f, e] p))
            * nablaKRm04Field (I := I) S t 0 x (fun p => basis (![m 0, m 1, m 2, f] p)) := by
  classical
  rw [starBaseProd_eq (I := I) S t 0 0 0 basis horth σD4 m, Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun f _ => ?_
  have hL : (fun p => metricTraceInput (I := I) (basis e) (basis e)
        (metricTraceInput (I := I) (basis f) (basis f) (fun p => basis (m p)))
        (σD4 (Fin.castAdd (4 + 0) p))) = (fun p => basis (![m 3, e, f, e] p)) := by
    funext p
    fin_cases p <;>
      simp [σD4, Equiv.ofBijective, Fin.castAdd, Fin.castLE, metricTraceInput_apply]
  have hR : (fun p => metricTraceInput (I := I) (basis e) (basis e)
        (metricTraceInput (I := I) (basis f) (basis f) (fun p => basis (m p)))
        (σD4 (Fin.natAdd (4 + 0) p))) = (fun p => basis (![m 0, m 1, m 2, f] p)) := by
    funext p
    fin_cases p <;>
      simp [σD4, Equiv.ofBijective, Fin.natAdd, metricTraceInput_apply]
  rw [hL, hR]

end TermIdentities


omit [Module.Finite ℝ E] in
omit [I.Boundaryless] in
omit [SigmaCompactSpace M] in
theorem e0Field_comp
    [Module.Finite ℝ E]
    (S : SolutionOn (I := I) (M := M) D) (t : Real) {x : M}
    (hdim : Module.finrank Real (TangentSpace I x) = 3)
    (basis : Module.Basis (Fin 3) Real (TangentSpace I x))
    (horth : ∀ i j : Fin 3,
      (S.base.metric t).inner x (basis i) (basis j) = if i = j then (1 : Real) else 0)
    (R : Fin 3 → Fin 3 → Real)
    (hR : ∀ i j : Fin 3, R i j = S.ricciAt t x (vec2 (I := I) (basis i) (basis j)))
    (htr : S.scalar t x = sc R)
    (n : Fin 4 → Fin 3) :
    e0Field (I := I) S t x (fun p => basis (n p))
      = -2 * (Bt R (n 0) (n 1) (n 2) (n 3) - Bt R (n 0) (n 1) (n 3) (n 2)
            + Bt R (n 0) (n 2) (n 1) (n 3) - Bt R (n 0) (n 3) (n 1) (n 2))
        - drift R (n 0) (n 1) (n 2) (n 3) := by
  classical
  have hev : e0Field (I := I) S t x (fun p => basis (n p))
      = -2 * starBaseField (I := I) S t 0 0 0 0 btPermE x (fun p => basis (n p))
        + 2 * starBaseField (I := I) S t 0 0 0 0 σBt2 x (fun p => basis (n p))
        + -2 * starBaseField (I := I) S t 0 0 0 0 σBt3 x (fun p => basis (n p))
        + 2 * starBaseField (I := I) S t 0 0 0 0 σBt4 x (fun p => basis (n p))
        + starBaseField (I := I) S t 0 0 0 0 σD1 x (fun p => basis (n p))
        + starBaseField (I := I) S t 0 0 0 0 σD2 x (fun p => basis (n p))
        + starBaseField (I := I) S t 0 0 0 0 σD3 x (fun p => basis (n p))
        + starBaseField (I := I) S t 0 0 0 0 σD4 x (fun p => basis (n p)) := rfl
  rw [hev, btStar_eq (I := I) S t basis horth n, btStar2 (I := I) S t basis horth n,
    btStar3 (I := I) S t basis horth n, btStar4 (I := I) S t basis horth n,
    drStar1 (I := I) S t basis horth n, drStar2 (I := I) S t basis horth n,
    drStar3 (I := I) S t basis horth n, drStar4 (I := I) S t basis horth n]
  simp only [rmComp_eq_rm (I := I) S t hdim basis horth R hR htr,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.cons_val_three]
  rw [driftPiece R (n 0) (fun f => rm R f (n 1) (n 2) (n 3)),
    driftPiece R (n 1) (fun f => rm R (n 0) f (n 2) (n 3)),
    driftPiece R (n 2) (fun f => rm R (n 0) (n 1) f (n 3)),
    driftPiece R (n 3) (fun f => rm R (n 0) (n 1) (n 2) f)]
  simp only [Bt, drift, Finset.sum_add_distrib]
  ring

end ComponentIdentity

open DifferentialGeometry.Dim3Reaction in
omit [Module.Finite ℝ E] in
omit [I.Boundaryless] in
omit [SigmaCompactSpace M] in
theorem residualStarSum_zero
    [Module.Finite ℝ E]
    (S : SolutionOn (I := I) (M := M) D)
    (t : RealTimeInterval.RegularTime D)
    (hdim : ∀ x : M, Module.finrank Real (TangentSpace I x) = 3)
    (hbase : ∀ (x : M) (basis : Module.Basis (Fin 3) Real (TangentSpace I x))
        (_horth : ∀ i j : Fin 3,
          (S.base.metric (t : Real)).inner x (basis i) (basis j) = if i = j then (1 : Real) else 0)
        (I0 : Fin 4 → Fin 3),
        HasDerivWithinAt
          (fun r : Real => S.base.rm04 r x (fun p => basis (I0 p)))
          (tensor0SComponent (I := I)
              (metricTrace0S2TensorInBasis (I := I) basis (identityInvMetric (Idx := Fin 3))
                (nablaKRm04Field (I := I) S (t : Real) 2 x)) (fun i => basis i) I0
            + (-2 * (Bt (fun i j => S.ricciAt (t : Real) x (vec2 (I := I) (basis i) (basis j)))
                      (I0 0) (I0 1) (I0 2) (I0 3)
                    - Bt (fun i j => S.ricciAt (t : Real) x (vec2 (I := I) (basis i) (basis j)))
                      (I0 0) (I0 1) (I0 3) (I0 2)
                    + Bt (fun i j => S.ricciAt (t : Real) x (vec2 (I := I) (basis i) (basis j)))
                      (I0 0) (I0 2) (I0 1) (I0 3)
                    - Bt (fun i j => S.ricciAt (t : Real) x (vec2 (I := I) (basis i) (basis j)))
                      (I0 0) (I0 3) (I0 1) (I0 2))
                - drift (fun i j => S.ricciAt (t : Real) x (vec2 (I := I) (basis i) (basis j)))
                      (I0 0) (I0 1) (I0 2) (I0 3)))
          D.carrier (t : Real)) :
    ∃ T : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        (n := (∞ : WithTop ℕ∞)) (4 + 0),
      StarSum2 (I := I) S (t : Real) 0 T ∧
      ∀ (x : M) (basis : Module.Basis (Fin 3) Real (TangentSpace I x))
        (_horth : ∀ i j : Fin 3,
          (S.base.metric (t : Real)).inner x (basis i) (basis j) = if i = j then (1 : Real) else 0)
        (I0 : Fin (4 + 0) → Fin 3),
        HasDerivWithinAt
          (fun r : Real =>
            tensor0SComponent (I := I) (nablaKRm04Field (I := I) S r 0 x)
              (fun i => basis i) I0)
          (tensor0SComponent (I := I)
            (metricTrace0S2TensorInBasis (I := I) basis (identityInvMetric (Idx := Fin 3))
                (nablaKRm04Field (I := I) S (t : Real) (0 + 2) x)
              + (e0Field (I := I) S (t : Real)) x)
            (fun i => basis i) I0)
          D.carrier (t : Real) := by
  refine ⟨e0Field (I := I) S (t : Real), e0Field_mem (I := I) S (t : Real), ?_⟩
  intro x basis horth I0
  have : NeZero (Module.finrank Real E) :=
    ⟨by have h : Module.finrank Real E = 3 := hdim x; omega⟩
  have htr : S.scalar (t : Real) x
      = sc (fun i j => S.ricciAt (t : Real) x (vec2 (I := I) (basis i) (basis j))) := by
    rw [scalar_eq_trace_ortho (I := I) S (t : Real) x horth]
    simp only [sc]
  have hlhs : (fun r : Real => tensor0SComponent (I := I) (nablaKRm04Field (I := I) S r 0 x)
        (fun i => basis i) I0)
      = (fun r : Real => S.base.rm04 r x (fun p => basis (I0 p))) := rfl
  have hval : tensor0SComponent (I := I)
        (metricTrace0S2TensorInBasis (I := I) basis (identityInvMetric (Idx := Fin 3))
            (nablaKRm04Field (I := I) S (t : Real) (0 + 2) x) + (e0Field (I := I) S (t : Real)) x)
        (fun i => basis i) I0
      = tensor0SComponent (I := I)
          (metricTrace0S2TensorInBasis (I := I) basis (identityInvMetric (Idx := Fin 3))
            (nablaKRm04Field (I := I) S (t : Real) 2 x)) (fun i => basis i) I0
        + e0Field (I := I) S (t : Real) x (fun p => basis (I0 p)) := rfl
  rw [hlhs, hval, e0Field_comp (I := I) S (t : Real) (hdim x) basis horth
    (fun i j => S.ricciAt (t : Real) x (vec2 (I := I) (basis i) (basis j))) (fun i j => rfl) htr I0]
  exact hbase x basis horth I0

end DifferentialGeometry.PDE.RicciFlow
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Evolution/Curvature/Derivatives/StarSum/Binary.lean ======
