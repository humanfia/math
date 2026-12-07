-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Connection/MetricTrace/Relowering.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Uniqueness/Forward/Algebra/Relowering.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Uniqueness/Forward/Criterion.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Uniqueness/Forward/Algebra/TensorLifts.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Uniqueness/Forward/Algebra/TensorDecomposition.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Metric.TensorInner.Tensor0S.Algebra.Relowering
import Submission.DG.Geometry.Connection.TensorNabla.Tensor0S.Relowering
import Submission.DG.Geometry.Flow.RicciFlow.Uniqueness.Forward.Curvature.AlgebraicBridge
import Submission.DG.Geometry.Connection.TensorNabla.Naturality.SlotPermutation
import Submission.DG.Geometry.Connection.TensorNabla.Tensor0S.Algebra.ContractionLeibniz
import Submission.DG.Geometry.Flow.RicciFlow.Uniqueness.Forward.Energy.Vanishing
import Submission.DG.Geometry.Flow.RicciFlow.Evolution.Connection.TailRegularity
import Submission.DG.Geometry.Flow.RicciFlow.Extension.Regularity
import Submission.DG.Geometry.Metric.TensorInner.Tensor0S.Algebra.IndexRaising

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Connection/MetricTrace/Relowering.lean ======
section


noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow

open Bundle DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Integral.Connection
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor.RSTensor
open DifferentialGeometry.TensorMetric (reLower reLower_eval traceField_eq_sum)
open scoped Manifold ContDiff BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

variable [SigmaCompactSpace M] [T2Space M] [I.Boundaryless]

private theorem sum_comm4 {Idx : Type*} [Fintype Idx] (F : Idx -> Idx -> Idx -> Idx -> Real) :
    (∑ a : Idx, ∑ b : Idx, ∑ i : Idx, ∑ j : Idx, F a b i j) =
      ∑ i : Idx, ∑ j : Idx, ∑ a : Idx, ∑ b : Idx, F a b i j := by
  classical
  calc (∑ a : Idx, ∑ b : Idx, ∑ i : Idx, ∑ j : Idx, F a b i j)
      = ∑ a : Idx, ∑ i : Idx, ∑ b : Idx, ∑ j : Idx, F a b i j :=
        Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ i : Idx, ∑ a : Idx, ∑ b : Idx, ∑ j : Idx, F a b i j := Finset.sum_comm
    _ = ∑ i : Idx, ∑ a : Idx, ∑ j : Idx, ∑ b : Idx, F a b i j :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ i : Idx, ∑ j : Idx, ∑ a : Idx, ∑ b : Idx, F a b i j :=
        Finset.sum_congr rfl fun i _ => Finset.sum_comm

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [SigmaCompactSpace M] [T2Space M] [I.Boundaryless] in
private theorem traceInput_last {k : ℕ} {x : M} (a b : TangentSpace I x)
    (tail : Fin (k + 1) -> TangentSpace I x) :
    metricTraceInput (I := I) a b tail (Fin.last (k + 2)) = tail (Fin.last k) := by
  have hv : ((Fin.last (k + 2) : Fin (k + 1 + 2)) : ℕ) = k + 2 := rfl
  rw [metricTraceInput_apply]
  simp only [hv]
  rw [dite_eq_right (by omega : ¬(k + 2 = 0)), dite_eq_right (by omega : ¬(k + 2 = 1))]
  exact congrArg tail (Fin.ext (by simp))

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [SigmaCompactSpace M] [T2Space M] [I.Boundaryless] in
private theorem traceInput_update_last {k : ℕ} {x : M} (a b : TangentSpace I x)
    (tail : Fin (k + 1) -> TangentSpace I x) (v : TangentSpace I x) :
    Function.update (metricTraceInput (I := I) a b tail) (Fin.last (k + 2)) v =
      metricTraceInput (I := I) a b (Function.update tail (Fin.last k) v) := by
  classical
  funext p
  have hp : (p : ℕ) < k + 1 + 2 := p.isLt
  by_cases hlast : p = Fin.last (k + 2)
  · subst hlast
    rw [Function.update_self, traceInput_last, Function.update_self]
  · have hpv : (p : ℕ) ≠ k + 2 := fun hc => hlast (Fin.ext (by rw [hc]; rfl))
    rw [Function.update_of_ne hlast, metricTraceInput_apply, metricTraceInput_apply]
    split_ifs with h0 h1
    · rfl
    · rfl
    · have hne : (⟨(p : ℕ) - 2, by omega⟩ : Fin (k + 1)) ≠ Fin.last k := by
        intro hc
        have hval : (p : ℕ) - 2 = k := congrArg Fin.val hc
        omega
      exact (Function.update_of_ne hne v tail).symm

omit [SigmaCompactSpace M] [T2Space M] [I.Boundaryless] in
theorem trace_reLower (g₁ g₂ : SmoothRiemannianMetric I M) {k : ℕ}
    (A : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) (k + 2 + 1)) :
    metricTraceFirstTwoField (I := I) (M := M) (s := k + 1) g₂ (reLower (I := I) g₁ g₂ A) =
      reLower (I := I) g₁ g₂
        (metricTraceFirstTwoField (I := I) (M := M) (s := k + 1) g₂ A) := by
  classical
  refine DFunLike.ext _ _ fun x => ?_
  apply tensor0SSpace_ext (I := I) (k + 1) x
  intro tail
  change Tensor0SSpace.eval
      (metricTraceFirstTwoField (I := I) (M := M) (s := k + 1) g₂
        (reLower (I := I) g₁ g₂ A) x) tail =
    Tensor0SSpace.eval
      (reLower (I := I) g₁ g₂
        (metricTraceFirstTwoField (I := I) (M := M) (s := k + 1) g₂ A) x) tail
  set basis : Module.Basis (Fin (Module.finrank Real (TangentSpace I x))) Real
      (TangentSpace I x) := Module.finBasis Real (TangentSpace I x) with hbasis
  set gInv := basisInvMetric (I := I) g₂ x basis with hgInv
  have hinv : MetricInverseInBasis (I := I) (M := M) g₂ x basis gInv :=
    basisInvMetric_isInverse (I := I) g₂ x basis
  with_unfolding_all
    rw [traceField_eq_sum (I := I) g₂ (reLower (I := I) g₁ g₂ A) basis gInv hinv tail,
      reLower_eval (I := I) g₁ g₂
        (metricTraceFirstTwoField (I := I) (M := M) (s := k + 1) g₂ A) basis gInv hinv tail]
  have hL : ∀ a b : Fin (Module.finrank Real (TangentSpace I x)),
      gInv a b * Tensor0SSpace.eval ((reLower (I := I) g₁ g₂ A) x)
          (metricTraceInput (I := I) (basis a) (basis b) tail) =
        ∑ i, ∑ j, gInv a b * gInv i j *
          (Tensor0SSpace.eval (A x) (metricTraceInput (I := I) (basis a) (basis b)
              (Function.update tail (Fin.last k) (basis i))) *
            g₁.inner x (basis j) (tail (Fin.last k))) := by
    intro a b
    rw [reLower_eval (I := I) g₁ g₂ A basis gInv hinv
      (metricTraceInput (I := I) (basis a) (basis b) tail), Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [traceInput_update_last, traceInput_last]
    ring
  have hR : ∀ i j : Fin (Module.finrank Real (TangentSpace I x)),
      gInv i j * (Tensor0SSpace.eval
          ((metricTraceFirstTwoField (I := I) (M := M) (s := k + 1) g₂ A) x)
            (Function.update tail (Fin.last k) (basis i)) *
          g₁.inner x (basis j) (tail (Fin.last k))) =
        ∑ a, ∑ b, gInv a b * gInv i j *
          (Tensor0SSpace.eval (A x) (metricTraceInput (I := I) (basis a) (basis b)
              (Function.update tail (Fin.last k) (basis i))) *
            g₁.inner x (basis j) (tail (Fin.last k))) := by
    intro i j
    rw [traceField_eq_sum (I := I) g₂ A basis gInv hinv
      (Function.update tail (Fin.last k) (basis i)), Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    ring
  simp only [hL, hR]
  exact sum_comm4 _


end DifferentialGeometry.PDE.RicciFlow
end
end
-- ====== end DifferentialGeometry/Geometry/Connection/MetricTrace/Relowering.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Uniqueness/Forward/Algebra/Relowering.lean ======
section


set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow

open DifferentialGeometry.TensorMetric (reLower reLower_apply reLowerPair sharpFlat)

open Bundle DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Integral.Connection
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor.RSTensor
open scoped Manifold ContDiff BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

variable [SigmaCompactSpace M] [T2Space M] [I.Boundaryless]

section ReLower

omit [SigmaCompactSpace M] in
theorem reLower_rm04 (g₁ g₂ : SmoothRiemannianMetric I M)
    (Rm2 : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 4)
    (x : M) (hRm : Rm2 x = metricRm04At (I := I) g₂ x)
    (X Y Z W : TangentSpace I x) :
    Tensor0SSpace.eval (reLower (I := I) g₁ g₂ Rm2 x)
        (vec4 (I := I) X Y Z W) =
      g₁.inner x (riemannOp (metricCov (I := I) g₂) x X Y Z) W := by
  classical
  have hlast : (vec4 (I := I) X Y Z W) (Fin.last 3) = W := by
    simp [vec4]
  have hupd : Function.update (vec4 (I := I) X Y Z W) (Fin.last 3)
      (sharpFlat (I := I) g₁ g₂ x W) =
      vec4 (I := I) X Y Z (sharpFlat (I := I) g₁ g₂ x W) := by
    funext i
    fin_cases i <;> simp [vec4, Function.update]
  rw [reLower_apply (I := I) g₁ g₂ Rm2 x, hlast, hupd, hRm]
  exact mixLow_eq_rm04 (I := I) g₁ g₂ x X Y Z W

end ReLower

section Defect

omit [SigmaCompactSpace M] [T2Space M] [I.Boundaryless] in
private theorem metricCov_one (g : SmoothRiemannianMetric I M) :
    CovariantDerivative.ContMDiffCovariantDerivativeLocally
      (I := I) (E := E) (M := M) (metricCov (I := I) g) (1 : WithTop ℕ∞) := by
  simpa [metricCov] using
    (DifferentialGeometry.Geometry.Connection.leviCivitaConnectionOfMetric_contMDiffCovariantDerivativeLocally_one
      (I := I) (M := M) g)

end Defect

section Payoff

def reLowerOp (g₁ g₂ : SmoothRiemannianMetric I M) :
    ∀ k : ℕ, Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        (n := (∞ : WithTop ℕ∞)) k ->
      Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        (n := (∞ : WithTop ℕ∞)) k
  | 0 => id
  | (_ + 1) => fun T => reLower (I := I) g₁ g₂ T

omit [SigmaCompactSpace M] [T2Space M] [I.Boundaryless] in
@[simp] theorem reLowerOp_succ (g₁ g₂ : SmoothRiemannianMetric I M) {k : ℕ}
    (T : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) (k + 1)) :
    reLowerOp (I := I) g₁ g₂ (k + 1) T = reLower (I := I) g₁ g₂ T := rfl

omit [I.Boundaryless] [SigmaCompactSpace M] in
theorem lapCommFlux_reLower (g₁ g₂ : SmoothRiemannianMetric I M) {k : ℕ}
    (T : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) (k + 1)) :
    lapCommFlux (I := I) g₂ (reLowerOp (I := I) g₁ g₂) T =
      reLowerPair (I := I) g₂ T
        (metricNabla0S (I := I) g₂ (metricTensorField (I := I) g₁)) := by
  rw [lapCommFlux, reLowerOp_succ, reLowerOp_succ, nabla_reLower]
  abel

omit [I.Boundaryless] [SigmaCompactSpace M] in
theorem lapComm_reLower (g₁ g₂ : SmoothRiemannianMetric I M) {k : ℕ}
    (T : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) (k + 1)) :
    roughLap0SField (I := I) g₂ (reLower (I := I) g₁ g₂ T) -
        reLower (I := I) g₁ g₂ (roughLap0SField (I := I) g₂ T) =
      covDiv0SField (I := I) g₂
          (reLowerPair (I := I) g₂ T
            (metricNabla0S (I := I) g₂ (metricTensorField (I := I) g₁))) +
        lapCommRem (I := I) g₂ (reLowerOp (I := I) g₁ g₂) T := by
  have h := lapComm_eq_div_flux (I := I) g₂ (reLowerOp (I := I) g₁ g₂) T
  rw [lapCommFlux_reLower (I := I) g₁ g₂ T] at h
  simpa using h

omit [I.Boundaryless] [SigmaCompactSpace M] in
theorem lapCommRem_reLower (g₁ g₂ : SmoothRiemannianMetric I M) {k : ℕ}
    (T : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) (k + 1)) :
    lapCommRem (I := I) g₂ (reLowerOp (I := I) g₁ g₂) T =
      metricTraceFirstTwoField (I := I) (M := M) (s := k + 1) g₂
        (reLowerPair (I := I) g₂ (metricNabla0S (I := I) g₂ T)
          (metricNabla0S (I := I) g₂ (metricTensorField (I := I) g₁))) := by
  rw [lapCommRem, reLowerOp_succ, reLowerOp_succ, covDiv0SField, covDiv0SField,
    nabla_reLower, metricTraceFirstTwoField_add, trace_reLower]
  abel

omit [I.Boundaryless] [SigmaCompactSpace M] in
theorem lapComm_reLower_eq (g₁ g₂ : SmoothRiemannianMetric I M) {k : ℕ}
    (T : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) (k + 1)) :
    roughLap0SField (I := I) g₂ (reLower (I := I) g₁ g₂ T) -
        reLower (I := I) g₁ g₂ (roughLap0SField (I := I) g₂ T) =
      covDiv0SField (I := I) g₂
          (reLowerPair (I := I) g₂ T
            (metricNabla0S (I := I) g₂ (metricTensorField (I := I) g₁))) +
        metricTraceFirstTwoField (I := I) (M := M) (s := k + 1) g₂
          (reLowerPair (I := I) g₂ (metricNabla0S (I := I) g₂ T)
            (metricNabla0S (I := I) g₂ (metricTensorField (I := I) g₁))) := by
  rw [lapComm_reLower (I := I) g₁ g₂ T, lapCommRem_reLower (I := I) g₁ g₂ T]

omit [I.Boundaryless] [SigmaCompactSpace M] in
theorem lapComm_reLower_flux (g₁ g₂ : SmoothRiemannianMetric I M) {k : ℕ}
    (T : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) (k + 1)) :
    roughLap0SField (I := I) g₂ (reLower (I := I) g₁ g₂ T) -
        reLower (I := I) g₁ g₂ (roughLap0SField (I := I) g₂ T) =
      covDiv0SField (I := I) g₂
          (reLowerPair (I := I) g₂ T
            (-lapDiffFlux (I := I) g₁ g₂ (metricTensorField (I := I) g₁))) +
        metricTraceFirstTwoField (I := I) (M := M) (s := k + 1) g₂
          (reLowerPair (I := I) g₂ (metricNabla0S (I := I) g₂ T)
            (-lapDiffFlux (I := I) g₁ g₂ (metricTensorField (I := I) g₁))) := by
  rw [lapComm_reLower_eq (I := I) g₁ g₂ T, nabla2_metric1 (I := I) g₁ g₂]

end Payoff

end DifferentialGeometry.PDE.RicciFlow

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Uniqueness/Forward/Algebra/Relowering.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Uniqueness/Forward/Criterion.lean ======
section


set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow

open DifferentialGeometry.TensorMetric
  (metricDiffAt)

open Bundle Manifold MeasureTheory Set DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff BigOperators

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Curvature

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace Real E]
variable [FiniteDimensional Real E]
variable [NeZero (Module.finrank Real E)]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

variable [T2Space M]
variable [CompactSpace M] [I.Boundaryless]

section ChartFrame

variable (I) in
def chartFrame (x₀ : M) : Fin (Module.finrank Real E) → (y : M) → TangentSpace I y :=
  (trivializationAt E (TangentSpace I) x₀).localFrame (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E)

variable (I) in
omit [NeZero (Module.finrank ℝ E)] [T2Space M] [CompactSpace M] [I.Boundaryless] in
theorem chartFrame_isFrame (x₀ : M) :
    IsLocalFrameOn I E 1 (chartFrame I x₀) (trivializationAt E (TangentSpace I) x₀).baseSet :=
  (trivializationAt E (TangentSpace I) x₀).isLocalFrameOn_localFrame_baseSet I 1
    (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E)

variable (I) in
omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [T2Space M] [CompactSpace M] [I.Boundaryless] in
theorem chartFrame_mem (x₀ : M) :
    x₀ ∈ (trivializationAt E (TangentSpace I) x₀).baseSet :=
  FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) x₀

end ChartFrame

section Speeds

def connSpeed (g₁ g₂ : Real → SmoothRiemannianMetric I M)
    (Avec : Real → (y : M) →
      TangentSpace I y →L[Real] TangentSpace I y →L[Real] TangentSpace I y) :
    Real → (x : M) → Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 3 x :=
  fun t x => connectionDifferenceDot (I := I) g₁ g₂ (Avec t) t x

def rmSpeed (g₁ g₂ : Real → SmoothRiemannianMetric I M)
    (Svec : Real → (y : M) →
      TangentSpace I y →L[Real] TangentSpace I y →L[Real] TangentSpace I y →L[Real]
        TangentSpace I y) :
    Real → (x : M) → Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 4 x :=
  fun t x => rmDiffDot (I := I) g₁ g₂ (Svec t) t x

omit [NeZero (Module.finrank ℝ E)] [T2Space M] [CompactSpace M] [I.Boundaryless] in
theorem connSpeed_hasDerivAt (g₁ g₂ : Real → SmoothRiemannianMetric I M)
    (Avec : Real → (y : M) →
      TangentSpace I y →L[Real] TangentSpace I y →L[Real] TangentSpace I y)
    {t : Real} {x : M}
    (hPDE₁ : ∀ X Y : TangentSpace I x,
      HasDerivAt (fun r : Real => (g₁ r).inner x X Y)
        ((-2 : Real) * metricRicciAt (I := I) (g₁ t) x
          (fun i : Fin 2 => if i = 0 then X else Y)) t)
    (hgamma : ∀ i j k : Fin (Module.finrank Real E),
      HasDerivAt
        (fun r : Real =>
          DifferentialGeometry.Tensor.Coordinates.christoffelSymbolInFrame
              (metricCov (I := I) (g₁ r)) (chartFrame I x) (chartFrame_isFrame I x) x i j k -
            DifferentialGeometry.Tensor.Coordinates.christoffelSymbolInFrame
              (metricCov (I := I) (g₂ r)) (chartFrame I x) (chartFrame_isFrame I x) x i j k)
        ((chartFrame_isFrame I x).coeff k x
          ((Avec t x (chartFrame I x j x)) (chartFrame I x i x))) t)
    (v : Fin 3 → TangentSpace I x) :
    HasDerivAt (fun r : Real => connectionDifferenceLowAt (I := I) (g₁ r) (g₂ r) x v)
      (connSpeed (I := I) g₁ g₂ Avec t x v) t :=
  connectionDifferenceLow_hasDerivAt_frame (I := I) g₁ g₂ (chartFrame I x) (chartFrame_isFrame I x)
    (trivializationAt E (TangentSpace I) x).open_baseSet (chartFrame_mem I x) (Avec t)
    hPDE₁ hgamma v

omit [NeZero (Module.finrank ℝ E)] in
omit [CompactSpace M] in
theorem rmSpeed_hasDerivAt (g₁ g₂ : Real → SmoothRiemannianMetric I M)
    (Svec : Real → (y : M) →
      TangentSpace I y →L[Real] TangentSpace I y →L[Real] TangentSpace I y →L[Real]
        TangentSpace I y)
    {t : Real} {x : M}
    (hPDE₁ : ∀ X Y : TangentSpace I x,
      HasDerivAt (fun r : Real => (g₁ r).inner x X Y)
        ((-2 : Real) * metricRicciAt (I := I) (g₁ t) x
          (fun i : Fin 2 => if i = 0 then X else Y)) t)
    (hrm : ∀ X Y Z : TangentSpace I x,
      HasDerivAt (fun r : Real => ((rmDiffVec (I := I) (g₁ r) (g₂ r) x X) Y) Z)
        (((Svec t x X) Y) Z) t)
    (v : Fin 4 → TangentSpace I x) :
    HasDerivAt (fun r : Real => rmDiffLowAt (I := I) (g₁ r) (g₂ r) x v)
      (rmSpeed (I := I) g₁ g₂ Svec t x v) t :=
  rmDiffLow_hasDerivAt (I := I) g₁ g₂ (Svec t) hPDE₁ hrm v

end Speeds

section PDEUpgrade

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] in
theorem pde_hasDerivAt (g : Real → SmoothRiemannianMetric I M) {a b : Real}
    (hpde : ∀ t ∈ Ico a b, ∀ x : M, ∀ v w : TangentSpace I x,
      HasDerivWithinAt (fun s : Real => (g s).inner x v w)
        ((-2 : Real) * DifferentialGeometry.Geometry.Curvature.ricciTensor (I := I) (g t) x v w) (Ici a) t)
    {t : Real} (ht : t ∈ Ioo a b) (x : M) (X Y : TangentSpace I x) :
    HasDerivAt (fun r : Real => (g r).inner x X Y)
      ((-2 : Real) * metricRicciAt (I := I) (g t) x
        (fun i : Fin 2 => if i = 0 then X else Y)) t := by
  have hbridge : metricRicciAt (I := I) (g t) x (fun i : Fin 2 => if i = 0 then X else Y) =
      DifferentialGeometry.Geometry.Curvature.ricciTensor (I := I) (g t) x X Y :=
    metricRicciAt_apply_eq_ricciTensor (I := I) (g t) x X Y
  rw [hbridge]
  exact (hpde t ⟨ht.1.le, ht.2⟩ x X Y).hasDerivAt (Ici_mem_nhds ht.1)

end PDEUpgrade

section Inputs

structure ForwardUniqueSlab (g₁ g₂ : Real → SmoothRiemannianMetric I M)
    (Adot : Real → (x : M) → Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 3 x)
    (Sfield : Real → Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 4)
    (Uflux : Real → Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 5)
    (rem : Real → (x : M) → Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 4 x)
    (a c C_A C_R C_Ric C_V C_U C_rem : Real) : Prop where

  fluxLe : ∀ t ∈ Ioo a c, ∀ x, normSq0S (I := I) (g₁ t) x 5 (Uflux t x) ≤
    C_U * forwardUniqueDensity (I := I) g₁ g₂ t x

  remLe : ∀ t ∈ Ioo a c, ∀ x, normSq0S (I := I) (g₁ t) x 4 (rem t x) ≤
    C_rem * forwardUniqueDensity (I := I) g₁ g₂ t x

  reactLe : ∀ t ∈ Ioo a c, ∀ x,
    movingReact0S (I := I) (g₁ t) x 2 (metricRicciAt (I := I) (g₁ t) x)
        (metricDiffAt (I := I) (g₁ t) (g₂ t) x) +
      movingReact0S (I := I) (g₁ t) x 3 (metricRicciAt (I := I) (g₁ t) x)
        (connectionDifferenceLowAt (I := I) (g₁ t) (g₂ t) x) +
      movingReact0S (I := I) (g₁ t) x 4 (metricRicciAt (I := I) (g₁ t) x)
        (rmDiffLowAt (I := I) (g₁ t) (g₂ t) x) ≤
    C_R * forwardUniqueDensity (I := I) g₁ g₂ t x

  ricciLe : ∀ t ∈ Ioo a c, ∀ x, normSq0S (I := I) (g₁ t) x 2
      (metricRicciAt (I := I) (g₁ t) x - metricRicciAt (I := I) (g₂ t) x) ≤
    C_Ric * forwardUniqueDensity (I := I) g₁ g₂ t x

  adotLe : ∀ t ∈ Ioo a c, ∀ x, normSq0S (I := I) (g₁ t) x 3 (Adot t x) ≤
    C_A * (forwardUniqueDensity (I := I) g₁ g₂ t x +
      normSq0S (I := I) (g₁ t) x 5 (metricNabla0S (I := I) (g₁ t) (Sfield t) x))

  volLe : ∀ t ∈ Ioo a c, ∀ x, (1 / 2 : Real) * traceTimeDerivMetric (I := I) g₁ t x ≤ C_V

structure ForwardUniquenessAssumptions (g₁ g₂ : Real → SmoothRiemannianMetric I M)
    (Avec : Real → (y : M) →
      TangentSpace I y →L[Real] TangentSpace I y →L[Real] TangentSpace I y)
    (Svec : Real → (y : M) →
      TangentSpace I y →L[Real] TangentSpace I y →L[Real] TangentSpace I y →L[Real]
        TangentSpace I y)
    (Sfield : Real → Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 4)
    (Uflux : Real → Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 5)
    (rem : Real → (x : M) → Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 4 x)
    (a b : Real) : Prop where

  gamma : ∀ t ∈ Ioo a b, ∀ x : M, ∀ i j k : Fin (Module.finrank Real E),
    HasDerivAt
      (fun r : Real =>
        DifferentialGeometry.Tensor.Coordinates.christoffelSymbolInFrame
            (metricCov (I := I) (g₁ r)) (chartFrame I x) (chartFrame_isFrame I x) x i j k -
          DifferentialGeometry.Tensor.Coordinates.christoffelSymbolInFrame
            (metricCov (I := I) (g₂ r)) (chartFrame I x) (chartFrame_isFrame I x) x i j k)
      ((chartFrame_isFrame I x).coeff k x
        ((Avec t x (chartFrame I x j x)) (chartFrame I x i x))) t

  rm : ∀ t ∈ Ioo a b, ∀ (x : M) (X Y Z : TangentSpace I x),
    HasDerivAt (fun r : Real => ((rmDiffVec (I := I) (g₁ r) (g₂ r) x X) Y) Z)
      (((Svec t x X) Y) Z) t

  car : ∀ t ∈ Ioo a b, ∀ x, Sfield t x = rmDiffLowAt (I := I) (g₁ t) (g₂ t) x

  sdec : ∀ t ∈ Ioo a b, ∀ x, rmSpeed (I := I) g₁ g₂ Svec t x =
    roughLap0SField (I := I) (g₁ t) (Sfield t) x +
      covDiv0SField (I := I) (g₁ t) (Uflux t) x + rem t x

  bounds : ∀ c ∈ Ioo a b, ∃ C_A C_R C_Ric C_V C_U C_rem : Real,
    ForwardUniqueSlab (I := I) g₁ g₂ (connSpeed (I := I) g₁ g₂ Avec) Sfield Uflux rem
      a c C_A C_R C_Ric C_V C_U C_rem

  dens : ContMDiffOn (𝓘(Real, Real).prod I) 𝓘(Real, Real) ∞
    (fun p : Real × M => forwardUniqueDensity (I := I) g₁ g₂ p.1 p.2)
    (Ioo a b ×ˢ (univ : Set M))

  energyCont : ContinuousOn (forwardUniqueEnergy (I := I) (M := M) g₁ g₂) (Ico a b)

  densInt : ∀ t ∈ Ico a b, Integrable (fun x => forwardUniqueDensity (I := I) g₁ g₂ t x)
    (riemannianMeasureFamily (I := I) (M := M) g₁ t)

  densCont : ∀ t ∈ Ico a b, Continuous (fun x => forwardUniqueDensity (I := I) g₁ g₂ t x)

  restInt : ∀ t ∈ Ioo a b, Integrable
    (fun x => rateRest (I := I) g₁ g₂ (connSpeed (I := I) g₁ g₂ Avec) t x)
    (riemannianMeasureFamily (I := I) (M := M) g₁ t)

  pairInt : ∀ t ∈ Ioo a b, Integrable
    (fun x => 2 * inner0S (I := I) (g₁ t) x 4 (rmSpeed (I := I) g₁ g₂ Svec t x)
      (rmDiffLowAt (I := I) (g₁ t) (g₂ t) x))
    (riemannianMeasureFamily (I := I) (M := M) g₁ t)

  lapInt : ∀ t ∈ Ioo a b, Integrable (fun x => inner0S (I := I) (g₁ t) x 4
      (roughLap0SField (I := I) (g₁ t) (Sfield t) x) (Sfield t x))
    (riemannianMeasureFamily (I := I) (M := M) g₁ t)

  divInt : ∀ t ∈ Ioo a b, Integrable (fun x => inner0S (I := I) (g₁ t) x 4
      (covDiv0SField (I := I) (g₁ t) (Uflux t) x) (Sfield t x))
    (riemannianMeasureFamily (I := I) (M := M) g₁ t)

  remInt : ∀ t ∈ Ioo a b, Integrable
    (fun x => inner0S (I := I) (g₁ t) x 4 (rem t x) (Sfield t x))
    (riemannianMeasureFamily (I := I) (M := M) g₁ t)

  nabInt : ∀ t ∈ Ioo a b, Integrable (fun x => inner0S (I := I) (g₁ t) x 5
      (metricNabla0S (I := I) (g₁ t) (Sfield t) x) (Uflux t x))
    (riemannianMeasureFamily (I := I) (M := M) g₁ t)

  disInt : ∀ t ∈ Ioo a b, Integrable (fun x => normSq0S (I := I) (g₁ t) x 5
      (metricNabla0S (I := I) (g₁ t) (Sfield t) x))
    (riemannianMeasureFamily (I := I) (M := M) g₁ t)

end Inputs

section


theorem forward_unique_of_assumptions
    (g₁ g₂ : Real → SmoothRiemannianMetric I M) {a b : Real}
    (Avec : Real → (y : M) →
      TangentSpace I y →L[Real] TangentSpace I y →L[Real] TangentSpace I y)
    (Svec : Real → (y : M) →
      TangentSpace I y →L[Real] TangentSpace I y →L[Real] TangentSpace I y →L[Real]
        TangentSpace I y)
    (Sfield : Real → Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 4)
    (Uflux : Real → Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 5)
    (rem : Real → (x : M) → Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 4 x)
    (h1smooth : ∀ (x₀ : M) (i j : Fin (Module.finrank Real E)),
      ContMDiffOn (𝓘(Real, Real).prod I) 𝓘(Real) ∞
        (fun p : Real × M => DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) (g₁ p.1) x₀ p.2 i j)
        (Ico a b ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet))
    (h1pde : ∀ t ∈ Ico a b, ∀ x : M, ∀ v w : TangentSpace I x,
      HasDerivWithinAt (fun s : Real => (g₁ s).inner x v w)
        ((-2 : Real) * DifferentialGeometry.Geometry.Curvature.ricciTensor (I := I) (g₁ t) x v w) (Ici a) t)
    (h2pde : ∀ t ∈ Ico a b, ∀ x : M, ∀ v w : TangentSpace I x,
      HasDerivWithinAt (fun s : Real => (g₂ s).inner x v w)
        ((-2 : Real) * DifferentialGeometry.Geometry.Curvature.ricciTensor (I := I) (g₂ t) x v w) (Ici a) t)
    (h0 : g₁ a = g₂ a)
    (hin : ForwardUniquenessAssumptions (I := I) g₁ g₂ Avec Svec Sfield Uflux rem a b) :
    ∀ t ∈ Ico a b, g₁ t = g₂ t := by
  refine metrics_eq_ico (I := I) g₁ g₂ ?_
  intro c hc t ht
  have hsub : Ioo a c ⊆ Ioo a b := fun s hs => ⟨hs.1, lt_trans hs.2 hc.2⟩
  have hsubIcc : Icc a c ⊆ Ico a b := fun s hs => ⟨hs.1, lt_of_le_of_lt hs.2 hc.2⟩
  obtain ⟨C_A, C_R, C_Ric, C_V, C_U, C_rem, hb⟩ := hin.bounds c hc
  have hCA : (0 : Real) ≤ max C_A 0 := le_max_right _ _
  have hyoung : (1 / (2 * (max C_A 0 + 1))) * max C_A 0 + (1 / 2 : Real) ≤ 1 := by
    have he : (1 / (2 * (max C_A 0 + 1))) * max C_A 0
        = max C_A 0 / (2 * (max C_A 0 + 1)) := by ring
    have hdiv : max C_A 0 / (2 * (max C_A 0 + 1)) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    rw [he]; linarith
  have hgram : ∀ (x₀ : M) (i j : Fin (Module.finrank Real E)),
      ContMDiffOn (𝓘(Real, Real).prod I) 𝓘(Real, Real) ∞
        (fun p : Real × M => DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) (g₁ p.1) x₀ p.2 i j)
        (Ioo a c ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet) := fun x₀ i j =>
    (h1smooth x₀ i j).mono
      (Set.prod_mono (fun s hs => ⟨hs.1.le, lt_trans hs.2 hc.2⟩) (subset_refl _))
  have hPDE₁ : ∀ t ∈ Ioo a c, ∀ (x : M) (X Y : TangentSpace I x),
      HasDerivAt (fun r : Real => (g₁ r).inner x X Y)
        ((-2 : Real) * metricRicciAt (I := I) (g₁ t) x
          (fun i : Fin 2 => if i = 0 then X else Y)) t :=
    fun s hs x X Y => pde_hasDerivAt (I := I) g₁ h1pde (hsub hs) x X Y
  have hPDE₂ : ∀ t ∈ Ioo a c, ∀ (x : M) (X Y : TangentSpace I x),
      HasDerivAt (fun r : Real => (g₂ r).inner x X Y)
        ((-2 : Real) * metricRicciAt (I := I) (g₂ t) x
          (fun i : Fin 2 => if i = 0 then X else Y)) t :=
    fun s hs x X Y => pde_hasDerivAt (I := I) g₂ h2pde (hsub hs) x X Y
  have hA : ∀ t ∈ Ioo a c, ∀ (x : M) (v : Fin 3 → TangentSpace I x),
      HasDerivAt (fun r : Real => connectionDifferenceLowAt (I := I) (g₁ r) (g₂ r) x v)
        (connSpeed (I := I) g₁ g₂ Avec t x v) t := fun s hs x v =>
    connSpeed_hasDerivAt (I := I) g₁ g₂ Avec (fun X Y => hPDE₁ s hs x X Y)
      (fun i j k => hin.gamma s (hsub hs) x i j k) v
  have hS : ∀ t ∈ Ioo a c, ∀ (x : M) (v : Fin 4 → TangentSpace I x),
      HasDerivAt (fun r : Real => rmDiffLowAt (I := I) (g₁ r) (g₂ r) x v)
        (rmSpeed (I := I) g₁ g₂ Svec t x v) t := fun s hs x v =>
    rmSpeed_hasDerivAt (I := I) g₁ g₂ Svec (fun X Y => hPDE₁ s hs x X Y)
      (fun X Y Z => hin.rm s (hsub hs) x X Y Z) v
  have hAdot : ∀ t ∈ Ioo a c, ∀ x, normSq0S (I := I) (g₁ t) x 3
      (connSpeed (I := I) g₁ g₂ Avec t x) ≤
      max C_A 0 * (forwardUniqueDensity (I := I) g₁ g₂ t x +
        normSq0S (I := I) (g₁ t) x 5 (metricNabla0S (I := I) (g₁ t) (Sfield t) x)) := by
    intro s hs x
    refine (hb.adotLe s hs x).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) ?_)
    exact add_nonneg (density_nonneg (I := I) g₁ g₂ s x)
      (normSq0S_nonneg (I := I) (g₁ s) x 5 _)
  exact metrics_eq_on (I := I) (ε := 1 / 2) (δ := 1 / (2 * (max C_A 0 + 1)))
    (C_A := max C_A 0) g₁ g₂ (connSpeed (I := I) g₁ g₂ Avec)
    (rmSpeed (I := I) g₁ g₂ Svec) Sfield Uflux rem hc.1 hgram
    (hin.dens.mono (Set.prod_mono hsub (subset_refl _))) hPDE₁ hPDE₂ hA hS
    (by norm_num) (by positivity) hyoung
    (fun s hs => hin.car s (hsub hs)) (fun s hs => hin.sdec s (hsub hs))
    (hb.fluxLe) (hb.remLe) (hb.reactLe) (hb.ricciLe) hAdot (hb.volLe)
    (fun s hs => hin.restInt s (hsub hs)) (fun s hs => hin.pairInt s (hsub hs))
    (fun s hs => hin.lapInt s (hsub hs)) (fun s hs => hin.divInt s (hsub hs))
    (fun s hs => hin.remInt s (hsub hs)) (fun s hs => hin.nabInt s (hsub hs))
    (fun s hs => hin.disInt s (hsub hs)) (fun s hs => hin.densInt s (hsubIcc hs))
    (fun s hs => hin.densCont s (hsubIcc hs)) h0
    (hin.energyCont.mono hsubIcc) t ht

end

end DifferentialGeometry.PDE.RicciFlow

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Uniqueness/Forward/Criterion.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Uniqueness/Forward/Algebra/TensorLifts.lean ======
section


set_option autoImplicit false

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace DifferentialGeometry.PDE.RicciFlow

open DifferentialGeometry.TensorMetric (raiseAt)

open Bundle DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff BigOperators Topology

section NormedBase

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [IsManifold I 1 M] [IsManifold I 2 M]
variable [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M]

section Quad

variable {Idx : Type*} [Fintype Idx] {u : Set M} {x : M}

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [IsManifold I 1 M] [IsManifold I 2 M] [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
theorem tri_expand {ι : Type*} [Fintype ι]
    (A : TangentSpace I x →L[Real] TangentSpace I x →L[Real] TangentSpace I x →L[Real]
      TangentSpace I x)
    (b : Module.Basis ι Real (TangentSpace I x)) (X Y Z : TangentSpace I x) :
    ((A X) Y) Z =
      ∑ i, ∑ j, ∑ k, (b.repr X i * b.repr Y j * b.repr Z k) • ((A (b i)) (b j)) (b k) := by
  classical
  have hX : (∑ i, b.repr X i • b i) = X := b.sum_repr X
  have hY : (∑ j, b.repr Y j • b j) = Y := b.sum_repr Y
  have hZ : (∑ k, b.repr Z k • b k) = Z := b.sum_repr Z
  let : NormedAddCommGroup (TangentSpace I x →L[ℝ] TangentSpace I x) :=
    ContinuousLinearMap.toNormedAddCommGroup
  let : NormedAddCommGroup (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x) :=
    ContinuousLinearMap.toNormedAddCommGroup
  let : AddMonoidHomClass (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x)
      (TangentSpace I x) (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x) :=
    (SemilinearMapClass.distribMulActionSemiHomClass
      (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x)).toAddMonoidHomClass
  have step1 : ((A X) Y) Z = ∑ i, b.repr X i • (((A (b i)) Y) Z) := by
    conv_lhs => rw [← hX]
    simp only [map_sum, map_smul, sum_apply,
      smul_apply]
  have step2 : ∀ i : ι, ((A (b i)) Y) Z = ∑ j, b.repr Y j • (((A (b i)) (b j)) Z) := by
    intro i
    conv_lhs => rw [← hY]
    simp only [map_sum, map_smul, sum_apply,
      smul_apply]
  have step3 : ∀ i j : ι, ((A (b i)) (b j)) Z =
      ∑ k, b.repr Z k • (((A (b i)) (b j)) (b k)) := by
    intro i j
    conv_lhs => rw [← hZ]
    simp only [map_sum, map_smul]
  rw [step1]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [step2 i, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [step3 i j, Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [smul_smul, smul_smul]

def quadOfComp (b : Module.Basis Idx Real (TangentSpace I x))
    (c : Idx -> Idx -> Idx -> Idx -> Real) :
    TangentSpace I x →L[Real] TangentSpace I x →L[Real] TangentSpace I x →L[Real]
      TangentSpace I x :=
  LinearMap.toContinuousLinearMap
    (b.constr Real fun i =>
      LinearMap.toContinuousLinearMap
        (b.constr Real fun j =>
          LinearMap.toContinuousLinearMap (b.constr Real fun k => ∑ l, c i j k l • b l)))

omit [IsManifold I ∞ M] [IsManifold I 1 M] [IsManifold I 2 M] [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
@[simp]
theorem quadOfComp_basis (b : Module.Basis Idx Real (TangentSpace I x))
    (c : Idx -> Idx -> Idx -> Idx -> Real) (i j k : Idx) :
    ((quadOfComp (I := I) b c (b i)) (b j)) (b k) = ∑ l, c i j k l • b l := by
  have h1 : quadOfComp (I := I) b c (b i) =
      LinearMap.toContinuousLinearMap
        (b.constr Real fun j =>
          LinearMap.toContinuousLinearMap (b.constr Real fun k => ∑ l, c i j k l • b l)) := by
    change (b.constr Real fun i' =>
      LinearMap.toContinuousLinearMap
        (b.constr Real fun j =>
          LinearMap.toContinuousLinearMap
            (b.constr Real fun k => ∑ l, c i' j k l • b l))) (b i) = _
    rw [Module.Basis.constr_basis]
  rw [h1]
  have h2 : (LinearMap.toContinuousLinearMap
      (b.constr Real fun j' =>
        LinearMap.toContinuousLinearMap
          (b.constr Real fun k => ∑ l, c i j' k l • b l)) : TangentSpace I x →L[Real] _) (b j) =
      LinearMap.toContinuousLinearMap (b.constr Real fun k => ∑ l, c i j k l • b l) := by
    change (b.constr Real fun j' =>
      LinearMap.toContinuousLinearMap
        (b.constr Real fun k => ∑ l, c i j' k l • b l)) (b j) = _
    rw [Module.Basis.constr_basis]
  rw [h2]
  change (b.constr Real fun k' => ∑ l, c i j k' l • b l) (b k) = _
  rw [Module.Basis.constr_basis]

omit [IsManifold I ∞ M] [IsManifold I 1 M] [IsManifold I 2 M] [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
theorem quadOfComp_vec (b : Module.Basis Idx Real (TangentSpace I x))
    (V : Idx -> Idx -> Idx -> TangentSpace I x) (i j k : Idx) :
    ((quadOfComp (I := I) b (fun i j k l => b.repr (V i j k) l) (b i)) (b j)) (b k) =
      V i j k := by
  rw [quadOfComp_basis]
  exact b.sum_repr (V i j k)

omit [IsManifold I ∞ M] [IsManifold I 2 M] [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
theorem coeff_quadOfComp (frame : Idx -> (y : M) -> TangentSpace I y)
    (hframe : IsLocalFrameOn I E 1 frame u) (hx : x ∈ u)
    (c : Idx -> Idx -> Idx -> Idx -> Real) (i j k l : Idx) :
    hframe.coeff l x
        (((quadOfComp (I := I) (hframe.toBasisAt hx) c (frame i x)) (frame j x))
          (frame k x)) =
      c i j k l := by
  classical
  set b : Module.Basis Idx Real (TangentSpace I x) := hframe.toBasisAt hx with hbdef
  have hbcoe : ∀ m : Idx, b m = frame m x := fun m =>
    IsLocalFrameOn.toBasisAt_coe hframe hx m
  have hcoeff : ∀ (m : Idx) (w : TangentSpace I x),
      hframe.coeff m x w = b.repr w m := by
    intro m w
    simp [IsLocalFrameOn.coeff, hx, hbdef, Module.Basis.coord_apply]
  rw [← hbcoe i, ← hbcoe j, ← hbcoe k, hcoeff l, quadOfComp_basis]
  simp [Finsupp.single_apply]

omit [Fintype Idx] [IsManifold I 1 M] [IsManifold I 2 M] [CompleteSpace E] [SigmaCompactSpace M] in
theorem rmDiffVec_hasDerivAt_of_basis [Finite Idx]
    (g₁ g₂ : Real -> SmoothRiemannianMetric I M)
    (b : Module.Basis Idx Real (TangentSpace I x))
    (Sdot : TangentSpace I x →L[Real] TangentSpace I x →L[Real] TangentSpace I x →L[Real]
      TangentSpace I x)
    {t : Real}
    (hbasis : ∀ i j k : Idx,
      HasDerivAt (fun r : Real => ((rmDiffVec (I := I) (g₁ r) (g₂ r) x (b i)) (b j)) (b k))
        (((Sdot (b i)) (b j)) (b k)) t)
    (X Y Z : TangentSpace I x) :
    HasDerivAt (fun r : Real => ((rmDiffVec (I := I) (g₁ r) (g₂ r) x X) Y) Z)
      (((Sdot X) Y) Z) t := by
  classical
  have : Fintype Idx := Fintype.ofFinite Idx
  have hexp : ∀ r : Real,
      ((rmDiffVec (I := I) (g₁ r) (g₂ r) x X) Y) Z =
        ∑ i, ∑ j, ∑ k, (b.repr X i * b.repr Y j * b.repr Z k) •
          ((rmDiffVec (I := I) (g₁ r) (g₂ r) x (b i)) (b j)) (b k) := fun r =>
    tri_expand (I := I) _ b X Y Z
  have htgt : ((Sdot X) Y) Z =
      ∑ i, ∑ j, ∑ k, (b.repr X i * b.repr Y j * b.repr Z k) • ((Sdot (b i)) (b j)) (b k) :=
    tri_expand (I := I) Sdot b X Y Z
  rw [htgt]
  have hstep : HasDerivAt
      (fun r : Real =>
        ∑ i, ∑ j, ∑ k, (b.repr X i * b.repr Y j * b.repr Z k) •
          ((rmDiffVec (I := I) (g₁ r) (g₂ r) x (b i)) (b j)) (b k))
      (∑ i, ∑ j, ∑ k, (b.repr X i * b.repr Y j * b.repr Z k) •
        ((Sdot (b i)) (b j)) (b k)) t :=
    HasDerivAt.fun_sum fun i _ =>
      HasDerivAt.fun_sum fun j _ =>
        HasDerivAt.fun_sum fun k _ => (hbasis i j k).const_smul _
  simpa only [← hexp] using hstep

end Quad

section Collapse

variable {Idx : Type*} [Fintype Idx]

def uhlRaisedDeriv (g : Real -> SmoothRiemannianMetric I M)
    (basisAt : (y : M) -> Module.Basis Idx Real (TangentSpace I y))
    (Rm04 roughLapRm04 B : FourComp M Idx) (ricciOneUp : MatrixComp M Idx)
    (t : Real) (y : M) (i j k : Idx) : TangentSpace I y :=
  raiseAt (I := I) (g t) y (basisAt y)
    (fun l : Idx =>
      (roughLapRm04 t y i j k l -
          2 * (B t y i j k l - B t y i j l k + B t y i k j l - B t y i l j k) -
          riemann04RicciDriftInFrame ricciOneUp Rm04 t y i j k l) +
        2 * metricRicciAt (I := I) (g t) y
          (fun q : Fin 2 => if q = 0 then
            DifferentialGeometry.Geometry.Curvature.riemannOp (metricCov (I := I) (g t)) y
              (basisAt y i) (basisAt y j) (basisAt y k)
            else basisAt y l))

def uhlRmDiffSpeed (g₁ g₂ : Real -> SmoothRiemannianMetric I M)
    (basisAt : (y : M) -> Module.Basis Idx Real (TangentSpace I y))
    (Rm04₁ roughLapRm04₁ B₁ : FourComp M Idx) (ricciOneUp₁ : MatrixComp M Idx)
    (Rm04₂ roughLapRm04₂ B₂ : FourComp M Idx) (ricciOneUp₂ : MatrixComp M Idx)
    (t : Real) (y : M) :
    TangentSpace I y →L[Real] TangentSpace I y →L[Real] TangentSpace I y →L[Real]
      TangentSpace I y :=
  quadOfComp (I := I) (basisAt y)
    (fun i j k l =>
      (basisAt y).repr
        (uhlRaisedDeriv (I := I) g₁ basisAt Rm04₁ roughLapRm04₁ B₁ ricciOneUp₁ t y i j k -
          uhlRaisedDeriv (I := I) g₂ basisAt Rm04₂ roughLapRm04₂ B₂ ricciOneUp₂ t y i j k) l)

omit [IsManifold I 2 M] [SigmaCompactSpace M] in
theorem rm_of_uhlenbeck
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (g₁ g₂ : Real -> SmoothRiemannianMetric I M)
    (basisAt : (y : M) -> Module.Basis Idx Real (TangentSpace I y))
    (Rm04₁ roughLapRm04₁ B₁ : FourComp M Idx) (ricciOneUp₁ : MatrixComp M Idx)
    (Rm04₂ roughLapRm04₂ B₂ : FourComp M Idx) (ricciOneUp₂ : MatrixComp M Idx)
    {a b : Real} (hreg : Set.Ioo a b ⊆ D.regular)
    (hev₁ : Riemann04BTensorWithRicciDriftEvolutionInFrameOn (D := D)
      Rm04₁ roughLapRm04₁ B₁ ricciOneUp₁)
    (hev₂ : Riemann04BTensorWithRicciDriftEvolutionInFrameOn (D := D)
      Rm04₂ roughLapRm04₂ B₂ ricciOneUp₂)
    (hreal₁ : ∀ (r : Real) (y : M) (i j k l : Idx),
      Rm04₁ r y i j k l =
        metricRm04At (I := I) (g₁ r) y
          (DifferentialGeometry.Geometry.Curvature.vec4 (I := I)
            (basisAt y i) (basisAt y j) (basisAt y k) (basisAt y l)))
    (hreal₂ : ∀ (r : Real) (y : M) (i j k l : Idx),
      Rm04₂ r y i j k l =
        metricRm04At (I := I) (g₂ r) y
          (DifferentialGeometry.Geometry.Curvature.vec4 (I := I)
            (basisAt y i) (basisAt y j) (basisAt y k) (basisAt y l)))
    (hcont₁ : ∀ t ∈ Set.Ioo a b, ∀ (y : M) (i j k : Idx),
      ContinuousWithinAt
        (fun r : Real =>
          DifferentialGeometry.Geometry.Curvature.riemannOp (metricCov (I := I) (g₁ r)) y
            (basisAt y i) (basisAt y j) (basisAt y k))
        D.carrier t)
    (hcont₂ : ∀ t ∈ Set.Ioo a b, ∀ (y : M) (i j k : Idx),
      ContinuousWithinAt
        (fun r : Real =>
          DifferentialGeometry.Geometry.Curvature.riemannOp (metricCov (I := I) (g₂ r)) y
            (basisAt y i) (basisAt y j) (basisAt y k))
        D.carrier t)
    (hPDE₁ : ∀ t ∈ Set.Ioo a b, ∀ (y : M) (U W : TangentSpace I y),
      HasDerivWithinAt (fun r : Real => (g₁ r).inner y U W)
        ((-2 : Real) * metricRicciAt (I := I) (g₁ t) y
          (fun q : Fin 2 => if q = 0 then U else W)) D.carrier t)
    (hPDE₂ : ∀ t ∈ Set.Ioo a b, ∀ (y : M) (U W : TangentSpace I y),
      HasDerivWithinAt (fun r : Real => (g₂ r).inner y U W)
        ((-2 : Real) * metricRicciAt (I := I) (g₂ t) y
          (fun q : Fin 2 => if q = 0 then U else W)) D.carrier t) :
    ∀ t ∈ Set.Ioo a b, ∀ (y : M) (X Y Z : TangentSpace I y),
      HasDerivAt (fun r : Real => ((rmDiffVec (I := I) (g₁ r) (g₂ r) y X) Y) Z)
        (((uhlRmDiffSpeed (I := I) g₁ g₂ basisAt Rm04₁ roughLapRm04₁ B₁ ricciOneUp₁
            Rm04₂ roughLapRm04₂ B₂ ricciOneUp₂ t y X) Y) Z) t := by
  intro t ht y X Y Z
  have hnhds : D.carrier ∈ 𝓝 t := D.regular_mem_nhds (hreg ht)
  refine rmDiffVec_hasDerivAt_of_basis (I := I) g₁ g₂ (basisAt y) _ ?_ X Y Z
  intro i j k
  have hval :
      ((uhlRmDiffSpeed (I := I) g₁ g₂ basisAt Rm04₁ roughLapRm04₁ B₁ ricciOneUp₁
          Rm04₂ roughLapRm04₂ B₂ ricciOneUp₂ t y (basisAt y i)) (basisAt y j)) (basisAt y k) =
        uhlRaisedDeriv (I := I) g₁ basisAt Rm04₁ roughLapRm04₁ B₁ ricciOneUp₁ t y i j k -
          uhlRaisedDeriv (I := I) g₂ basisAt Rm04₂ roughLapRm04₂ B₂ ricciOneUp₂ t y i j k :=
    quadOfComp_vec (I := I) (basisAt y) _ i j k
  rw [hval]
  have h₁ := rmVecComp_deriv (I := I) (D := D) g₁ (basisAt y)
    Rm04₁ roughLapRm04₁ B₁ ricciOneUp₁ (metricRicciAt (I := I) (g₁ t) y) hev₁
    ⟨t, hreg ht⟩ i j k (hcont₁ t ht y i j k) (hPDE₁ t ht y) (fun r l => hreal₁ r y i j k l)
  have h₂ := rmVecComp_deriv (I := I) (D := D) g₂ (basisAt y)
    Rm04₂ roughLapRm04₂ B₂ ricciOneUp₂ (metricRicciAt (I := I) (g₂ t) y) hev₂
    ⟨t, hreg ht⟩ i j k (hcont₂ t ht y i j k) (hPDE₂ t ht y) (fun r l => hreal₂ r y i j k l)
  have hsub := (h₁.sub h₂).hasDerivAt hnhds
  exact hsub

end Collapse

end NormedBase

section Gamma

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace Real E]
variable [FiniteDimensional Real E]
variable [NeZero (Module.finrank Real E)]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [IsManifold I 1 M] [IsManifold I 2 M]
variable [CompleteSpace E] [SigmaCompactSpace M] [T2Space M]
variable [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]

def solutionOfMetric {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (g : Real -> SmoothRiemannianMetric I M) : SolutionOn (I := I) (M := M) D :=
  ⟨⟨g⟩⟩

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [IsManifold I 1 M] [IsManifold I 2 M] [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] in
@[simp]
theorem solutionOfMetric_metric {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (g : Real -> SmoothRiemannianMetric I M) (s : Real) :
    (solutionOfMetric (I := I) (D := D) g).base.metric s = g s := rfl

omit [NeZero (Module.finrank ℝ E)] [IsManifold I 2 M] [SigmaCompactSpace M] [T2Space M] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] in
theorem christoffel_symbol_in_frame_eq_solution_metric_christoffel
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    {Idx : Type*} {u : Set M}
    (g : Real -> SmoothRiemannianMetric I M)
    (frame : Idx -> (y : M) -> TangentSpace I y)
    (hframe : IsLocalFrameOn I E 1 frame u)
    (s : Real) (x : M) (i j k : Idx) :
    DifferentialGeometry.Tensor.Coordinates.christoffelSymbolInFrame
        ((solutionOfMetric (I := I) (D := D) g).family.connection s) frame hframe x i j k =
      DifferentialGeometry.Tensor.Coordinates.christoffelSymbolInFrame
        (metricCov (I := I) (g s)) frame hframe x i j k := rfl

def christoffelDiffSpeed
    (gInv₁ gInv₂ : M -> Real ->
      DifferentialGeometry.Integral.Connection.InverseMetricComponents M
        (Fin (Module.finrank Real E)))
    (nablaRic₁ nablaRic₂ : M -> Real -> M -> Fin (Module.finrank Real E) ->
      Fin (Module.finrank Real E) -> Fin (Module.finrank Real E) -> Real)
    (t : Real) (x : M) :
    TangentSpace I x →L[Real] TangentSpace I x →L[Real] TangentSpace I x :=
  bilinOfComp (I := I) ((chartFrame_isFrame I x).toBasisAt (chartFrame_mem I x))
    (fun i j k =>
      christoffelEvolutionRHSInFrame (M := M) (gInv₁ x) (nablaRic₁ x) t x i j k -
        christoffelEvolutionRHSInFrame (M := M) (gInv₂ x) (nablaRic₂ x) t x i j k)

omit [NeZero (Module.finrank ℝ E)] [IsManifold I 2 M] [SigmaCompactSpace M] [T2Space M] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] in
theorem gamma_of_fields
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (g₁ g₂ : Real -> SmoothRiemannianMetric I M)
    (gInv₁ gInv₂ : M -> Real ->
      DifferentialGeometry.Integral.Connection.InverseMetricComponents M
        (Fin (Module.finrank Real E)))
    (nablaRic₁ nablaRic₂ : M -> Real -> M -> Fin (Module.finrank Real E) ->
      Fin (Module.finrank Real E) -> Fin (Module.finrank Real E) -> Real)
    {a b : Real} (hreg : Set.Ioo a b ⊆ D.regular)
    (hΓ₁ : ∀ x₀ : M, ChristoffelEvolutionEquationInFrameOn (I := I) (D := D)
      (solutionOfMetric (I := I) (D := D) g₁) (gInv₁ x₀)
      (chartFrame I x₀) (chartFrame_isFrame I x₀) (nablaRic₁ x₀))
    (hΓ₂ : ∀ x₀ : M, ChristoffelEvolutionEquationInFrameOn (I := I) (D := D)
      (solutionOfMetric (I := I) (D := D) g₂) (gInv₂ x₀)
      (chartFrame I x₀) (chartFrame_isFrame I x₀) (nablaRic₂ x₀)) :
    ∀ t ∈ Set.Ioo a b, ∀ x : M, ∀ i j k : Fin (Module.finrank Real E),
      HasDerivAt
        (fun r : Real =>
          DifferentialGeometry.Tensor.Coordinates.christoffelSymbolInFrame
              (metricCov (I := I) (g₁ r)) (chartFrame I x) (chartFrame_isFrame I x) x i j k -
            DifferentialGeometry.Tensor.Coordinates.christoffelSymbolInFrame
              (metricCov (I := I) (g₂ r)) (chartFrame I x) (chartFrame_isFrame I x) x i j k)
        ((chartFrame_isFrame I x).coeff k x
          ((christoffelDiffSpeed (I := I) gInv₁ gInv₂ nablaRic₁ nablaRic₂ t x
            (chartFrame I x j x)) (chartFrame I x i x))) t := by
  intro t ht x i j k
  have hnhds : D.carrier ∈ 𝓝 t := D.regular_mem_nhds (hreg ht)
  have hval :
      (chartFrame_isFrame I x).coeff k x
          ((christoffelDiffSpeed (I := I) gInv₁ gInv₂ nablaRic₁ nablaRic₂ t x
            (chartFrame I x j x)) (chartFrame I x i x)) =
        christoffelEvolutionRHSInFrame (M := M) (gInv₁ x) (nablaRic₁ x) t x i j k -
          christoffelEvolutionRHSInFrame (M := M) (gInv₂ x) (nablaRic₂ x) t x i j k :=
    coeff_bilinOfComp (I := I) (chartFrame I x) (chartFrame_isFrame I x) (chartFrame_mem I x) _
      i j k
  rw [hval]
  have hdiff := christoffelEvolutionDiffInFrameOn (I := I) (D := D)
    (solutionOfMetric (I := I) (D := D) g₁) (solutionOfMetric (I := I) (D := D) g₂)
    (gInv₁ x) (gInv₂ x) (chartFrame I x) (chartFrame_isFrame I x)
    (nablaRic₁ x) (nablaRic₂ x) (hΓ₁ x) (hΓ₂ x) ⟨t, hreg ht⟩ x (chartFrame_mem I x) i j k
  exact hdiff.hasDerivAt hnhds

variable (I) in
omit [NeZero (Module.finrank ℝ E)] [IsManifold I 2 M] [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] in
theorem chartFrame_isFrameTop (x₀ : M) :
    IsLocalFrameOn I E (∞ : WithTop ℕ∞) (chartFrame I x₀)
      (trivializationAt E (TangentSpace I) x₀).baseSet :=
  (trivializationAt E (TangentSpace I) x₀).isLocalFrameOn_localFrame_baseSet I ∞
    (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E)

private def refInterval : DifferentialGeometry.Geometry.Curvature.RealTimeInterval :=
  DifferentialGeometry.Geometry.Curvature.RealTimeInterval.univ 0

def chartFrameInv (g : Real -> SmoothRiemannianMetric I M) (x₀ : M) :
    Real -> DifferentialGeometry.Integral.Connection.InverseMetricComponents M
      (Fin (Module.finrank Real E)) :=
  localFrameInv (E := E) (I := I) (D := refInterval) (solutionOfMetric (I := I) g)
    (chartFrame I x₀) (chartFrame_isFrameTop I x₀)

def chartNablaRic (g : Real -> SmoothRiemannianMetric I M) (x₀ : M) :
    Real -> M -> Fin (Module.finrank Real E) -> Fin (Module.finrank Real E) ->
      Fin (Module.finrank Real E) -> Real :=
  fun t x d p q =>
    ricciCovDerivCompInFrame (I := I) (D := refInterval) (solutionOfMetric (I := I) g)
      (chartFrame I x₀) t x d p q

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [IsManifold I 2 M] [SigmaCompactSpace M] [CompactSpace M] in
theorem chrEvo_of_gram [FiniteDimensional ℝ E] (g : Real -> SmoothRiemannianMetric I M) {a b : Real} (hab : a < b)
    (hjoint : ∀ (x₀ : M) (i j : Fin (Module.finrank Real E)),
      ContMDiffOn (𝓘(Real, Real).prod I) 𝓘(Real) ∞
        (fun p : Real × M =>
          DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) (g p.1) x₀ p.2 i j)
        (Set.Ico a b ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet))
    (hpde : ∀ t ∈ Set.Ico a b, ∀ (x : M) (v w : TangentSpace I x),
      HasDerivWithinAt (fun s : Real => (g s).inner x v w)
        ((-2 : Real) * DifferentialGeometry.Geometry.Curvature.ricciTensor (I := I) (g t) x v w)
        (Set.Ici a) t)
    (x₀ : M) {t₀ : Real} (ha : a < t₀) (hb : t₀ < b) :
    ChristoffelEvolutionEquationInFrameOn (I := I)
      (D := DifferentialGeometry.Geometry.Curvature.RealTimeInterval.closedOpen t₀ b hb)
      (solutionOfMetric (I := I) g) (chartFrameInv (I := I) g x₀) (chartFrame I x₀)
      (chartFrame_isFrame I x₀) (chartNablaRic (I := I) g x₀) := by
  have hS : IsSolutionOn (I := I)
      (solutionOfMetric (I := I)
        (D := DifferentialGeometry.Geometry.Curvature.RealTimeInterval.closedOpen a b hab) g) :=
    solutionOn_of_joint (I := I) hab g hjoint hpde
  obtain ⟨_, h⟩ := tailChristoffel (I := I) (Idx := Fin (Module.finrank Real E)) hS ha hb
    (chartFrame I x₀) (chartFrame_isFrameTop I x₀)
    (trivializationAt E (TangentSpace I) x₀).open_baseSet
  exact h

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [IsManifold I 2 M] [SigmaCompactSpace M] [CompactSpace M] in
theorem gamma_of_gram [FiniteDimensional ℝ E] (g₁ g₂ : Real -> SmoothRiemannianMetric I M) {a b : Real} (hab : a < b)
    (hjoint₁ : ∀ (x₀ : M) (i j : Fin (Module.finrank Real E)),
      ContMDiffOn (𝓘(Real, Real).prod I) 𝓘(Real) ∞
        (fun p : Real × M =>
          DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) (g₁ p.1) x₀ p.2 i j)
        (Set.Ico a b ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet))
    (hjoint₂ : ∀ (x₀ : M) (i j : Fin (Module.finrank Real E)),
      ContMDiffOn (𝓘(Real, Real).prod I) 𝓘(Real) ∞
        (fun p : Real × M =>
          DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) (g₂ p.1) x₀ p.2 i j)
        (Set.Ico a b ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet))
    (hpde₁ : ∀ t ∈ Set.Ico a b, ∀ (x : M) (v w : TangentSpace I x),
      HasDerivWithinAt (fun s : Real => (g₁ s).inner x v w)
        ((-2 : Real) * DifferentialGeometry.Geometry.Curvature.ricciTensor (I := I) (g₁ t) x v w)
        (Set.Ici a) t)
    (hpde₂ : ∀ t ∈ Set.Ico a b, ∀ (x : M) (v w : TangentSpace I x),
      HasDerivWithinAt (fun s : Real => (g₂ s).inner x v w)
        ((-2 : Real) * DifferentialGeometry.Geometry.Curvature.ricciTensor (I := I) (g₂ t) x v w)
        (Set.Ici a) t) :
    ∀ t ∈ Set.Ioo a b, ∀ x : M, ∀ i j k : Fin (Module.finrank Real E),
      HasDerivAt
        (fun r : Real =>
          DifferentialGeometry.Tensor.Coordinates.christoffelSymbolInFrame
              (metricCov (I := I) (g₁ r)) (chartFrame I x) (chartFrame_isFrame I x) x i j k -
            DifferentialGeometry.Tensor.Coordinates.christoffelSymbolInFrame
              (metricCov (I := I) (g₂ r)) (chartFrame I x) (chartFrame_isFrame I x) x i j k)
        ((chartFrame_isFrame I x).coeff k x
          ((christoffelDiffSpeed (I := I) (chartFrameInv (I := I) g₁)
            (chartFrameInv (I := I) g₂) (chartNablaRic (I := I) g₁) (chartNablaRic (I := I) g₂)
            t x (chartFrame I x j x)) (chartFrame I x i x))) t := by
  intro t ht x i j k
  have hat : a < t := ht.1
  have ha : a < (a + t) / 2 := by linarith
  have htt₀ : (a + t) / 2 < t := by linarith
  have hb : (a + t) / 2 < b := lt_trans htt₀ ht.2
  have hval :
      (chartFrame_isFrame I x).coeff k x
          ((christoffelDiffSpeed (I := I) (chartFrameInv (I := I) g₁)
            (chartFrameInv (I := I) g₂) (chartNablaRic (I := I) g₁) (chartNablaRic (I := I) g₂)
            t x (chartFrame I x j x)) (chartFrame I x i x)) =
        christoffelEvolutionRHSInFrame (M := M) (chartFrameInv (I := I) g₁ x)
            (chartNablaRic (I := I) g₁ x) t x i j k -
          christoffelEvolutionRHSInFrame (M := M) (chartFrameInv (I := I) g₂ x)
            (chartNablaRic (I := I) g₂ x) t x i j k :=
    coeff_bilinOfComp (I := I) (chartFrame I x) (chartFrame_isFrame I x) (chartFrame_mem I x) _
      i j k
  rw [hval]
  have hdiff := christoffelEvolutionDiffInFrameOn (I := I)
    (D := DifferentialGeometry.Geometry.Curvature.RealTimeInterval.closedOpen
      ((a + t) / 2) b hb)
    (solutionOfMetric (I := I) g₁) (solutionOfMetric (I := I) g₂)
    (chartFrameInv (I := I) g₁ x) (chartFrameInv (I := I) g₂ x)
    (chartFrame I x) (chartFrame_isFrame I x)
    (chartNablaRic (I := I) g₁ x) (chartNablaRic (I := I) g₂ x)
    (chrEvo_of_gram (I := I) g₁ hab hjoint₁ hpde₁ x ha hb)
    (chrEvo_of_gram (I := I) g₂ hab hjoint₂ hpde₂ x ha hb)
    ⟨t, ⟨htt₀, ht.2⟩⟩ x (chartFrame_mem I x) i j k
  exact hdiff.hasDerivAt
    (DifferentialGeometry.Geometry.Curvature.RealTimeInterval.regular_mem_nhds _
      (⟨htt₀, ht.2⟩ : t ∈ (DifferentialGeometry.Geometry.Curvature.RealTimeInterval.closedOpen
        ((a + t) / 2) b hb).regular))

end Gamma

end DifferentialGeometry.PDE.RicciFlow

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Uniqueness/Forward/Algebra/TensorLifts.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Uniqueness/Forward/Algebra/TensorDecomposition.lean ======
section


set_option autoImplicit false

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace DifferentialGeometry.PDE.RicciFlow

open DifferentialGeometry.TensorMetric (inner_sharpFlat metricDiffAt raiseAt raiseAt_eq reLower
  reLower_apply reLowerPair sharpFlat)

open Bundle DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Integral.Connection
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor.RSTensor
open scoped Manifold ContDiff BigOperators Topology

section NormedBase

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [IsManifold I 1 M] [IsManifold I 2 M]
variable [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] [I.Boundaryless]
variable [BoundarylessManifold I M]

section Algebra

variable {s : ℕ}

omit [IsManifold I ∞ M] [IsManifold I 2 M] [CompleteSpace E] [SigmaCompactSpace M]
    [T2Space M] [I.Boundaryless] [BoundarylessManifold I M] in
private theorem fieldSub_eval
    (A B : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) s) (x : M) (v : Fin s -> TangentSpace I x) :
    (A - B) x v = A x v - B x v := by
  have h : (A - B) x = A x - B x := rfl
  rw [h]
  exact Tensor0SSpace.sub_apply (I := I) s x _ _ v

omit [IsManifold I ∞ M] [IsManifold I 2 M] [CompleteSpace E] [SigmaCompactSpace M]
    [T2Space M] [I.Boundaryless] [BoundarylessManifold I M] in
private theorem fieldAdd_eval
    (A B : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) s) (x : M) (v : Fin s -> TangentSpace I x) :
    (A + B) x v = A x v + B x v := by
  have h : (A + B) x = A x + B x := rfl
  rw [h]
  exact Tensor0SSpace.add_apply (I := I) s x _ _ v

omit [IsManifold I 2 M] [CompleteSpace E] [SigmaCompactSpace M] [T2Space M]
    [I.Boundaryless] [BoundarylessManifold I M] in
private theorem metField0 (g : SmoothRiemannianMetric I M) (x : M)
    (u Z : TangentSpace I x) :
    metricTensorField (I := I) g x (fun a : Fin 2 => if a = 0 then u else Z) =
      g.inner x u Z := by
  rw [metricTensorField_apply]; simp

omit [IsManifold I 2 M] [CompleteSpace E] [SigmaCompactSpace M] [T2Space M]
    [I.Boundaryless] [BoundarylessManifold I M] in
private theorem metField0_eval (g : SmoothRiemannianMetric I M) (x : M)
    (u Z : TangentSpace I x) :
    Tensor0SSpace.eval (metricTensorField (I := I) g x)
        (fun a : Fin 2 => if a = 0 then u else Z) = g.inner x u Z := by
  change metricTensorField (I := I) g x (fun a : Fin 2 => if a = 0 then u else Z) = _
  exact metField0 (I := I) g x u Z

end Algebra

section KeyIdentity

omit [IsManifold I 2 M] [CompleteSpace E] [SigmaCompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] in
theorem nabla1_metric2 (g₁ g₂ : SmoothRiemannianMetric I M) :
    metricNabla0S (I := I) g₁ (metricTensorField (I := I) g₂) =
      lapDiffFlux (I := I) g₁ g₂ (metricTensorField (I := I) g₂) := by
  rw [lapDiffFlux, metricNabla0S_self]
  abel

end KeyIdentity

section Fiber

variable {Idx : Type*} [Fintype Idx] {x : M}

omit [IsManifold I 2 M] [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] [I.Boundaryless] [BoundarylessManifold I M] in
theorem inner_raiseAt (g : SmoothRiemannianMetric I M) (x : M)
    (basis : Module.Basis Idx Real (TangentSpace I x)) (a : Idx -> Real) (m : Idx) :
    g.inner x (raiseAt (I := I) g x basis a) (basis m) = a m := by
  classical
  have hinv : MetricInverseInBasis (I := I) (M := M) g x basis
      (basisInvMetric (I := I) g x basis) := basisInvMetric_isInverse (I := I) g x basis
  have hrepr : ∀ p : Idx,
      basis.repr (raiseAt (I := I) g x basis a) p =
        ∑ l : Idx, basisInvMetric (I := I) g x basis p l * a l := by
    intro p
    rw [raiseAt_eq]
    simp [Finsupp.single_apply]
  rw [← metField0 (I := I) g x (raiseAt (I := I) g x basis a) (basis m),
    tensor02_expand (I := I) (metricTensorField (I := I) g x) basis
      (raiseAt (I := I) g x basis a) (basis m)]
  have hstep : ∀ p : Idx,
      basis.repr (raiseAt (I := I) g x basis a) p *
          metricTensorField (I := I) g x
            (fun c : Fin 2 => if c = 0 then basis p else basis m) =
        ∑ l : Idx, basisInvMetric (I := I) g x basis l p * a l *
          g.inner x (basis p) (basis m) := by
    intro p
    rw [metField0, hrepr p, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [basisInvMetric_symm (I := I) g x basis p l]
  rw [Finset.sum_congr rfl fun p (_ : p ∈ Finset.univ) => hstep p, Finset.sum_comm]
  have hrow : ∀ l : Idx,
      (∑ p : Idx, basisInvMetric (I := I) g x basis l p * a l * g.inner x (basis p) (basis m)) =
        a l * (if l = m then (1 : Real) else 0) := by
    intro l
    rw [← (hinv l m).1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => by ring
  rw [Finset.sum_congr rfl fun l (_ : l ∈ Finset.univ) => hrow l]
  simp

omit [IsManifold I 2 M] [SigmaCompactSpace M] [I.Boundaryless] in
theorem rm04mix_inner (g₁ g₂ : SmoothRiemannianMetric I M) (x : M)
    (X Y Z W : TangentSpace I x) :
    CovariantDerivative.riemannCurvature04At (I := I) g₁ (metricCov (I := I) g₂)
        (metricCov_smooth (I := I) g₂) x (vec4 (I := I) X Y Z W) =
      g₁.inner x (riemannOp (metricCov (I := I) g₂) x X Y Z) W := by
  have h := CovariantDerivative.riemannCurvature04At_apply_const
    (I := I) g₁ (metricCov (I := I) g₂) (metricCov_smooth (I := I) g₂) X Y Z W
  rw [DifferentialGeometry.connectionRiemannCurvatureField_tangentConst_eq_riemannOp
    (I := I) (metricCov (I := I) g₂) (metricCov_smooth (I := I) g₂) x X Y Z] at h
  rw [h]
  exact g₁.symm x W _

def lowOfComp (g : SmoothRiemannianMetric I M) {x : M}
    (b : Module.Basis Idx Real (TangentSpace I x))
    (c : Idx -> Idx -> Idx -> Idx -> Real) :
    Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 4 x :=
  lowerTri (I := I) (metricTensorField (I := I) g x)
    (quadOfComp (I := I) b
      (fun i j k l => b.repr (raiseAt (I := I) g x b (fun m : Idx => c i j k m)) l))

omit [IsManifold I 2 M] [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] [I.Boundaryless] [BoundarylessManifold I M] in
theorem lowOfComp_eval (g : SmoothRiemannianMetric I M) {x : M}
    (b : Module.Basis Idx Real (TangentSpace I x))
    (c : Idx -> Idx -> Idx -> Idx -> Real) (i j k l : Idx) :
    Tensor0SSpace.eval (lowOfComp (I := I) g b c)
      (vec4 (I := I) (b i) (b j) (b k) (b l)) = c i j k l := by
  rw [lowOfComp, lowerTri_apply]
  have hv0 : (vec4 (I := I) (b i) (b j) (b k) (b l)) 0 = b i := rfl
  have hv1 : (vec4 (I := I) (b i) (b j) (b k) (b l)) 1 = b j := rfl
  have hv2 : (vec4 (I := I) (b i) (b j) (b k) (b l)) 2 = b k := rfl
  have hv3 : (vec4 (I := I) (b i) (b j) (b k) (b l)) 3 = b l := rfl
  rw [hv0, hv1, hv2, hv3, quadOfComp_vec (I := I) b
    (fun i' j' k' => raiseAt (I := I) g x b (fun m : Idx => c i' j' k' m)) i j k,
    metField0_eval, inner_raiseAt]

end Fiber

section Gap

variable {x : M}

def gapAt (g₁ g₂ : SmoothRiemannianMetric I M) (x : M) :
    Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 4 x :=
  metricRm04At (I := I) g₂ x -
    CovariantDerivative.riemannCurvature04At (I := I) g₁ (metricCov (I := I) g₂)
      (metricCov_smooth (I := I) g₂) x

omit [IsManifold I 2 M] [SigmaCompactSpace M] [T2Space M] [I.Boundaryless] [BoundarylessManifold I M] in
theorem rmDiffLow_split (g₁ g₂ : SmoothRiemannianMetric I M) (x : M)
    (v : Fin 4 -> TangentSpace I x) :
    rmDiffLowAt (I := I) g₁ g₂ x v =
      (metricRm04At (I := I) g₁ x - metricRm04At (I := I) g₂ x) v +
        gapAt (I := I) g₁ g₂ x v := by
  rw [rmDiffLowAt_apply, gapAt,
    Tensor0SSpace.sub_apply (I := I) 4 x (metricRm04At (I := I) g₁ x)
      (metricRm04At (I := I) g₂ x) v,
    Tensor0SSpace.sub_apply (I := I) 4 x (metricRm04At (I := I) g₂ x) _ v]
  ring

def gapDot (g₁ g₂ : SmoothRiemannianMetric I M) {x : M}
    (Rm2dot : TangentSpace I x →L[Real] TangentSpace I x →L[Real] TangentSpace I x →L[Real]
      TangentSpace I x) :
    Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 4 x :=
  (2 : Real) •
      lowerTri (I := I) (metricRicciAt (I := I) g₁ x - metricRicciAt (I := I) g₂ x)
        (riemannOp (metricCov (I := I) g₂) x) -
    lowerTri (I := I) (metricDiffAt (I := I) g₁ g₂ x) Rm2dot

end Gap

section Deriv

variable {x : M}

omit [I.Boundaryless] in
omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [IsManifold I 1 M] [IsManifold I 2 M] [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
theorem vec3_deriv_basis {Idx : Type*} [Finite Idx]
    (F : Real -> (TangentSpace I x →L[Real] TangentSpace I x →L[Real] TangentSpace I x →L[Real]
      TangentSpace I x))
    (b : Module.Basis Idx Real (TangentSpace I x))
    (Sdot : TangentSpace I x →L[Real] TangentSpace I x →L[Real] TangentSpace I x →L[Real]
      TangentSpace I x)
    {t : Real}
    (hbasis : ∀ i j k : Idx,
      HasDerivAt (fun r : Real => ((F r (b i)) (b j)) (b k)) (((Sdot (b i)) (b j)) (b k)) t)
    (X Y Z : TangentSpace I x) :
    HasDerivAt (fun r : Real => ((F r X) Y) Z) (((Sdot X) Y) Z) t := by
  classical
  have : Fintype Idx := Fintype.ofFinite Idx
  have hexp : ∀ r : Real, ((F r X) Y) Z =
      ∑ i, ∑ j, ∑ k, (b.repr X i * b.repr Y j * b.repr Z k) • ((F r (b i)) (b j)) (b k) :=
    fun r => tri_expand (I := I) _ b X Y Z
  have htgt : ((Sdot X) Y) Z =
      ∑ i, ∑ j, ∑ k, (b.repr X i * b.repr Y j * b.repr Z k) • ((Sdot (b i)) (b j)) (b k) :=
    tri_expand (I := I) Sdot b X Y Z
  rw [htgt]
  have hstep : HasDerivAt
      (fun r : Real =>
        ∑ i, ∑ j, ∑ k, (b.repr X i * b.repr Y j * b.repr Z k) • ((F r (b i)) (b j)) (b k))
      (∑ i, ∑ j, ∑ k, (b.repr X i * b.repr Y j * b.repr Z k) • ((Sdot (b i)) (b j)) (b k)) t :=
    HasDerivAt.fun_sum fun i _ =>
      HasDerivAt.fun_sum fun j _ =>
        HasDerivAt.fun_sum fun k _ => (hbasis i j k).const_smul _
  simpa only [← hexp] using hstep

omit [IsManifold I 2 M] [SigmaCompactSpace M] [T2Space M] [I.Boundaryless] [BoundarylessManifold I M] in
theorem innerCurve_deriv (g : Real -> SmoothRiemannianMetric I M)
    (V : Real -> TangentSpace I x) (Vdot Z : TangentSpace I x) {t : Real}
    (hV : HasDerivAt V Vdot t)
    (hPDE : ∀ X Y : TangentSpace I x,
      HasDerivAt (fun r : Real => (g r).inner x X Y)
        ((-2 : Real) * metricRicciAt (I := I) (g t) x
          (fun a : Fin 2 => if a = 0 then X else Y)) t) :
    HasDerivAt (fun r : Real => (g r).inner x (V r) Z)
      ((g t).inner x Vdot Z +
        (-2 : Real) * metricRicciAt (I := I) (g t) x
          (fun a : Fin 2 => if a = 0 then V t else Z)) t := by
  classical
  set b : Module.Basis
      (Fin (Module.finrank Real (TangentSpace I x))) Real (TangentSpace I x) :=
    Module.finBasis Real (TangentSpace I x) with hb
  have hcomp : ∀ k, HasDerivAt (fun r : Real => b.repr (V r) k) (b.repr Vdot k) t := by
    intro k
    have hL : HasDerivAt (fun r : Real =>
        (LinearMap.toContinuousLinearMap (b.coord k)) (V r))
        ((LinearMap.toContinuousLinearMap (b.coord k)) Vdot) t :=
      (LinearMap.toContinuousLinearMap (b.coord k)).hasFDerivAt.comp_hasDerivAt t hV
    simpa using hL
  have hsum : ∀ r : Real,
      (g r).inner x (V r) Z = ∑ k, b.repr (V r) k * (g r).inner x (b k) Z := by
    intro r
    rw [← metField0 (I := I) (g r) x (V r) Z,
      tensor02_expand (I := I) (metricTensorField (I := I) (g r) x) b (V r) Z]
    exact Finset.sum_congr rfl fun k _ => by rw [metField0]
  have hderiv : HasDerivAt (fun r : Real => ∑ k, b.repr (V r) k * (g r).inner x (b k) Z)
      (∑ k, (b.repr Vdot k * (g t).inner x (b k) Z +
        b.repr (V t) k * ((-2 : Real) * metricRicciAt (I := I) (g t) x
          (fun a : Fin 2 => if a = 0 then b k else Z)))) t :=
    HasDerivAt.fun_sum fun k _ => (hcomp k).mul (hPDE (b k) Z)
  have hval :
      (∑ k, (b.repr Vdot k * (g t).inner x (b k) Z +
        b.repr (V t) k * ((-2 : Real) * metricRicciAt (I := I) (g t) x
          (fun a : Fin 2 => if a = 0 then b k else Z)))) =
        (g t).inner x Vdot Z +
          (-2 : Real) * metricRicciAt (I := I) (g t) x
            (fun a : Fin 2 => if a = 0 then V t else Z) := by
    rw [Finset.sum_add_distrib]
    have hg : (∑ k, b.repr Vdot k * (g t).inner x (b k) Z) = (g t).inner x Vdot Z := by
      rw [← metField0 (I := I) (g t) x Vdot Z,
        tensor02_expand (I := I) (metricTensorField (I := I) (g t) x) b Vdot Z]
      exact Finset.sum_congr rfl fun k _ => by rw [metField0]
    have hr : (∑ k, b.repr (V t) k * ((-2 : Real) * metricRicciAt (I := I) (g t) x
          (fun a : Fin 2 => if a = 0 then b k else Z))) =
        (-2 : Real) * metricRicciAt (I := I) (g t) x
          (fun a : Fin 2 => if a = 0 then V t else Z) := by
      rw [tensor02_expand (I := I) (metricRicciAt (I := I) (g t) x) b (V t) Z, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [hg, hr]
  have hfin := hderiv.congr_deriv hval
  simpa only [hsum] using hfin

omit [IsManifold I 2 M] [SigmaCompactSpace M] [I.Boundaryless] in
theorem gap_deriv (g₁ g₂ : Real -> SmoothRiemannianMetric I M)
    (Rm2dot : TangentSpace I x →L[Real] TangentSpace I x →L[Real] TangentSpace I x →L[Real]
      TangentSpace I x)
    {t : Real}
    (hPDE₁ : ∀ X Y : TangentSpace I x,
      HasDerivAt (fun r : Real => (g₁ r).inner x X Y)
        ((-2 : Real) * metricRicciAt (I := I) (g₁ t) x
          (fun a : Fin 2 => if a = 0 then X else Y)) t)
    (hPDE₂ : ∀ X Y : TangentSpace I x,
      HasDerivAt (fun r : Real => (g₂ r).inner x X Y)
        ((-2 : Real) * metricRicciAt (I := I) (g₂ t) x
          (fun a : Fin 2 => if a = 0 then X else Y)) t)
    (hRm2 : ∀ X Y Z : TangentSpace I x,
      HasDerivAt (fun r : Real => riemannOp (metricCov (I := I) (g₂ r)) x X Y Z)
        (((Rm2dot X) Y) Z) t)
    (v : Fin 4 -> TangentSpace I x) :
    HasDerivAt (fun r : Real => gapAt (I := I) (g₁ r) (g₂ r) x v)
      (gapDot (I := I) (g₁ t) (g₂ t) Rm2dot v) t := by
  classical
  have hv : vec4 (I := I) (v 0) (v 1) (v 2) (v 3) = v := by
    funext i
    fin_cases i <;> simp [vec4]
  set V : Real -> TangentSpace I x :=
    fun r => riemannOp (metricCov (I := I) (g₂ r)) x (v 0) (v 1) (v 2) with hV
  have hVd : HasDerivAt V (((Rm2dot (v 0)) (v 1)) (v 2)) t := hRm2 (v 0) (v 1) (v 2)
  have h2 : ∀ r : Real, metricRm04At (I := I) (g₂ r) x v = (g₂ r).inner x (V r) (v 3) := by
    intro r
    have h := metricRm04At_inner (I := I) (g₂ r) x (v 0) (v 1) (v 2) (v 3)
    rw [hv] at h
    exact h
  have h1 : ∀ r : Real,
      CovariantDerivative.riemannCurvature04At (I := I) (g₁ r) (metricCov (I := I) (g₂ r))
          (metricCov_smooth (I := I) (g₂ r)) x v = (g₁ r).inner x (V r) (v 3) := by
    intro r
    have h := rm04mix_inner (I := I) (g₁ r) (g₂ r) x (v 0) (v 1) (v 2) (v 3)
    rw [hv] at h
    exact h
  have hgap : ∀ r : Real,
      gapAt (I := I) (g₁ r) (g₂ r) x v =
        (g₂ r).inner x (V r) (v 3) - (g₁ r).inner x (V r) (v 3) := by
    intro r
    rw [gapAt, Tensor0SSpace.sub_apply (I := I) 4 x _ _ v, h2 r, h1 r]
  have hd₂ := innerCurve_deriv (I := I) g₂ V (((Rm2dot (v 0)) (v 1)) (v 2)) (v 3) hVd hPDE₂
  have hd₁ := innerCurve_deriv (I := I) g₁ V (((Rm2dot (v 0)) (v 1)) (v 2)) (v 3) hVd hPDE₁
  have hmain := hd₂.sub hd₁
  have hval :
      ((g₂ t).inner x (((Rm2dot (v 0)) (v 1)) (v 2)) (v 3) +
          (-2 : Real) * metricRicciAt (I := I) (g₂ t) x
            (fun a : Fin 2 => if a = 0 then V t else v 3)) -
        ((g₁ t).inner x (((Rm2dot (v 0)) (v 1)) (v 2)) (v 3) +
          (-2 : Real) * metricRicciAt (I := I) (g₁ t) x
            (fun a : Fin 2 => if a = 0 then V t else v 3)) =
        gapDot (I := I) (g₁ t) (g₂ t) Rm2dot v := by
    change _ = Tensor0SSpace.eval (gapDot (I := I) (g₁ t) (g₂ t) Rm2dot) v
    rw [gapDot, Tensor0SSpace.eval_sub,
      Tensor0SSpace.eval_smul,
      lowerTri_apply, lowerTri_apply,
      Tensor0SSpace.eval_sub,
      metricDiffAt]
    have hmet : Tensor0SSpace.eval
        (metricTensorField (I := I) (g₁ t) x - metricTensorField (I := I) (g₂ t) x)
        (fun a : Fin 2 => if a = 0 then ((Rm2dot (v 0)) (v 1)) (v 2) else v 3) =
        (g₁ t).inner x (((Rm2dot (v 0)) (v 1)) (v 2)) (v 3) -
          (g₂ t).inner x (((Rm2dot (v 0)) (v 1)) (v 2)) (v 3) := by
      rw [Tensor0SSpace.eval_sub, metField0_eval, metField0_eval]
    rw [hmet, smul_eq_mul]
    have hVt : V t = riemannOp (metricCov (I := I) (g₂ t)) x (v 0) (v 1) (v 2) := rfl
    rw [hVt]
    rw [Tensor0SSpace.eval_eq, Tensor0SSpace.eval_eq]
    ring
  have hfin := hmain.congr_deriv hval
  apply hfin.congr_of_eventuallyEq
  exact Filter.Eventually.of_forall hgap

end Deriv

section LapGap

omit [IsManifold I 2 M] [SigmaCompactSpace M] [I.Boundaryless] in
theorem reLower_rm2Low (g₁ g₂ : SmoothRiemannianMetric I M)
    (P : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 4) (x : M)
    (hP : P x = CovariantDerivative.riemannCurvature04At (I := I) g₁ (metricCov (I := I) g₂)
      (metricCov_smooth (I := I) g₂) x) :
    reLower (I := I) g₂ g₁ P x = metricRm04At (I := I) g₂ x := by
  classical
  refine ContinuousMultilinearMap.ext fun tail => ?_
  change Tensor0SSpace.eval (reLower (I := I) g₂ g₁ P x) tail =
    Tensor0SSpace.eval (metricRm04At (I := I) g₂ x) tail
  have hl3 : (Fin.last 3 : Fin 4) = (3 : Fin 4) := rfl
  have hupd : Function.update tail (Fin.last 3)
      (sharpFlat (I := I) g₂ g₁ x (tail (Fin.last 3))) =
      vec4 (I := I) (tail 0) (tail 1) (tail 2)
        (sharpFlat (I := I) g₂ g₁ x (tail (Fin.last 3))) := by
    funext i
    fin_cases i <;> simp [vec4, Function.update]
  have htail : tail = vec4 (I := I) (tail 0) (tail 1) (tail 2) (tail (Fin.last 3)) := by
    funext i
    fin_cases i <;> simp [vec4, hl3]
  rw [reLower_apply (I := I) g₂ g₁ P x tail, hP, hupd]
  have hmix := rm04mix_inner (I := I) g₁ g₂ x (tail 0) (tail 1) (tail 2)
    (sharpFlat (I := I) g₂ g₁ x (tail (Fin.last 3)))
  change Tensor0SSpace.eval
      (CovariantDerivative.riemannCurvature04At (I := I) g₁ (metricCov (I := I) g₂)
        (metricCov_smooth (I := I) g₂) x)
      (vec4 (I := I) (tail 0) (tail 1) (tail 2)
        (sharpFlat (I := I) g₂ g₁ x (tail (Fin.last 3)))) = _ at hmix
  rw [hmix, inner_sharpFlat]
  conv_rhs => rw [htail]
  have hmetric := metricRm04At_inner (I := I) g₂ x (tail 0) (tail 1) (tail 2)
    (tail (Fin.last 3))
  change Tensor0SSpace.eval (metricRm04At (I := I) g₂ x)
      (vec4 (I := I) (tail 0) (tail 1) (tail 2) (tail (Fin.last 3))) = _ at hmetric
  rw [hmetric]

omit [I.Boundaryless] in
omit [IsManifold I 2 M] [CompleteSpace E] [BoundarylessManifold I M] in
omit [SigmaCompactSpace M] in
theorem lapGap_eq (g₁ g₂ : SmoothRiemannianMetric I M)
    (P : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 4) :
    roughLap0SField (I := I) g₁ (reLower (I := I) g₂ g₁ P - P) =
      (reLower (I := I) g₂ g₁ (roughLap0SField (I := I) g₁ P) -
          roughLap0SField (I := I) g₁ P) +
        (covDiv0SField (I := I) g₁
            (reLowerPair (I := I) g₁ P
              (lapDiffFlux (I := I) g₁ g₂ (metricTensorField (I := I) g₂))) +
          metricTraceFirstTwoField (I := I) (M := M) (s := 4) g₁
            (reLowerPair (I := I) g₁ (metricNabla0S (I := I) g₁ P)
              (lapDiffFlux (I := I) g₁ g₂ (metricTensorField (I := I) g₂)))) := by
  have h := lapComm_reLower_eq (I := I) g₂ g₁ (k := 3) P
  rw [nabla1_metric2 (I := I) g₁ g₂] at h
  have h' : roughLap0SField (I := I) g₁ (reLower (I := I) g₂ g₁ P) =
      reLower (I := I) g₂ g₁ (roughLap0SField (I := I) g₁ P) +
        (covDiv0SField (I := I) g₁
            (reLowerPair (I := I) g₁ P
              (lapDiffFlux (I := I) g₁ g₂ (metricTensorField (I := I) g₂))) +
          metricTraceFirstTwoField (I := I) (M := M) (s := 4) g₁
            (reLowerPair (I := I) g₁ (metricNabla0S (I := I) g₁ P)
              (lapDiffFlux (I := I) g₁ g₂ (metricTensorField (I := I) g₂)))) := by
    rw [← h]; abel
  rw [roughLap0SField_sub, h']
  abel

end LapGap

section Rm2Speed

variable {Idx : Type*} [Fintype Idx]

def uhlRm2Vec (g : Real -> SmoothRiemannianMetric I M)
    (basisAt : (y : M) -> Module.Basis Idx Real (TangentSpace I y))
    (Rm04 roughLapRm04 B : FourComp M Idx) (ricciOneUp : MatrixComp M Idx)
    (t : Real) (y : M) :
    TangentSpace I y →L[Real] TangentSpace I y →L[Real] TangentSpace I y →L[Real]
      TangentSpace I y :=
  quadOfComp (I := I) (basisAt y)
    (fun i j k l => (basisAt y).repr
      (uhlRaisedDeriv (I := I) g basisAt Rm04 roughLapRm04 B ricciOneUp t y i j k) l)

omit [I.Boundaryless] [IsManifold I 2 M] [SigmaCompactSpace M] in
theorem uhlRm2_deriv
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (g : Real -> SmoothRiemannianMetric I M)
    (basisAt : (y : M) -> Module.Basis Idx Real (TangentSpace I y))
    (Rm04 roughLapRm04 B : FourComp M Idx) (ricciOneUp : MatrixComp M Idx)
    {a b : Real} (hreg : Set.Ioo a b ⊆ D.regular)
    (hev : Riemann04BTensorWithRicciDriftEvolutionInFrameOn (D := D)
      Rm04 roughLapRm04 B ricciOneUp)
    (hreal : ∀ (r : Real) (y : M) (i j k l : Idx),
      Rm04 r y i j k l =
        metricRm04At (I := I) (g r) y
          (vec4 (I := I) (basisAt y i) (basisAt y j) (basisAt y k) (basisAt y l)))
    (hcont : ∀ t ∈ Set.Ioo a b, ∀ (y : M) (i j k : Idx),
      ContinuousWithinAt
        (fun r : Real =>
          riemannOp (metricCov (I := I) (g r)) y (basisAt y i) (basisAt y j) (basisAt y k))
        D.carrier t)
    (hPDE : ∀ t ∈ Set.Ioo a b, ∀ (y : M) (U W : TangentSpace I y),
      HasDerivWithinAt (fun r : Real => (g r).inner y U W)
        ((-2 : Real) * metricRicciAt (I := I) (g t) y
          (fun q : Fin 2 => if q = 0 then U else W)) D.carrier t)
    {t : Real} (ht : t ∈ Set.Ioo a b) (y : M) (X Y Z : TangentSpace I y) :
    HasDerivAt (fun r : Real => riemannOp (metricCov (I := I) (g r)) y X Y Z)
      (((uhlRm2Vec (I := I) g basisAt Rm04 roughLapRm04 B ricciOneUp t y X) Y) Z) t := by
  have hnhds : D.carrier ∈ 𝓝 t := D.regular_mem_nhds (hreg ht)
  refine vec3_deriv_basis (I := I)
    (fun r : Real => riemannOp (metricCov (I := I) (g r)) y) (basisAt y) _ ?_ X Y Z
  intro i j k
  have hval :
      ((uhlRm2Vec (I := I) g basisAt Rm04 roughLapRm04 B ricciOneUp t y (basisAt y i))
          (basisAt y j)) (basisAt y k) =
        uhlRaisedDeriv (I := I) g basisAt Rm04 roughLapRm04 B ricciOneUp t y i j k :=
    quadOfComp_vec (I := I) (basisAt y) _ i j k
  rw [hval]
  have h := rmVecComp_deriv (I := I) (D := D) g (basisAt y)
    Rm04 roughLapRm04 B ricciOneUp (metricRicciAt (I := I) (g t) y) hev
    ⟨t, hreg ht⟩ i j k (hcont t ht y i j k) (hPDE t ht y) (fun r l => hreal r y i j k l)
  exact h.hasDerivAt hnhds

end Rm2Speed

section

variable {Idx : Type*} [Fintype Idx]

def sdecFlux (g₁ g₂ : SmoothRiemannianMetric I M)
    (Tf₂ P : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 4) :
    Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 5 :=
  lapDiffFlux (I := I) g₁ g₂ Tf₂ -
    reLowerPair (I := I) g₁ P (lapDiffFlux (I := I) g₁ g₂ (metricTensorField (I := I) g₂))

def sdecRem (g₁ g₂ : SmoothRiemannianMetric I M) {x : M}
    (P : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 4)
    (b : Module.Basis Idx Real (TangentSpace I x))
    (R₀ : Idx -> Idx -> Idx -> Idx -> Real)
    (Rm2dot : TangentSpace I x →L[Real] TangentSpace I x →L[Real] TangentSpace I x →L[Real]
      TangentSpace I x) :
    Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 4 x :=
  lowOfComp (I := I) g₁ b R₀ + gapDot (I := I) g₁ g₂ Rm2dot -
      (reLower (I := I) g₂ g₁ (roughLap0SField (I := I) g₁ P) -
        roughLap0SField (I := I) g₁ P) x -
    metricTraceFirstTwoField (I := I) (M := M) (s := 4) g₁
      (reLowerPair (I := I) g₁ (metricNabla0S (I := I) g₁ P)
        (lapDiffFlux (I := I) g₁ g₂ (metricTensorField (I := I) g₂))) x

omit [I.Boundaryless] in
omit [IsManifold I 2 M] in
omit [SigmaCompactSpace M] in
private theorem sdec_core
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (g₁ g₂ : Real -> SmoothRiemannianMetric I M)
    (basisAt : (y : M) -> Module.Basis Idx Real (TangentSpace I y))
    (Rm04₁ roughLapRm04₁ B₁ : FourComp M Idx) (ricciOneUp₁ : MatrixComp M Idx)
    (Rm04₂ roughLapRm04₂ B₂ : FourComp M Idx) (ricciOneUp₂ : MatrixComp M Idx)
    (Tf₁ Tf₂ Sfield : Real -> Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 4)
    {a b : Real} (hreg : Set.Ioo a b ⊆ D.regular)
    (hev₁ : Riemann04BTensorWithRicciDriftEvolutionInFrameOn (D := D)
      Rm04₁ roughLapRm04₁ B₁ ricciOneUp₁)
    (hev₂ : Riemann04BTensorWithRicciDriftEvolutionInFrameOn (D := D)
      Rm04₂ roughLapRm04₂ B₂ ricciOneUp₂)
    (hreal₁ : ∀ (r : Real) (y : M) (i j k l : Idx),
      Rm04₁ r y i j k l =
        metricRm04At (I := I) (g₁ r) y
          (vec4 (I := I) (basisAt y i) (basisAt y j) (basisAt y k) (basisAt y l)))
    (hreal₂ : ∀ (r : Real) (y : M) (i j k l : Idx),
      Rm04₂ r y i j k l =
        metricRm04At (I := I) (g₂ r) y
          (vec4 (I := I) (basisAt y i) (basisAt y j) (basisAt y k) (basisAt y l)))
    (hcont₁ : ∀ t ∈ Set.Ioo a b, ∀ (y : M) (i j k : Idx),
      ContinuousWithinAt
        (fun r : Real =>
          riemannOp (metricCov (I := I) (g₁ r)) y (basisAt y i) (basisAt y j) (basisAt y k))
        D.carrier t)
    (hcont₂ : ∀ t ∈ Set.Ioo a b, ∀ (y : M) (i j k : Idx),
      ContinuousWithinAt
        (fun r : Real =>
          riemannOp (metricCov (I := I) (g₂ r)) y (basisAt y i) (basisAt y j) (basisAt y k))
        D.carrier t)
    (hPDE₁ : ∀ t ∈ Set.Ioo a b, ∀ (y : M) (U W : TangentSpace I y),
      HasDerivWithinAt (fun r : Real => (g₁ r).inner y U W)
        ((-2 : Real) * metricRicciAt (I := I) (g₁ t) y
          (fun q : Fin 2 => if q = 0 then U else W)) D.carrier t)
    (hPDE₂ : ∀ t ∈ Set.Ioo a b, ∀ (y : M) (U W : TangentSpace I y),
      HasDerivWithinAt (fun r : Real => (g₂ r).inner y U W)
        ((-2 : Real) * metricRicciAt (I := I) (g₂ t) y
          (fun q : Fin 2 => if q = 0 then U else W)) D.carrier t)
    (hT₁ : ∀ t ∈ Set.Ioo a b, ∀ y : M, Tf₁ t y = metricRm04At (I := I) (g₁ t) y)
    (hT₂ : ∀ t ∈ Set.Ioo a b, ∀ y : M, Tf₂ t y = metricRm04At (I := I) (g₂ t) y)
    (hcar : ∀ t ∈ Set.Ioo a b, ∀ y : M, Sfield t y = rmDiffLowAt (I := I) (g₁ t) (g₂ t) y)
    (hL₁ : ∀ t ∈ Set.Ioo a b, ∀ (y : M) (i j k l : Idx),
      roughLapRm04₁ t y i j k l =
        roughLap0SField (I := I) (g₁ t) (Tf₁ t) y
          (frameVec4 (I := I) (fun m z => basisAt z m) y i j k l))
    (hL₂ : ∀ t ∈ Set.Ioo a b, ∀ (y : M) (i j k l : Idx),
      roughLapRm04₂ t y i j k l =
        roughLap0SField (I := I) (g₂ t) (Tf₂ t) y
          (frameVec4 (I := I) (fun m z => basisAt z m) y i j k l)) :
    ∀ t ∈ Set.Ioo a b, ∀ x : M,
      rmDiffDot (I := I) g₁ g₂
          (uhlRmDiffSpeed (I := I) g₁ g₂ basisAt Rm04₁ roughLapRm04₁ B₁ ricciOneUp₁
            Rm04₂ roughLapRm04₂ B₂ ricciOneUp₂ t) t x =
        roughLap0SField (I := I) (g₁ t) (Sfield t) x +
          covDiv0SField (I := I) (g₁ t)
            (sdecFlux (I := I) (g₁ t) (g₂ t) (Tf₂ t) (Tf₁ t - Sfield t)) x +
          sdecRem (I := I) (g₁ t) (g₂ t) (Tf₁ t - Sfield t) (basisAt x)
            (rmDotRem (I := I) (g₁ t) (g₂ t) (Tf₂ t) Rm04₁ Rm04₂ B₁ B₂
              ricciOneUp₁ ricciOneUp₂ (fun m z => basisAt z m) t x)
            (uhlRm2Vec (I := I) g₂ basisAt Rm04₂ roughLapRm04₂ B₂ ricciOneUp₂ t x) := by
  classical
  intro t ht x
  have hnhds : D.carrier ∈ 𝓝 t := D.regular_mem_nhds (hreg ht)
  set P : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
    (n := (∞ : WithTop ℕ∞)) 4 := Tf₁ t - Sfield t with hPdef
  have hPreal : ∀ y : M, P y =
      CovariantDerivative.riemannCurvature04At (I := I) (g₁ t) (metricCov (I := I) (g₂ t))
        (metricCov_smooth (I := I) (g₂ t)) y := by
    intro y
    have hval : P y = Tf₁ t y - Sfield t y := rfl
    rw [hval, hT₁ t ht y, hcar t ht y, ← rm2Low_eq_sub]
  have hRl : reLower (I := I) (g₂ t) (g₁ t) P = Tf₂ t := by
    refine DFunLike.ext _ _ fun y => ?_
    rw [reLower_rm2Low (I := I) (g₁ t) (g₂ t) P y (hPreal y)]
    exact (hT₂ t ht y).symm
  have hsplit : Tf₁ t - Tf₂ t = Sfield t - (reLower (I := I) (g₂ t) (g₁ t) P - P) := by
    rw [hRl, hPdef]; abel
  have hlapD : roughLap0SField (I := I) (g₁ t) (Tf₁ t - Tf₂ t) =
      roughLap0SField (I := I) (g₁ t) (Sfield t) -
        roughLap0SField (I := I) (g₁ t) (reLower (I := I) (g₂ t) (g₁ t) P - P) := by
    rw [hsplit, roughLap0SField_sub]
  have hlapG := lapGap_eq (I := I) (g₁ t) (g₂ t) P
  refine ContinuousMultilinearMap.toMultilinearMap_injective
    (Module.Basis.ext_multilinear (fun _ : Fin 4 => basisAt x) fun w => ?_)
  have hw : (fun p : Fin 4 => (basisAt x) (w p)) =
      frameVec4 (I := I) (fun m z => basisAt z m) x (w 0) (w 1) (w 2) (w 3) := by
    funext p
    fin_cases p <;> simp [frameVec4, vec4]
  simp only [hw]
  set i : Idx := w 0 with hi
  set j : Idx := w 1 with hj
  set k : Idx := w 2 with hk
  set l : Idx := w 3 with hl
  set v : Fin 4 -> TangentSpace I x :=
    frameVec4 (I := I) (fun m z => basisAt z m) x i j k l with hvdef
  have hvv : v = vec4 (I := I) (basisAt x i) (basisAt x j) (basisAt x k) (basisAt x l) := rfl
  have hPDE₁' : ∀ X Y : TangentSpace I x,
      HasDerivAt (fun r : Real => (g₁ r).inner x X Y)
        ((-2 : Real) * metricRicciAt (I := I) (g₁ t) x
          (fun q : Fin 2 => if q = 0 then X else Y)) t :=
    fun X Y => (hPDE₁ t ht x X Y).hasDerivAt hnhds
  have hPDE₂' : ∀ X Y : TangentSpace I x,
      HasDerivAt (fun r : Real => (g₂ r).inner x X Y)
        ((-2 : Real) * metricRicciAt (I := I) (g₂ t) x
          (fun q : Fin 2 => if q = 0 then X else Y)) t :=
    fun X Y => (hPDE₂ t ht x X Y).hasDerivAt hnhds
  have hrm := rm_of_uhlenbeck (I := I) (D := D) g₁ g₂ basisAt
    Rm04₁ roughLapRm04₁ B₁ ricciOneUp₁ Rm04₂ roughLapRm04₂ B₂ ricciOneUp₂
    hreg hev₁ hev₂ hreal₁ hreal₂ hcont₁ hcont₂ hPDE₁ hPDE₂ t ht x
  have hS := rmDiffLow_hasDerivAt (I := I) g₁ g₂
    (uhlRmDiffSpeed (I := I) g₁ g₂ basisAt Rm04₁ roughLapRm04₁ B₁ ricciOneUp₁
      Rm04₂ roughLapRm04₂ B₂ ricciOneUp₂ t) hPDE₁' hrm v
  have hD0 := rmDiffComp_deriv (I := I) (D := D) (g₁ t) (g₂ t) (Tf₁ t) (Tf₂ t)
    Rm04₁ Rm04₂ roughLapRm04₁ roughLapRm04₂ B₁ B₂ ricciOneUp₁ ricciOneUp₂
    (fun m z => basisAt z m) hev₁ hev₂ ⟨t, hreg ht⟩ x i j k l
    (hL₁ t ht x i j k l) (hL₂ t ht x i j k l)
  have hfunD : (fun r : Real => Rm04₁ r x i j k l - Rm04₂ r x i j k l) =
      (fun r : Real =>
        (metricRm04At (I := I) (g₁ r) x - metricRm04At (I := I) (g₂ r) x) v) := by
    funext r
    rw [hreal₁ r x i j k l, hreal₂ r x i j k l, hvv,
      Tensor0SSpace.sub_apply (I := I) 4 x _ _ _]
  rw [hfunD] at hD0
  have hD := hD0.hasDerivAt hnhds
  have hRm2 : ∀ X Y Z : TangentSpace I x,
      HasDerivAt (fun r : Real => riemannOp (metricCov (I := I) (g₂ r)) x X Y Z)
        (((uhlRm2Vec (I := I) g₂ basisAt Rm04₂ roughLapRm04₂ B₂ ricciOneUp₂ t x X) Y) Z) t :=
    fun X Y Z => uhlRm2_deriv (I := I) (D := D) g₂ basisAt Rm04₂ roughLapRm04₂ B₂ ricciOneUp₂
      hreg hev₂ hreal₂ hcont₂ hPDE₂ ht x X Y Z
  have hG := gap_deriv (I := I) g₁ g₂
    (uhlRm2Vec (I := I) g₂ basisAt Rm04₂ roughLapRm04₂ B₂ ricciOneUp₂ t x)
    hPDE₁' hPDE₂' hRm2 v
  have hfunS : (fun r : Real =>
      Tensor0SSpace.eval (rmDiffLowAt (I := I) (g₁ r) (g₂ r) x) v) =
      (fun r : Real =>
        Tensor0SSpace.eval
            (metricRm04At (I := I) (g₁ r) x - metricRm04At (I := I) (g₂ r) x) v +
          Tensor0SSpace.eval (gapAt (I := I) (g₁ r) (g₂ r) x) v) := by
    funext r
    have hsplit := rmDiffLow_split (I := I) (g₁ r) (g₂ r) x v
    change Tensor0SSpace.eval (rmDiffLowAt (I := I) (g₁ r) (g₂ r) x) v =
      Tensor0SSpace.eval
          (metricRm04At (I := I) (g₁ r) x - metricRm04At (I := I) (g₂ r) x) v +
        Tensor0SSpace.eval (gapAt (I := I) (g₁ r) (g₂ r) x) v at hsplit
    exact hsplit
  rw [hfunS] at hS
  have huniq := hS.unique (hD.add hG)
  have e1 : roughLap0SField (I := I) (g₁ t) (Tf₁ t - Tf₂ t) x v =
      roughLap0SField (I := I) (g₁ t) (Sfield t) x v -
        roughLap0SField (I := I) (g₁ t) (reLower (I := I) (g₂ t) (g₁ t) P - P) x v := by
    rw [hlapD]
    exact fieldSub_eval (I := I) _ _ x v
  have e2 : roughLap0SField (I := I) (g₁ t) (reLower (I := I) (g₂ t) (g₁ t) P - P) x v =
      (reLower (I := I) (g₂ t) (g₁ t) (roughLap0SField (I := I) (g₁ t) P) -
          roughLap0SField (I := I) (g₁ t) P) x v +
        (covDiv0SField (I := I) (g₁ t)
            (reLowerPair (I := I) (g₁ t) P
              (lapDiffFlux (I := I) (g₁ t) (g₂ t) (metricTensorField (I := I) (g₂ t)))) x v +
          metricTraceFirstTwoField (I := I) (M := M) (s := 4) (g₁ t)
            (reLowerPair (I := I) (g₁ t) (metricNabla0S (I := I) (g₁ t) P)
              (lapDiffFlux (I := I) (g₁ t) (g₂ t) (metricTensorField (I := I) (g₂ t)))) x v) := by
    rw [hlapG, fieldAdd_eval, fieldAdd_eval]
  have e3 : covDiv0SField (I := I) (g₁ t)
        (sdecFlux (I := I) (g₁ t) (g₂ t) (Tf₂ t) P) x v =
      covDiv0SField (I := I) (g₁ t) (lapDiffFlux (I := I) (g₁ t) (g₂ t) (Tf₂ t)) x v -
        covDiv0SField (I := I) (g₁ t)
          (reLowerPair (I := I) (g₁ t) P
            (lapDiffFlux (I := I) (g₁ t) (g₂ t) (metricTensorField (I := I) (g₂ t)))) x v := by
    rw [sdecFlux, covDiv0SField_sub]
    exact fieldSub_eval (I := I) _ _ x v
  have e4 : sdecRem (I := I) (g₁ t) (g₂ t) P (basisAt x)
        (rmDotRem (I := I) (g₁ t) (g₂ t) (Tf₂ t) Rm04₁ Rm04₂ B₁ B₂
          ricciOneUp₁ ricciOneUp₂ (fun m z => basisAt z m) t x)
        (uhlRm2Vec (I := I) g₂ basisAt Rm04₂ roughLapRm04₂ B₂ ricciOneUp₂ t x) v =
      rmDotRem (I := I) (g₁ t) (g₂ t) (Tf₂ t) Rm04₁ Rm04₂ B₁ B₂
          ricciOneUp₁ ricciOneUp₂ (fun m z => basisAt z m) t x i j k l +
        gapDot (I := I) (g₁ t) (g₂ t)
          (uhlRm2Vec (I := I) g₂ basisAt Rm04₂ roughLapRm04₂ B₂ ricciOneUp₂ t x) v -
        (reLower (I := I) (g₂ t) (g₁ t) (roughLap0SField (I := I) (g₁ t) P) -
          roughLap0SField (I := I) (g₁ t) P) x v -
        metricTraceFirstTwoField (I := I) (M := M) (s := 4) (g₁ t)
          (reLowerPair (I := I) (g₁ t) (metricNabla0S (I := I) (g₁ t) P)
            (lapDiffFlux (I := I) (g₁ t) (g₂ t) (metricTensorField (I := I) (g₂ t)))) x v := by
    change Tensor0SSpace.eval
      (sdecRem (I := I) (g₁ t) (g₂ t) P (basisAt x)
        (rmDotRem (I := I) (g₁ t) (g₂ t) (Tf₂ t) Rm04₁ Rm04₂ B₁ B₂
          ricciOneUp₁ ricciOneUp₂ (fun m z => basisAt z m) t x)
        (uhlRm2Vec (I := I) g₂ basisAt Rm04₂ roughLapRm04₂ B₂ ricciOneUp₂ t x)) v = _
    rw [sdecRem, Tensor0SSpace.eval_sub,
      Tensor0SSpace.eval_sub, Tensor0SSpace.eval_add, hvv, lowOfComp_eval]
    simp only [Tensor0SSpace.eval_eq]
  have e3' : Tensor0SSpace.eval
        (covDiv0SField (I := I) (g₁ t)
          (sdecFlux (I := I) (g₁ t) (g₂ t) (Tf₂ t) P) x) v =
      Tensor0SSpace.eval
          (covDiv0SField (I := I) (g₁ t)
            (lapDiffFlux (I := I) (g₁ t) (g₂ t) (Tf₂ t)) x) v -
        Tensor0SSpace.eval
          (covDiv0SField (I := I) (g₁ t)
            (reLowerPair (I := I) (g₁ t) P
              (lapDiffFlux (I := I) (g₁ t) (g₂ t)
                (metricTensorField (I := I) (g₂ t)))) x) v := by
    change covDiv0SField (I := I) (g₁ t)
        (sdecFlux (I := I) (g₁ t) (g₂ t) (Tf₂ t) P) x v = _
    exact e3
  have e4' : Tensor0SSpace.eval
        (sdecRem (I := I) (g₁ t) (g₂ t) P (basisAt x)
          (rmDotRem (I := I) (g₁ t) (g₂ t) (Tf₂ t) Rm04₁ Rm04₂ B₁ B₂
            ricciOneUp₁ ricciOneUp₂ (fun m z => basisAt z m) t x)
          (uhlRm2Vec (I := I) g₂ basisAt Rm04₂ roughLapRm04₂ B₂ ricciOneUp₂ t x)) v =
      rmDotRem (I := I) (g₁ t) (g₂ t) (Tf₂ t) Rm04₁ Rm04₂ B₁ B₂
          ricciOneUp₁ ricciOneUp₂ (fun m z => basisAt z m) t x i j k l +
        Tensor0SSpace.eval
          (gapDot (I := I) (g₁ t) (g₂ t)
            (uhlRm2Vec (I := I) g₂ basisAt Rm04₂ roughLapRm04₂ B₂ ricciOneUp₂ t x)) v -
        Tensor0SSpace.eval
          ((reLower (I := I) (g₂ t) (g₁ t) (roughLap0SField (I := I) (g₁ t) P) -
            roughLap0SField (I := I) (g₁ t) P) x) v -
        Tensor0SSpace.eval
          (metricTraceFirstTwoField (I := I) (M := M) (s := 4) (g₁ t)
            (reLowerPair (I := I) (g₁ t) (metricNabla0S (I := I) (g₁ t) P)
              (lapDiffFlux (I := I) (g₁ t) (g₂ t)
                (metricTensorField (I := I) (g₂ t)))) x) v := by
    change sdecRem (I := I) (g₁ t) (g₂ t) P (basisAt x)
        (rmDotRem (I := I) (g₁ t) (g₂ t) (Tf₂ t) Rm04₁ Rm04₂ B₁ B₂
          ricciOneUp₁ ricciOneUp₂ (fun m z => basisAt z m) t x)
        (uhlRm2Vec (I := I) g₂ basisAt Rm04₂ roughLapRm04₂ B₂ ricciOneUp₂ t x) v = _
    exact e4
  change Tensor0SSpace.eval
      (rmDiffDot (I := I) g₁ g₂
        (uhlRmDiffSpeed (I := I) g₁ g₂ basisAt Rm04₁ roughLapRm04₁ B₁ ricciOneUp₁
          Rm04₂ roughLapRm04₂ B₂ ricciOneUp₂ t) t x) v =
    Tensor0SSpace.eval
      (roughLap0SField (I := I) (g₁ t) (Sfield t) x +
        covDiv0SField (I := I) (g₁ t)
          (sdecFlux (I := I) (g₁ t) (g₂ t) (Tf₂ t) P) x +
        sdecRem (I := I) (g₁ t) (g₂ t) P (basisAt x)
          (rmDotRem (I := I) (g₁ t) (g₂ t) (Tf₂ t) Rm04₁ Rm04₂ B₁ B₂
            ricciOneUp₁ ricciOneUp₂ (fun m z => basisAt z m) t x)
          (uhlRm2Vec (I := I) g₂ basisAt Rm04₂ roughLapRm04₂ B₂ ricciOneUp₂ t x)) v
  rw [Tensor0SSpace.eval_add, Tensor0SSpace.eval_add,
    e3', e4']
  rw [huniq, e1, e2]
  simp only [Tensor0SSpace.eval_eq]
  rw [← hvdef]
  ring

def sdecUflux (g₁ g₂ : Real -> SmoothRiemannianMetric I M)
    (Tf₁ Tf₂ Sfield : Real -> Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 4) (t : Real) :
    Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 5 :=
  sdecFlux (I := I) (g₁ t) (g₂ t) (Tf₂ t) (Tf₁ t - Sfield t)

def sdecRemFam (g₁ g₂ : Real -> SmoothRiemannianMetric I M)
    (basisAt : (y : M) -> Module.Basis Idx Real (TangentSpace I y))
    (Rm04₁ B₁ : FourComp M Idx) (ricciOneUp₁ : MatrixComp M Idx)
    (Rm04₂ roughLapRm04₂ B₂ : FourComp M Idx) (ricciOneUp₂ : MatrixComp M Idx)
    (Tf₁ Tf₂ Sfield : Real -> Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 4) (t : Real) (x : M) :
    Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 4 x :=
  sdecRem (I := I) (g₁ t) (g₂ t) (Tf₁ t - Sfield t) (basisAt x)
    (rmDotRem (I := I) (g₁ t) (g₂ t) (Tf₂ t) Rm04₁ Rm04₂ B₁ B₂
      ricciOneUp₁ ricciOneUp₂ (fun m z => basisAt z m) t x)
    (uhlRm2Vec (I := I) g₂ basisAt Rm04₂ roughLapRm04₂ B₂ ricciOneUp₂ t x)

end

end NormedBase

section Bundle

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace Real E]
variable [FiniteDimensional Real E]
variable [NeZero (Module.finrank Real E)]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [IsManifold I 1 M] [IsManifold I 2 M]
variable [CompleteSpace E] [SigmaCompactSpace M] [T2Space M]
variable [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
variable {Idx : Type*} [Fintype Idx]

omit [NeZero (Module.finrank ℝ E)] [IsManifold I 2 M] [CompactSpace M] in
omit [SigmaCompactSpace M] in
theorem sdec_of_uhlenbeck
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (g₁ g₂ : Real -> SmoothRiemannianMetric I M)
    (basisAt : (y : M) -> Module.Basis Idx Real (TangentSpace I y))
    (Rm04₁ roughLapRm04₁ B₁ : FourComp M Idx) (ricciOneUp₁ : MatrixComp M Idx)
    (Rm04₂ roughLapRm04₂ B₂ : FourComp M Idx) (ricciOneUp₂ : MatrixComp M Idx)
    (Tf₁ Tf₂ Sfield : Real -> Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 4)
    {a b : Real} (hreg : Set.Ioo a b ⊆ D.regular)
    (hev₁ : Riemann04BTensorWithRicciDriftEvolutionInFrameOn (D := D)
      Rm04₁ roughLapRm04₁ B₁ ricciOneUp₁)
    (hev₂ : Riemann04BTensorWithRicciDriftEvolutionInFrameOn (D := D)
      Rm04₂ roughLapRm04₂ B₂ ricciOneUp₂)
    (hreal₁ : ∀ (r : Real) (y : M) (i j k l : Idx),
      Rm04₁ r y i j k l =
        metricRm04At (I := I) (g₁ r) y
          (vec4 (I := I) (basisAt y i) (basisAt y j) (basisAt y k) (basisAt y l)))
    (hreal₂ : ∀ (r : Real) (y : M) (i j k l : Idx),
      Rm04₂ r y i j k l =
        metricRm04At (I := I) (g₂ r) y
          (vec4 (I := I) (basisAt y i) (basisAt y j) (basisAt y k) (basisAt y l)))
    (hcont₁ : ∀ t ∈ Set.Ioo a b, ∀ (y : M) (i j k : Idx),
      ContinuousWithinAt
        (fun r : Real =>
          riemannOp (metricCov (I := I) (g₁ r)) y (basisAt y i) (basisAt y j) (basisAt y k))
        D.carrier t)
    (hcont₂ : ∀ t ∈ Set.Ioo a b, ∀ (y : M) (i j k : Idx),
      ContinuousWithinAt
        (fun r : Real =>
          riemannOp (metricCov (I := I) (g₂ r)) y (basisAt y i) (basisAt y j) (basisAt y k))
        D.carrier t)
    (hPDE₁ : ∀ t ∈ Set.Ioo a b, ∀ (y : M) (U W : TangentSpace I y),
      HasDerivWithinAt (fun r : Real => (g₁ r).inner y U W)
        ((-2 : Real) * metricRicciAt (I := I) (g₁ t) y
          (fun q : Fin 2 => if q = 0 then U else W)) D.carrier t)
    (hPDE₂ : ∀ t ∈ Set.Ioo a b, ∀ (y : M) (U W : TangentSpace I y),
      HasDerivWithinAt (fun r : Real => (g₂ r).inner y U W)
        ((-2 : Real) * metricRicciAt (I := I) (g₂ t) y
          (fun q : Fin 2 => if q = 0 then U else W)) D.carrier t)
    (hT₁ : ∀ t ∈ Set.Ioo a b, ∀ y : M, Tf₁ t y = metricRm04At (I := I) (g₁ t) y)
    (hT₂ : ∀ t ∈ Set.Ioo a b, ∀ y : M, Tf₂ t y = metricRm04At (I := I) (g₂ t) y)
    (hcar : ∀ t ∈ Set.Ioo a b, ∀ y : M, Sfield t y = rmDiffLowAt (I := I) (g₁ t) (g₂ t) y)
    (hL₁ : ∀ t ∈ Set.Ioo a b, ∀ (y : M) (i j k l : Idx),
      roughLapRm04₁ t y i j k l =
        roughLap0SField (I := I) (g₁ t) (Tf₁ t) y
          (frameVec4 (I := I) (fun m z => basisAt z m) y i j k l))
    (hL₂ : ∀ t ∈ Set.Ioo a b, ∀ (y : M) (i j k l : Idx),
      roughLapRm04₂ t y i j k l =
        roughLap0SField (I := I) (g₂ t) (Tf₂ t) y
          (frameVec4 (I := I) (fun m z => basisAt z m) y i j k l)) :
    ∀ t ∈ Set.Ioo a b, ∀ x : M,
      rmSpeed (I := I) g₁ g₂
          (uhlRmDiffSpeed (I := I) g₁ g₂ basisAt Rm04₁ roughLapRm04₁ B₁ ricciOneUp₁
            Rm04₂ roughLapRm04₂ B₂ ricciOneUp₂) t x =
        roughLap0SField (I := I) (g₁ t) (Sfield t) x +
          covDiv0SField (I := I) (g₁ t)
            (sdecUflux (I := I) g₁ g₂ Tf₁ Tf₂ Sfield t) x +
          sdecRemFam (I := I) g₁ g₂ basisAt Rm04₁ B₁ ricciOneUp₁
            Rm04₂ roughLapRm04₂ B₂ ricciOneUp₂ Tf₁ Tf₂ Sfield t x :=
  sdec_core (I := I) (D := D) g₁ g₂ basisAt Rm04₁ roughLapRm04₁ B₁ ricciOneUp₁
    Rm04₂ roughLapRm04₂ B₂ ricciOneUp₂ Tf₁ Tf₂ Sfield hreg hev₁ hev₂ hreal₁ hreal₂
    hcont₁ hcont₂ hPDE₁ hPDE₂ hT₁ hT₂ hcar hL₁ hL₂

end Bundle

end DifferentialGeometry.PDE.RicciFlow

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Uniqueness/Forward/Algebra/TensorDecomposition.lean ======
