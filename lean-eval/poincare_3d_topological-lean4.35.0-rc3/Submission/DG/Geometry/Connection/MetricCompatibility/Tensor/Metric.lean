-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Metric/RiemannianMetricTensor.lean, DifferentialGeometry/Geometry/Connection/MetricCompatibility/Tensor/Metric.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Analysis.Calculus.ContDiff.CPolynomial
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.LinearAlgebra.Multilinear.FiniteDimensional
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.Alternating.Basic
import Mathlib.RingTheory.Finiteness.Defs
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.VectorBundle.Basic
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.Data.Bundle
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Geometry.Manifold.VectorBundle.Hom
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Contraction
import Mathlib.RingTheory.TensorProduct.Finite
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Topology.Algebra.Module.Equiv
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Idempotent
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Quotient
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Restrict
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.RestrictScalars
import Mathlib.Analysis.Normed.Module.Multilinear.Basic
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.LinearAlgebra.Alternating.Basic
import Mathlib.GroupTheory.Perm.Option
import Mathlib.LinearAlgebra.Alternating.DomCoprod
import Mathlib.GroupTheory.Perm.Finite
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Group
import Mathlib.Analysis.Normed.Module.Alternating.Curry
import Mathlib.LinearAlgebra.Alternating.Uncurry.Fin
import Mathlib.Tactic.Cases
import Mathlib.Topology.FiberBundle.Basic
import Mathlib.Topology.VectorBundle.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.LinearAlgebra.Trace
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Submission.DG.Tensor.RSTensor.Field
import Submission.DG.Tensor.RSTensor.Algebra.Contraction
import Submission.DG.Tensor.RSTensor.Defs
import Submission.DG.Tensor.Multilinear.Bundle.Fiber
import Submission.DG.Tensor.Multilinear.Bundle.Basis
import Submission.DG.Tensor.Alternating.Composition
import Submission.DG.Tensor.Multilinear.Bundle.TensorProduct
import Submission.DG.Tensor.Multilinear.Bundle.Section
import Submission.DG.Tensor.Product.Defs
import Submission.DG.Tensor.Alternating.Curry
import Submission.DG.Bundle.Section
import Submission.DG.Tensor.Multilinear.PredualBasis
import Submission.DG.Geometry.Connection.MetricCompatibility.Defs
import Submission.DG.Tensor.RSTensor.Coordinates.Expansion
import Submission.DG.Geometry.Connection.TensorNabla.Iterated.Basic
import Submission.DG.Bundle.PartialMfderiv.Basic
import Submission.DG.Geometry.Coordinates.Calculus.FixedBaseDerivative

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Metric/RiemannianMetricTensor.lean ======
section


namespace DifferentialGeometry.Tensor.RSTensor
noncomputable section


open _root_.Bundle Manifold DifferentialGeometry.Tensor0SBundle

open scoped Manifold Topology Bundle ContDiff

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
variable (n : WithTop ℕ∞)
variable (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

private noncomputable def to02Tensor_eCLM :
    (E →L[ℝ] ℝ) →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin 1 => E) ℝ :=
  (continuousMultilinearCurryFin1 ℝ E ℝ).symm.toContinuousLinearMap

private noncomputable def to02Tensor_uCLM :
    (E →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin 1 => E) ℝ) →L[ℝ]
      ContinuousMultilinearMap ℝ (fun _ : Fin 2 => E) ℝ :=
  (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin 2 => E) ℝ).symm.toContinuousLinearMap

private noncomputable def to02TensorFiber {x : M}
    (A : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :
    Tensor0SSpace 2 I x :=
  (tensor0SSpaceFiberContinuousLinearEquiv (I := I) 2 x).symm
    ((to02Tensor_eCLM (E := E)).comp A).uncurryLeft

private lemma to02Tensor_trivialization_eq {x₀ x : M}
    (A : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (hx : x ∈ (trivializationAt E (TangentSpace I) x₀).baseSet) :
    (trivializationAt (Tensor0SBundle.Tensor0SModel 2 ℝ E)
      (fun y => Tensor0SBundle.Tensor0SSpace 2 I y) x₀
      ⟨x, to02TensorFiber (I := I) (M := M) A⟩).2
      =
    (to02Tensor_uCLM (E := E)) ((to02Tensor_eCLM (E := E)).comp
      ((trivializationAt (E →L[ℝ] E →L[ℝ] ℝ)
      (fun y => TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) x₀ ⟨x, A⟩).2)) := by
  let e₀ := trivializationAt E (TangentSpace I) x₀
  rw [show to02TensorFiber (I := I) (M := M) A =
      ((to02Tensor_eCLM (E := E)).comp A).uncurryLeft from
    tensor0SSpaceFiberContinuousLinearEquiv_symm_apply (I := I) 2 x _]
  ext m
  change (((e₀.continuousMultilinearMap ℝ 2)
      ⟨x, ((to02Tensor_eCLM (E := E)).comp
        A).uncurryLeft⟩).2) m = _
  rw [_root_.Bundle.Trivialization.continuousMultilinearMap_apply]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ]
  have hx' : x ∈ (trivializationAt (E →L[ℝ] ℝ)
      (fun y => TangentSpace I y →L[ℝ] ℝ) x₀).baseSet := by
    rw [hom_trivializationAt_baseSet]
    exact ⟨hx, by simp⟩
  rw [hom_trivializationAt_apply]
  change (to02Tensor_eCLM (E := E)) (A
      ((Trivialization.symmL ℝ e₀ x) (m 0)))
      (Fin.tail fun i => (Trivialization.symmL ℝ e₀ x) (m i)) =
    (to02Tensor_eCLM (E := E)) (ContinuousLinearMap.inCoordinates E (TangentSpace I) (E →L[ℝ] ℝ)
      (fun y => TangentSpace I y →L[ℝ] ℝ) x₀ x x₀ x
      A (m 0))
      (Fin.tail m)
  change A ((Trivialization.symmL ℝ e₀ x) (m 0))
      ((Trivialization.symmL ℝ e₀ x) (Fin.tail m 0)) =
    ContinuousLinearMap.inCoordinates E (TangentSpace I) (E →L[ℝ] ℝ)
      (fun y => TangentSpace I y →L[ℝ] ℝ) x₀ x x₀ x A (m 0) (Fin.tail m 0)
  rw [inCoordinates_apply_eq₂ hx hx (by simp)]
  dsimp only [e₀]
  simp only [Trivialization.symmL_apply (trivializationAt E (TangentSpace I) x₀) hx,
    Bundle.Trivial.fiberBundle_trivializationAt', Bundle.Trivial.linearMapAt_trivialization,
    LinearMap.id_coe, id_eq]

theorem joint_to02 {S : Set ℝ}
    (A : ∀ p : M × ℝ, TangentSpace I p.1 →L[ℝ] TangentSpace I p.1 →L[ℝ] ℝ)
    (hA : ContMDiffOn (I.prod 𝓘(ℝ, ℝ))
      (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
        p.1 (A p))
      ((Set.univ : Set M) ×ˢ S)) :
    ContMDiffOn (I.prod 𝓘(ℝ, ℝ))
      (I.prod 𝓘(ℝ, Tensor0SBundle.Tensor0SModel 2 ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (Tensor0SBundle.Tensor0SModel 2 ℝ E)
        (E := fun x : M => Tensor0SBundle.Tensor0SSpace 2 I x) p.1
        (((continuousMultilinearCurryFin1 ℝ E ℝ).symm.toContinuousLinearMap.comp
          (A p)).uncurryLeft))
      ((Set.univ : Set M) ×ˢ S) := by
  let := Tensor0SBundle.tensor0SBundleTopology
    (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) 2
  intro p₀ hp₀
  rw [_root_.Bundle.contMDiffWithinAt_totalSpace]
  refine ⟨contMDiffWithinAt_fst, ?_⟩
  let eCLM := to02Tensor_eCLM (E := E)
  let uCLM := to02Tensor_uCLM (E := E)
  have htriv := (_root_.Bundle.contMDiffWithinAt_totalSpace
    (F := E →L[ℝ] E →L[ℝ] ℝ)
    (E := fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)).mp
      (hA p₀ hp₀)
  have hcurried : ContMDiffWithinAt (I.prod 𝓘(ℝ, ℝ))
      𝓘(ℝ, E →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin 1 => E) ℝ) ∞
      (fun p : M × ℝ => eCLM.comp
        ((trivializationAt (E →L[ℝ] E →L[ℝ] ℝ)
          (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
          p₀.1 ⟨p.1, A p⟩).2))
      ((Set.univ : Set M) ×ˢ S) p₀ :=
    (contMDiffWithinAt_const (c := eCLM)).clm_comp htriv.2
  have hconverted : ContMDiffWithinAt (I.prod 𝓘(ℝ, ℝ))
      𝓘(ℝ, Tensor0SBundle.Tensor0SModel 2 ℝ E) ∞
      (fun p : M × ℝ => uCLM (eCLM.comp
        ((trivializationAt (E →L[ℝ] E →L[ℝ] ℝ)
          (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
          p₀.1 ⟨p.1, A p⟩).2)))
      ((Set.univ : Set M) ×ˢ S) p₀ :=
    uCLM.contMDiff.contMDiffAt.comp_contMDiffWithinAt p₀ hcurried
  refine hconverted.congr_of_eventuallyEq ?_ ?_
  · have hbase : ∀ᶠ p : M × ℝ in
        nhdsWithin p₀ ((Set.univ : Set M) ×ˢ S),
        p.1 ∈ (trivializationAt E (TangentSpace I) p₀.1).baseSet :=
      (continuousWithinAt_fst (s := (Set.univ : Set M) ×ˢ S) (p := p₀))
        ((trivializationAt E (TangentSpace I) p₀.1).open_baseSet.mem_nhds
          (mem_baseSet_trivializationAt E (TangentSpace I) p₀.1))
    filter_upwards [hbase] with p hp
    exact to02Tensor_trivialization_eq (I := I) (M := M)
      (A := A p) hp
  · exact to02Tensor_trivialization_eq (I := I) (M := M)
      (A := A p₀) (mem_baseSet_trivializationAt E (TangentSpace I) p₀.1)

def _root_.Bundle.ContMDiffRiemannianMetric.toTensor0S
    {I : ModelWithCorners ℝ E H} {n : WithTop ℕ∞}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I 1 M] [hM : IsManifold I (n + 1) M]
    (g : _root_.Bundle.ContMDiffRiemannianMetric I n E (TangentSpace I : M -> Type _)) :
    Tensor0SBundle.Tensor0SField (𝕜 := ℝ) (E := E) (I := I) (M := M) (n := n) 2 := by
  unfold Tensor0SBundle.Tensor0SField
  letI := Tensor0SBundle.tensor0SBundleTopology
    (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) 2
  let eCLM := to02Tensor_eCLM (E := E)
  let uCLM := to02Tensor_uCLM (E := E)
  let gI := _root_.Bundle.ContMDiffRiemannianMetric.inner g
  exact ⟨fun x => to02TensorFiber (I := I) (M := M) (gI x), by
    rcases hM with ⟨⟩
    let : IsManifold I (n + 1) M := IsManifold.mk
    have := Tensor0SBundle.tensor0SBundle_smooth
      (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) (n := n) 2
    intro x₀
    refine (contMDiffAt_section (F := Tensor0SModel 2 ℝ E)
      (E := fun x : M => Tensor0SSpace 2 I x)
      (s := fun x => to02TensorFiber (I := I) (M := M) (gI x)) x₀).mpr ?_
    have hTriv := (contMDiffAt_section (F := E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun b : M => TangentSpace I b →L[ℝ] TangentSpace I b →L[ℝ] ℝ)
        (s := gI) (x₀ := x₀)).mp (g.contMDiff.contMDiffAt (x := x₀))
    have hCurried :
        ContMDiffAt I 𝓘(ℝ, E →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin 1 => E) ℝ) n
          (fun x => eCLM.comp ((trivializationAt (E →L[ℝ] E →L[ℝ] ℝ)
            (fun b : M => TangentSpace I b →L[ℝ] TangentSpace I b →L[ℝ] ℝ) x₀
            ⟨x, gI x⟩).2)) x₀ := by
      exact (contMDiffAt_const (c := eCLM)).clm_comp hTriv
    refine (uCLM.contMDiffAt.comp x₀ hCurried).congr_of_eventuallyEq ?_
    filter_upwards [(trivializationAt E (TangentSpace I) x₀).open_baseSet.mem_nhds
      (mem_baseSet_trivializationAt E (TangentSpace I) x₀)] with x hx
    exact to02Tensor_trivialization_eq (I := I) (M := M)
      (A := gI x) (x := x) (x₀ := x₀) hx⟩

@[simp]
theorem _root_.Bundle.ContMDiffRiemannianMetric.toTensor0S_apply
    {I : ModelWithCorners ℝ E H} {n : WithTop ℕ∞}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I 1 M] [IsManifold I (n + 1) M]
    (g : _root_.Bundle.ContMDiffRiemannianMetric I n E (TangentSpace I : M -> Type _))
    (x : M) (v : Fin 2 -> TangentSpace I x) :
    g.toTensor0S (I := I) (n := n) x v =
      (_root_.Bundle.ContMDiffRiemannianMetric.inner g) x (v 0) (v 1) := by
  simp only [_root_.Bundle.ContMDiffRiemannianMetric.toTensor0S,
    tensor0SBundleFiber.eq_1, id_eq, Fin.isValue]
  change ((_root_.Bundle.ContMDiffRiemannianMetric.inner g) x (v 0)) (Fin.tail v 0) =
    ((_root_.Bundle.ContMDiffRiemannianMetric.inner g) x (v 0)) (v 1)
  simp [Fin.tail]

end

end DifferentialGeometry.Tensor.RSTensor
end
-- ====== end DifferentialGeometry/Geometry/Metric/RiemannianMetricTensor.lean ======

-- ====== begin DifferentialGeometry/Geometry/Connection/MetricCompatibility/Tensor/Metric.lean ======
section

open DifferentialGeometry.Tensor.RSTensor

set_option autoImplicit false

namespace DifferentialGeometry
namespace Tensor0SBundle

noncomputable section


open scoped Manifold ContDiff BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

def metricTensorField
    [IsManifold I 1 M] [IsManifold I ((∞ : WithTop ℕ∞) + 1) M]
    (g : DifferentialGeometry.SmoothRiemannianMetric I M) :
    Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 2 := by
  let gInf : Bundle.ContMDiffRiemannianMetric I (∞ : WithTop ℕ∞) E
      (TangentSpace I : M -> Type _) :=
    { inner := Bundle.ContMDiffRiemannianMetric.inner g
      symm := g.symm
      pos := g.pos
      isVonNBounded := g.isVonNBounded
      contMDiff := g.contMDiff.of_le (by simp) }
  exact gInf.toTensor0S (I := I) (M := M) (n := (∞ : WithTop ℕ∞))

@[simp]
theorem metricTensorField_apply
    [IsManifold I 1 M] [IsManifold I ((∞ : WithTop ℕ∞) + 1) M]
    (g : DifferentialGeometry.SmoothRiemannianMetric I M) (x : M)
    (v : Fin 2 -> TangentSpace I x) :
    metricTensorField (I := I) g x v = g.inner x (v 0) (v 1) := by
  simp [metricTensorField]

@[simp]
theorem metricTensorField_eval
    [IsManifold I 1 M] [IsManifold I ((∞ : WithTop ℕ∞) + 1) M]
    (g : DifferentialGeometry.SmoothRiemannianMetric I M) (x : M)
    (v : Fin 2 → TangentSpace I x) :
    Tensor0SSpace.eval (metricTensorField (I := I) g x) v = g.inner x (v 0) (v 1) := by
  exact metricTensorField_apply g x v

theorem nabla_metric_eval
    [IsManifold I 1 M] [IsManifold I ((∞ : WithTop ℕ∞) + 1) M]
    (cov : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (g : DifferentialGeometry.SmoothRiemannianMetric I M)
    (hmc : DifferentialGeometry.Geometry.Connection.IsMetricCompatible (I := I) cov g)
    (X : ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M -> Type _))
    (V : Fin 2 -> ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M -> Type _))
    (x : M) :
    (nabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 2 cov X
      (metricTensorField (I := I) g) x)
        (fun a : Fin 2 => V a x) = 0 := by
  classical
  let A : Real :=
    g.inner x ((cov (fun y : M => V 0 y) x) (X x)) (V 1 x)
  let B : Real :=
    g.inner x (V 0 x) ((cov (fun y : M => V 1 y) x) (X x))
  have hV0 : MDiffAt (T% (fun y : M => V 0 y)) x :=
    (V 0).contMDiff.contMDiffAt.mdifferentiableAt (by simp)
  have hV1 : MDiffAt (T% (fun y : M => V 1 y)) x :=
    (V 1).contMDiff.contMDiffAt.mdifferentiableAt (by simp)
  have hmc_apply :=
    DifferentialGeometry.Geometry.Connection.IsMetricCompatible.mvfderiv_inner (I := I) hmc
      (X x) hV0 hV1
  have hderiv :
      mvfderiv (I := I)
          (fun p : M =>
            metricTensorField (I := I) g p (fun a : Fin 2 => V a p))
          x (X x) = A + B := by
    have hderiv' :
        mvfderiv (I := I)
            (fun p : M => g.inner p (V 0 p) (V 1 p)) x (X x) = A + B := by
      simpa [A, B] using hmc_apply
    simpa using hderiv'
  have hsum :
      (∑ a : Fin 2,
        metricTensorField (I := I) g x
          (Function.update (fun b : Fin 2 => V b x) a
            ((cov (fun p : M => V a p) x) (X x)))) = A + B := by
    rw [Fin.sum_univ_two]
    simp [A, B]
  have heval :=
    nabla0SFun_eval_smooth_slots (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) cov X V
      (metricTensorField (I := I) g) x
  rw [heval, hsum, hderiv]
  ring

theorem nabla_metric_zero
    [T2Space M] [IsManifold I 1 M] [IsManifold I ((∞ : WithTop ℕ∞) + 1) M]
    (cov : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (g : DifferentialGeometry.SmoothRiemannianMetric I M)
    (hmc : DifferentialGeometry.Geometry.Connection.IsMetricCompatible (I := I) cov g)
    (X : ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M -> Type _))
    (x : M) :
    nabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 2 cov X
      (metricTensorField (I := I) g) x = 0 := by
  classical
  let basis : Module.Basis (Fin (Module.finrank Real (TangentSpace I x))) Real
      (TangentSpace I x) :=
    Module.finBasis Real (TangentSpace I x)
  apply ext0S_basis (I := I) basis
  intro slots
  let V : Fin 2 -> ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M -> Type _) :=
    fun a =>
      (ContMDiffSection.exists_eq_at
        (I := I) (F := E) (V := TangentSpace I) (n := (⊤ : ℕ∞))
        x (basis (slots a))).choose
  have hV : ∀ a : Fin 2, V a x = basis (slots a) := by
    intro a
    exact
      (ContMDiffSection.exists_eq_at
        (I := I) (F := E) (V := TangentSpace I) (n := (⊤ : ℕ∞))
        x (basis (slots a))).choose_spec
  have hzero := nabla_metric_eval (I := I) cov g hmc X V x
  simp only [component0S_apply]
  convert hzero using 2
  · ext a
    exact (hV a).symm
  · rfl

theorem nabla_zero
    [T2Space M] [IsManifold I 1 M] [IsManifold I 2 M]
    (s : ℕ)
    (cov : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (X : ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M -> Type _))
    (x : M) :
    nabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) s cov X
      (0 : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        (n := (∞ : WithTop ℕ∞)) s) x = 0 := by
  classical
  let basis : Module.Basis (Fin (Module.finrank Real (TangentSpace I x))) Real
      (TangentSpace I x) :=
    Module.finBasis Real (TangentSpace I x)
  apply ext0S_basis (I := I) basis
  intro slots
  let V : Fin s -> ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M -> Type _) :=
    fun a =>
      (ContMDiffSection.exists_eq_at
        (I := I) (F := E) (V := TangentSpace I) (n := (⊤ : ℕ∞))
        x (basis (slots a))).choose
  have hV : ∀ a : Fin s, V a x = basis (slots a) := by
    intro a
    exact
      (ContMDiffSection.exists_eq_at
        (I := I) (F := E) (V := TangentSpace I) (n := (⊤ : ℕ∞))
        x (basis (slots a))).choose_spec
  have hzero :
      (nabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) s cov X
        (0 : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
          (n := (∞ : WithTop ℕ∞)) s) x)
          (fun a : Fin s => V a x) = 0 := by
    have heval :=
      nabla0SFun_eval_smooth_slots (𝕜 := Real) (E := E) (H := H)
        (I := I) (M := M) cov X V
        (0 : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
          (n := (∞ : WithTop ℕ∞)) s) x
    rw [heval]
    change mvfderiv (I := I) (fun _ : M => (0 : Real)) x (X x) -
      ∑ _ : Fin s, (0 : Real) = 0
    simp [mvfderiv]
  simp only [component0S_apply]
  convert hzero using 2
  · ext a
    exact (hV a).symm
  · rfl

theorem zero_realizes_nabla
    [T2Space M] [IsManifold I 1 M] [IsManifold I 2 M]
    (s : ℕ)
    (cov : CovariantDerivative I E (TangentSpace I : M -> Type _)) :
    TotalNabla0SRealizes (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      s cov
      (0 : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        (n := (∞ : WithTop ℕ∞)) s)
      (0 : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        (n := (∞ : WithTop ℕ∞)) (s + 1)) := by
  intro X x slots
  rw [nabla_zero (I := I) s cov X x]
  change (0 : Real) = 0
  rfl

theorem zero_realizes_metric
    [T2Space M] [IsManifold I 1 M] [IsManifold I 2 M]
    [IsManifold I ((∞ : WithTop ℕ∞) + 1) M]
    (cov : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (g : DifferentialGeometry.SmoothRiemannianMetric I M)
    (hmc : DifferentialGeometry.Geometry.Connection.IsMetricCompatible (I := I) cov g) :
    TotalNabla0SRealizes (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      2 cov (metricTensorField (I := I) g)
      (0 : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        (n := (∞ : WithTop ℕ∞)) 3) := by
  intro X x slots
  rw [nabla_metric_zero (I := I) cov g hmc X x]
  change (0 : Real) = 0
  rfl

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
private theorem mvfderiv_mul_real
    {f h : M -> Real} {x : M} (v : TangentSpace I x)
    (hf : MDifferentiableAt I 𝓘(Real, Real) f x)
    (hh : MDifferentiableAt I 𝓘(Real, Real) h x) :
    mvfderiv (I := I) (fun y : M => f y * h y) x v =
      f x * mvfderiv (I := I) h x v +
        mvfderiv (I := I) f x v * h x := by
  have hfun : (fun y : M => f y * h y) = f * h := by
    funext y
    rfl
  rw [hfun]
  have hprod := congrArg (fun L : TangentSpace I x →L[ℝ] ℝ => L v)
    (mvfderiv_mul (I := I) hf hh)
  simpa only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, mul_comm] using hprod

theorem nabla_smul_metric
    [T2Space M] [IsManifold I 1 M] [IsManifold I 2 M]
    [IsManifold I ((∞ : WithTop ℕ∞) + 1) M]
    (cov : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (g : DifferentialGeometry.SmoothRiemannianMetric I M)
    (hmc : DifferentialGeometry.Geometry.Connection.IsMetricCompatible (I := I) cov g)
    (f : M -> Real)
    (hf : ContMDiff I 𝓘(Real, Real) (∞ : WithTop ℕ∞) f)
    (df : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 1)
    (hdf : ∀ x : M, ∀ v : TangentSpace I x,
      df x (fun _ : Fin 1 => v) = mvfderiv (I := I) f x v) :
    TotalNabla0SRealizes (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      2 cov
      (tensor0SFieldSmulByFun (𝕜 := Real) (E := E) (H := H)
        (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) (s := 2)
        f hf (metricTensorField (I := I) g))
      (MultilinearSection.product (𝕜 := Real) (F := E) (IB := I)
        (E := TangentSpace I) (n := (∞ : WithTop ℕ∞)) (s := 1) (q := 2)
        df (metricTensorField (I := I) g)) := by
  intro X x slots
  classical
  let V : Fin 2 -> ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M -> Type _) :=
    fun a =>
      (ContMDiffSection.exists_eq_at
        (I := I) (F := E) (V := TangentSpace I) (n := (⊤ : ℕ∞))
        x (slots a)).choose
  have hV : ∀ a : Fin 2, V a x = slots a := by
    intro a
    exact
      (ContMDiffSection.exists_eq_at
        (I := I) (F := E) (V := TangentSpace I) (n := (⊤ : ℕ∞))
        x (slots a)).choose_spec
  let metricSec : Tensor0SField (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) 2 :=
    metricTensorField (I := I) g
  let mfun : M -> Real := fun y : M => metricSec y (fun a : Fin 2 => V a y)
  have hf_at : MDifferentiableAt I 𝓘(Real, Real) f x :=
    hf.contMDiffAt.mdifferentiableAt (by simp)
  have hm : MDifferentiableAt I 𝓘(Real, Real) mfun x := by
    exact (tensor0SField_eval_smooth_slots_contMDiffAt
      (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      metricSec V x).mdifferentiableAt (by simp)
  have hprod :
      mvfderiv (I := I) (fun y : M => f y * mfun y) x (X x) =
        f x * mvfderiv (I := I) mfun x (X x) +
          mvfderiv (I := I) f x (X x) * mfun x := by
    exact mvfderiv_mul_real (I := I) (f := f) (h := mfun) (X x) hf_at hm
  have hmetricReal :
      TotalNabla0SRealizes (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        2 cov metricSec
        (0 : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
          (n := (∞ : WithTop ℕ∞)) 3) := by
    simpa [metricSec] using zero_realizes_metric (I := I) cov g hmc
  have hmetricEval :=
    TotalNabla0SRealizes.eval_smooth_slots (I := I) hmetricReal X V x
  have hnabla :=
    nabla0SFun_eval_smooth_slots (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) cov X V
      (tensor0SFieldSmulByFun (𝕜 := Real) (E := E) (H := H)
        (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) (s := 2)
        f hf metricSec) x
  have hslots :
      (fun a : Fin 2 => V a x) = slots := by
    funext a
    exact hV a
  have hmetric_zero :
      mvfderiv (I := I) mfun x (X x) -
          ∑ a : Fin 2,
            metricSec x
              (Function.update (fun b : Fin 2 => V b x) a
                ((cov (fun p : M => V a p) x) (X x))) =
        0 := by
    simpa [metricSec, mfun] using hmetricEval.symm
  calc
    (MultilinearSection.product (𝕜 := Real) (F := E) (IB := I)
        (E := TangentSpace I) (n := (∞ : WithTop ℕ∞)) (s := 1) (q := 2)
        df metricSec) x (Fin.cons (X x) slots)
        =
          mvfderiv (I := I) f x (X x) * metricSec x slots := by
          change (Bundle.continuousMultilinearMap.productFun
              (tensor0SSpaceFiberContinuousLinearEquiv (I := I) 1 x (df x))
              (tensor0SSpaceFiberContinuousLinearEquiv (I := I) 2 x (metricSec x)))
                (Fin.cons (X x) slots) =
            mvfderiv (I := I) f x (X x) * metricSec x slots
          rw [Bundle.continuousMultilinearMap.product_fun_apply]
          have hleft :
              Fin.cons (X x) slots ∘ Fin.castAdd 2 =
                fun _ : Fin 1 => X x := by
            funext a
            fin_cases a
            rfl
          have hright :
              Fin.cons (X x) slots ∘ Fin.natAdd 1 = slots := by
            funext a
            fin_cases a <;> rfl
          rw [hleft, hright,
            tensor0SSpaceFiberContinuousLinearEquiv_apply_apply,
            tensor0SSpaceFiberContinuousLinearEquiv_apply_apply,
            hdf x (X x)]
      _ =
          nabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
            2 cov X
            (tensor0SFieldSmulByFun (𝕜 := Real) (E := E) (H := H)
              (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) (s := 2)
              f hf metricSec) x slots := by
          rw [← hslots]
          rw [hnabla]
          have hfun :
              (fun p : M =>
                (tensor0SFieldSmulByFun (𝕜 := Real) (E := E) (H := H)
                    (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) (s := 2)
                    f hf metricSec p) (fun a : Fin 2 => V a p)) =
                fun p : M => f p * mfun p := by
            funext p
            rfl
          have hcorr :
              (∑ a : Fin 2,
                (tensor0SFieldSmulByFun (𝕜 := Real) (E := E) (H := H)
                    (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) (s := 2)
                    f hf metricSec x)
                  (Function.update (fun b : Fin 2 => V b x) a
                    ((cov (fun p : M => V a p) x) (X x)))) =
                ∑ a : Fin 2, f x *
                  metricSec x
                    (Function.update (fun b : Fin 2 => V b x) a
                      ((cov (fun p : M => V a p) x) (X x))) := by
            refine Finset.sum_congr rfl fun a _ => ?_
            rfl
          rw [hfun, hprod, hcorr]
          have hsum :
              (∑ a : Fin 2,
                f x *
                  metricSec x
                    (Function.update (fun b : Fin 2 => V b x) a
                      ((cov (fun p : M => V a p) x) (X x)))) =
                f x *
                  ∑ a : Fin 2,
                    metricSec x
                      (Function.update (fun b : Fin 2 => V b x) a
                        ((cov (fun p : M => V a p) x) (X x))) := by
            rw [Finset.mul_sum]
          rw [hsum]
          have hdm :
              mvfderiv (I := I) mfun x (X x) =
                ∑ a : Fin 2,
                  metricSec x
                    (Function.update (fun b : Fin 2 => V b x) a
                      ((cov (fun p : M => V a p) x) (X x))) := by
            linarith [hmetric_zero]
          rw [show mfun x = metricSec x (fun a : Fin 2 => V a x) from rfl, hdm]
          ring

noncomputable def metricDerivsZero
    [T2Space M] [IsManifold I 1 M] [IsManifold I 2 M]
    [IsManifold I ((∞ : WithTop ℕ∞) + 1) M]
    (cov : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (g : DifferentialGeometry.SmoothRiemannianMetric I M)
    (hmc : DifferentialGeometry.Geometry.Connection.IsMetricCompatible (I := I) cov g) :
    CanonicalSpatialDerivs0S (𝕜 := Real) (E := E) (H := H) (I := I)
      (M := M) cov (metricTensorField (I := I) g) where
  nablaA := 0
  nabla2A := 0
  first := zero_realizes_metric (I := I) cov g hmc
  second := zero_realizes_nabla (I := I) 3 cov

@[simp]
theorem metricDerivsZero_nabla
    [T2Space M] [IsManifold I 1 M] [IsManifold I 2 M]
    [IsManifold I ((∞ : WithTop ℕ∞) + 1) M]
    (cov : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (g : DifferentialGeometry.SmoothRiemannianMetric I M)
    (hmc : DifferentialGeometry.Geometry.Connection.IsMetricCompatible (I := I) cov g)
    (x : M) (slots : Fin 3 -> TangentSpace I x) :
    (metricDerivsZero (I := I) cov g hmc).nablaA x slots = 0 := rfl

@[simp]
theorem metricDerivsZero_nabla2
    [T2Space M] [IsManifold I 1 M] [IsManifold I 2 M]
    [IsManifold I ((∞ : WithTop ℕ∞) + 1) M]
    (cov : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (g : DifferentialGeometry.SmoothRiemannianMetric I M)
    (hmc : DifferentialGeometry.Geometry.Connection.IsMetricCompatible (I := I) cov g)
    (x : M) (slots : Fin 4 -> TangentSpace I x) :
    (metricDerivsZero (I := I) cov g hmc).nabla2A x slots = 0 := rfl

end

end Tensor0SBundle
end DifferentialGeometry
end
-- ====== end DifferentialGeometry/Geometry/Connection/MetricCompatibility/Tensor/Metric.lean ======
