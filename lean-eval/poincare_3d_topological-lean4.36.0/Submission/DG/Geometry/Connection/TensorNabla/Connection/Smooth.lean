-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Connection/TensorNabla/Model/Tensor0S.lean, DifferentialGeometry/Geometry/Connection/TensorNabla/Model/TensorRS.lean, DifferentialGeometry/Geometry/Connection/TensorNabla/Model/Smoothness.lean, DifferentialGeometry/Geometry/Connection/TensorNabla/Connection/Smooth.lean.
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
import Mathlib.Geometry.Manifold.VectorField.Pullback
import Mathlib.Analysis.Calculus.FDeriv.ContinuousMultilinearMap
import Submission.DG.Geometry.Connection.TensorNabla.InducedConnection
import Submission.DG.Tensor.RSTensor.Defs
import Submission.DG.Tensor.Multilinear.Bundle.Fiber
import Submission.DG.Tensor.Multilinear.Bundle.Basis
import Submission.DG.Tensor.Alternating.Composition
import Submission.DG.Tensor.RSTensor.Field
import Submission.DG.Tensor.RSTensor.Coordinates.BundleBasis
import Mathlib.Geometry.Manifold.VectorBundle.MDifferentiable
import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
import Submission.DG.Bundle.Section

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Connection/TensorNabla/Model/Tensor0S.lean ======
section


namespace DifferentialGeometry
namespace TensorLieDeriv

noncomputable section


open Bundle Set IsManifold ContinuousLinearMap VectorField Filter
    DifferentialGeometry.Tensor0SBundle Function
open scoped Manifold Topology Bundle ContDiff

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
variable [FiniteDimensional 𝕜 E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable (n : WithTop ℕ∞ := ⊤) [IsManifold I n M]
variable {x x₀ : M} {s : Set M}

variable [CompleteSpace 𝕜]

section ModelCovariantDerivative

omit [CompleteSpace 𝕜] in
theorem covariantDeriv_tensor0SModelAt_apply_slots {s : ℕ}
    (dα_X : Tensor0SModel (𝕜 := 𝕜) (E := E) s)
    (ΓX : E →L[𝕜] E)
    (α : Tensor0SModel (𝕜 := 𝕜) (E := E) s)
    (slots : Fin s → E) :
    covariantDerivTensor0SModelAt (𝕜 := 𝕜) (E := E) s dα_X ΓX α slots =
      dα_X slots -
        ∑ a : Fin s, α (Function.update slots a (ΓX (slots a))) := by
  classical
  unfold covariantDerivTensor0SModelAt lieDerivCorrection substituteArg
  simp only [sub_apply, sum_apply,
    ContinuousMultilinearMap.compContinuousLinearMap_apply]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  congr 1
  funext b
  by_cases hb : b = a
  · subst hb
    simp
  · simp [Function.update, hb]

omit [CompleteSpace 𝕜] in
theorem covariantDeriv_tensor0SModelWithin_apply_slots {s : ℕ}
    (X : E → E) (ΓX : E → E →L[𝕜] E)
    (α : E → Tensor0SModel (𝕜 := 𝕜) (E := E) s) (u : Set E) (x : E)
    (slots : Fin s → E) :
    covariantDerivTensor0SModelWithin (𝕜 := 𝕜) (E := E) s X ΓX α u x slots =
      fderivWithin 𝕜 α u x (X x) slots -
        ∑ a : Fin s, α x (Function.update slots a (ΓX x (slots a))) := by
  unfold covariantDerivTensor0SModelWithin
  exact covariantDeriv_tensor0SModelAt_apply_slots (𝕜 := 𝕜) (E := E)
    (fderivWithin 𝕜 α u x (X x)) (ΓX x) (α x) slots

theorem lieDeriv_correctionL_apply_slots {s : ℕ}
    (ΓX : E →L[𝕜] E)
    (α : Tensor0SModel (𝕜 := 𝕜) (E := E) s)
    (slots : Fin s → E) :
    (lieDerivCorrectionL (𝕜 := 𝕜) (E := E) s ΓX α) slots =
      ∑ a : Fin s, α (Function.update slots a (ΓX (slots a))) := by
  classical
  rw [lieDeriv_correctionL_apply]
  unfold lieDerivCorrection substituteArg
  simp only [sum_apply,
    ContinuousMultilinearMap.compContinuousLinearMap_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  congr 1
  funext b
  by_cases hb : b = a
  · subst hb
    simp
  · simp [Function.update, hb]

omit [CompleteSpace 𝕜] in
theorem fderivWithin_tensor0SModel_eval_linear_slots {s : ℕ}
    (α : E → Tensor0SModel (𝕜 := 𝕜) (E := E) s)
    (L : Fin s → E → 𝕜 →L[𝕜] E)
    (u : Set E) (y Xy : E)
    (hα : DifferentiableWithinAt 𝕜 α u y)
    (hL : ∀ a : Fin s, DifferentiableWithinAt 𝕜 (L a) u y)
    (hu : UniqueDiffWithinAt 𝕜 u y)
    (c : Fin s → 𝕜) :
    fderivWithin 𝕜 (fun z : E => α z (fun a : Fin s => L a z (c a))) u y Xy =
      fderivWithin 𝕜 α u y Xy (fun a : Fin s => L a y (c a)) +
        ∑ a : Fin s,
          α y (Function.update (fun b : Fin s => L b y (c b)) a
            (fderivWithin 𝕜 (L a) u y Xy (c a))) := by
  classical
  let F : E → ContinuousMultilinearMap 𝕜 (fun _ : Fin s => 𝕜) 𝕜 :=
    fun z => (α z).compContinuousLinearMap (fun a : Fin s => L a z)
  have hFdiff : DifferentiableWithinAt 𝕜 F u y := by
    exact hα.continuousMultilinearMapCompContinuousLinearMap hL
  have happly :=
    fderivWithin_continuousMultilinear_apply_const_apply
      (𝕜 := 𝕜) (s := u) (x := y) (c := F) hu hFdiff c Xy
  change fderivWithin 𝕜 (fun z : E => F z c) u y Xy =
    (fderivWithin 𝕜 F u y) Xy c at happly
  change fderivWithin 𝕜 (fun z : E => F z c) u y Xy =
    fderivWithin 𝕜 α u y Xy (fun a : Fin s => L a y (c a)) +
      ∑ a : Fin s,
        α y (Function.update (fun b : Fin s => L b y (c b)) a
          (fderivWithin 𝕜 (L a) u y Xy (c a)))
  rw [happly]
  have hF :=
    fderivWithin_continuousMultilinearMapCompContinuousLinearMap
      (𝕜 := 𝕜) (f := α) (g := L) (s := u) (x := y) hα hL hu
  rw [hF]
  rw [add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, add_apply]
  change
    ((fderivWithin 𝕜 α u y) Xy).compContinuousLinearMap
        (fun x : Fin s => L x y) c +
      (ContinuousMultilinearMap.fderivCompContinuousLinearMap (α y)
        (fun x : Fin s => L x y)
        (fun i : Fin s => (fderivWithin 𝕜 (L i) u y) Xy)) c =
    ((fderivWithin 𝕜 α u y) Xy) (fun a : Fin s => L a y (c a)) +
      ∑ a : Fin s,
        α y (Function.update (fun a : Fin s => L a y (c a)) a
          (((fderivWithin 𝕜 (L a) u y) Xy) (c a)))
  rw [ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousMultilinearMap.fderivCompContinuousLinearMap_apply]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  congr 1
  funext b
  by_cases hb : b = a
  · subst hb
    simp
  · simp [Function.update, hb]

omit [CompleteSpace 𝕜] in
theorem fderivWithin_tensor0SModel_eval_slots {s : ℕ}
    (α : E → Tensor0SModel (𝕜 := 𝕜) (E := E) s)
    (V : Fin s → E → E)
    (u : Set E) (y Xy : E)
    (hα : DifferentiableWithinAt 𝕜 α u y)
    (hV : ∀ a : Fin s, DifferentiableWithinAt 𝕜 (V a) u y)
    (hu : UniqueDiffWithinAt 𝕜 u y) :
    fderivWithin 𝕜 (fun z : E => α z (fun a : Fin s => V a z)) u y Xy =
      fderivWithin 𝕜 α u y Xy (fun a : Fin s => V a y) +
        ∑ a : Fin s,
          α y (Function.update (fun b : Fin s => V b y) a
            (fderivWithin 𝕜 (V a) u y Xy)) := by
  classical
  let one : 𝕜 →L[𝕜] 𝕜 := 1
  let A : E →L[𝕜] (𝕜 →L[𝕜] E) :=
    ContinuousLinearMap.smulRightL 𝕜 𝕜 E one
  let L : Fin s → E → 𝕜 →L[𝕜] E := fun a z => A (V a z)
  have hL : ∀ a : Fin s, DifferentiableWithinAt 𝕜 (L a) u y := by
    intro a
    exact A.differentiableWithinAt.comp y (hV a) (Set.mapsTo_univ _ _)
  have h := fderivWithin_tensor0SModel_eval_linear_slots
    (𝕜 := 𝕜) (E := E) (s := s) α L u y Xy hα hL hu (fun _ => (1 : 𝕜))
  have hderiv (a : Fin s) :
      ((fderivWithin 𝕜 (L a) u y) Xy) (1 : 𝕜) =
        fderivWithin 𝕜 (V a) u y Xy := by
    have hA :
        fderivWithin 𝕜 (L a) u y =
          A.comp (fderivWithin 𝕜 (V a) u y) := by
      have hcomp := A.hasFDerivAt.comp_hasFDerivWithinAt y (hV a).hasFDerivWithinAt
      simpa [L, Function.comp_def] using hcomp.fderivWithin hu
    rw [hA]
    simp [A, one, ContinuousLinearMap.smulRight_apply]
  calc
    fderivWithin 𝕜 (fun z : E => α z (fun a : Fin s => V a z)) u y Xy
        = fderivWithin 𝕜 (fun z : E => α z (fun a : Fin s => L a z (1 : 𝕜))) u y Xy := by
            simp [L, A, one, ContinuousLinearMap.smulRight_apply]
    _ = fderivWithin 𝕜 α u y Xy (fun a : Fin s => L a y (1 : 𝕜)) +
        ∑ a : Fin s,
          α y (Function.update (fun b : Fin s => L b y (1 : 𝕜)) a
            (((fderivWithin 𝕜 (L a) u y) Xy) (1 : 𝕜))) := h
    _ = fderivWithin 𝕜 α u y Xy (fun a : Fin s => V a y) +
        ∑ a : Fin s,
          α y (Function.update (fun b : Fin s => V b y) a
            (fderivWithin 𝕜 (V a) u y Xy)) := by
            congr 1
            · congr
              funext a
              simp [L, A, one, ContinuousLinearMap.smulRight_apply]
            · refine Finset.sum_congr rfl fun a _ => ?_
              congr 1
              funext b
              by_cases hb : b = a
              · subst hb
                simpa using hderiv b
              · simp [Function.update, hb, L, A, one, ContinuousLinearMap.smulRight_apply]

end ModelCovariantDerivative

end

end TensorLieDeriv
end DifferentialGeometry
end
-- ====== end DifferentialGeometry/Geometry/Connection/TensorNabla/Model/Tensor0S.lean ======

-- ====== begin DifferentialGeometry/Geometry/Connection/TensorNabla/Model/TensorRS.lean ======
section

open DifferentialGeometry.Tensor.Multilinear

namespace DifferentialGeometry
namespace TensorLieDeriv

noncomputable section


open Bundle Set IsManifold ContinuousLinearMap VectorField Filter
    DifferentialGeometry.Tensor0SBundle Function
open scoped Manifold Topology Bundle ContDiff

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
variable [FiniteDimensional 𝕜 E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable (n : WithTop ℕ∞ := ⊤) [IsManifold I n M]
variable {x x₀ : M} {s : Set M}

variable [CompleteSpace 𝕜]

section ModelCovariantDerivative

omit [CompleteSpace 𝕜] in
theorem fderivWithin_tensorRSModel_eval_slots {r s : ℕ}
    (T : E → TensorRSModel r s 𝕜 E)
    (β : E → Tensor0SModel (𝕜 := 𝕜) (E := E) r)
    (V : Fin s → E → E)
    (u : Set E) (y Xy : E)
    (hT : DifferentiableWithinAt 𝕜 T u y)
    (hβ : DifferentiableWithinAt 𝕜 β u y)
    (hV : ∀ a : Fin s, DifferentiableWithinAt 𝕜 (V a) u y)
    (hu : UniqueDiffWithinAt 𝕜 u y) :
    fderivWithin 𝕜 (fun z : E => (T z (β z)) (fun a : Fin s => V a z)) u y Xy =
      ((fderivWithin 𝕜 T u y Xy) (β y)) (fun a : Fin s => V a y) +
        (T y (fderivWithin 𝕜 β u y Xy)) (fun a : Fin s => V a y) +
        ∑ a : Fin s,
          (T y (β y)) (Function.update (fun b : Fin s => V b y) a
            (fderivWithin 𝕜 (V a) u y Xy)) := by
  classical
  let α : E → Tensor0SModel (𝕜 := 𝕜) (E := E) s := fun z => T z (β z)
  have hα : DifferentiableWithinAt 𝕜 α u y := hT.clm_apply hβ
  have hslots := fderivWithin_tensor0SModel_eval_slots
    (𝕜 := 𝕜) (E := E) (s := s) α V u y Xy hα hV hu
  have hαderiv :
      fderivWithin 𝕜 α u y =
        (T y).comp (fderivWithin 𝕜 β u y) +
          (fderivWithin 𝕜 T u y).flip (β y) := by
    simpa [α] using fderivWithin_clm_apply (𝕜 := 𝕜) (s := u) (x := y) hu hT hβ
  rw [hslots, hαderiv]
  simp [α, add_assoc, add_comm]

theorem covariantDeriv_tensorRSModelWithin_eval_derivation {r s : ℕ}
    (T : E → TensorRSModel r s 𝕜 E)
    (β : E → Tensor0SModel (𝕜 := 𝕜) (E := E) r)
    (V : Fin s → E → E)
    (X : E → E) (ΓX : E → E →L[𝕜] E)
    (u : Set E) (y : E)
    (hT : DifferentiableWithinAt 𝕜 T u y)
    (hβ : DifferentiableWithinAt 𝕜 β u y)
    (hV : ∀ a : Fin s, DifferentiableWithinAt 𝕜 (V a) u y)
    (hu : UniqueDiffWithinAt 𝕜 u y) :
    (covariantDerivTensorRSModelWithin (𝕜 := 𝕜) (E := E)
        r s X ΓX T u y (β y)) (fun a : Fin s => V a y)
      =
        fderivWithin 𝕜
          (fun z : E => (T z (β z)) (fun a : Fin s => V a z))
          u y (X y)
        - (T y
          (covariantDerivTensor0SModelWithin (𝕜 := 𝕜) (E := E)
            r X ΓX β u y))
          (fun a : Fin s => V a y)
        - ∑ a : Fin s,
          (T y (β y))
            (Function.update
              (fun b : Fin s => V b y)
              a
              (fderivWithin 𝕜 (V a) u y (X y) + ΓX y (V a y))) := by
  classical
  have hprod := fderivWithin_tensorRSModel_eval_slots
    (𝕜 := 𝕜) (E := E) (r := r) (s := s)
    T β V u y (X y) hT hβ hV hu
  rw [covariantDerivTensorRSModelWithin]
  rw [covariantDeriv_tensorRSModelAt_eval]
  rw [hprod]
  have hβcov :
      ((T y)
        (covariantDerivTensor0SModelWithin (𝕜 := 𝕜) (E := E)
          r X ΓX β u y)) (fun a : Fin s => V a y) =
        ((T y) (fderivWithin 𝕜 β u y (X y))) (fun a : Fin s => V a y) -
          ((T y) ((lieDerivCorrectionL (𝕜 := 𝕜) (E := E) r (ΓX y)) (β y)))
            (fun a : Fin s => V a y) := by
    simp [covariantDerivTensor0SModelWithin, covariantDerivTensor0SModelAt,
      lieDeriv_correctionL_apply]
  have hCorrectionS :
      ((lieDerivCorrectionL (𝕜 := 𝕜) (E := E) s (ΓX y)) ((T y) (β y)))
          (fun a : Fin s => V a y) =
        ∑ a : Fin s,
          ((T y) (β y))
            (Function.update (fun b : Fin s => V b y) a (ΓX y (V a y))) := by
    exact lieDeriv_correctionL_apply_slots (𝕜 := 𝕜) (E := E)
      (s := s) (ΓX y) ((T y) (β y)) (fun a : Fin s => V a y)
  have hsum :
      (∑ a : Fin s,
          ((T y) (β y))
            (Function.update
              (fun b : Fin s => V b y)
              a
              (fderivWithin 𝕜 (V a) u y (X y) + ΓX y (V a y)))) =
        (∑ a : Fin s,
          ((T y) (β y))
            (Function.update
              (fun b : Fin s => V b y)
              a
              (fderivWithin 𝕜 (V a) u y (X y)))) +
        ∑ a : Fin s,
          ((T y) (β y))
            (Function.update (fun b : Fin s => V b y) a (ΓX y (V a y))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    exact ((T y) (β y)).map_update_add
      (fun b : Fin s => V b y) a
      (fderivWithin 𝕜 (V a) u y (X y)) (ΓX y (V a y))
  rw [hβcov, hCorrectionS, hsum]
  abel

section ChristoffelModelRS

omit [CompleteSpace 𝕜] in
private theorem tensor0SModel_eval_update_basis_sum_modelRS {d s : ℕ}
    (basis : Module.Basis (Fin d) 𝕜 E)
    (α : Tensor0SModel (𝕜 := 𝕜) (E := E) s)
    (v : Fin s → E) (i : Fin s) (w : E) :
    α (Function.update v i w) =
      ∑ k : Fin d, basis.coord k w *
        α (Function.update v i (basis k)) := by
  classical
  have hw : w = ∑ k : Fin d, basis.coord k w • basis k := by
    exact (basis.sum_repr w).symm
  calc
    α (Function.update v i w) =
        α (Function.update v i (∑ k : Fin d, basis.coord k w • basis k)) := by
      exact congrArg (fun z => α (Function.update v i z)) hw
    _ = ∑ k : Fin d,
        α (Function.update v i (basis.coord k w • basis k)) := by
      have h := α.toMultilinearMap.map_update_sum
        (Finset.univ : Finset (Fin d)) i (fun k : Fin d => basis.coord k w • basis k) v
      simpa using h
    _ = ∑ k : Fin d, basis.coord k w *
        α (Function.update v i (basis k)) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [α.map_update_smul]
      simp [smul_eq_mul]

private theorem continuousMultilinearMap_basis_apply_basis {d s : ℕ}
    (basis : Module.Basis (Fin d) 𝕜 E)
    (upper lower : Fin s → Fin d) :
    ((continuousMultilinearMapBasis (𝕜 := 𝕜) (F := E) basis s) upper)
        (fun b : Fin s => basis (lower b)) =
      if upper = lower then 1 else 0 := by
  have h := continuousMultilinearMap_basis_repr
    (𝕜 := 𝕜) (F := E) basis s
    ((continuousMultilinearMapBasis (𝕜 := 𝕜) (F := E) basis s) upper)
    lower
  simpa [Module.Basis.repr_self, Finsupp.single_apply] using h.symm

omit [FiniteDimensional 𝕜 E] [CompleteSpace 𝕜] in
private theorem basis_coord_update_sum_comm {d r : ℕ}
    (basis : Module.Basis (Fin d) 𝕜 E)
    (ΓX : E →L[𝕜] E)
    (upper lower : Fin r → Fin d)
    (a : Fin r) :
    (∑ k : Fin d,
        basis.coord k (ΓX (basis (lower a))) *
          (if upper = Function.update lower a k then (1 : 𝕜) else 0)) =
      ∑ k : Fin d,
        basis.coord (upper a) (ΓX (basis k)) *
          (if Function.update upper a k = lower then (1 : 𝕜) else 0) := by
  classical
  by_cases hout : ∀ b : Fin r, b ≠ a → upper b = lower b
  · have hleft_update : upper = Function.update lower a (upper a) := by
      funext b
      by_cases hb : b = a
      · subst hb
        simp
      · simp [Function.update, hb, hout b hb]
    have hright_update : Function.update upper a (lower a) = lower := by
      funext b
      by_cases hb : b = a
      · subst hb
        simp
      · simp [Function.update, hb, hout b hb]
    have hleft :
        (∑ k : Fin d,
          basis.coord k (ΓX (basis (lower a))) *
            (if upper = Function.update lower a k then (1 : 𝕜) else 0)) =
          basis.coord (upper a) (ΓX (basis (lower a))) := by
      rw [Finset.sum_eq_single (upper a)]
      · rw [ite_eq_left hleft_update]
        simp
      · intro k _ hk
        have hne : upper ≠ Function.update lower a k := by
          intro h
          have ha := congrFun h a
          simp at ha
          exact hk ha.symm
        rw [ite_eq_right hne]
        simp
      · intro hnot
        exact False.elim (hnot (Finset.mem_univ _))
    have hright :
        (∑ k : Fin d,
          basis.coord (upper a) (ΓX (basis k)) *
            (if Function.update upper a k = lower then (1 : 𝕜) else 0)) =
          basis.coord (upper a) (ΓX (basis (lower a))) := by
      rw [Finset.sum_eq_single (lower a)]
      · rw [ite_eq_left hright_update]
        simp
      · intro k _ hk
        have hne : Function.update upper a k ≠ lower := by
          intro h
          have ha : k = lower a := by
            simpa using congrFun h a
          exact hk ha
        rw [ite_eq_right hne]
        simp
      · intro hnot
        exact False.elim (hnot (Finset.mem_univ _))
    rw [hleft, hright]
  · push Not at hout
    rcases hout with ⟨b, hb, hneq⟩
    have hleft_zero :
        (∑ k : Fin d,
          basis.coord k (ΓX (basis (lower a))) *
            (if upper = Function.update lower a k then (1 : 𝕜) else 0)) = 0 := by
      apply Finset.sum_eq_zero
      intro k _
      have hne : upper ≠ Function.update lower a k := by
        intro h
        have hb_eq : upper b = lower b := by
          simpa [Function.update, hb] using congrFun h b
        exact hneq hb_eq
      simp [hne]
    have hright_zero :
        (∑ k : Fin d,
          basis.coord (upper a) (ΓX (basis k)) *
            (if Function.update upper a k = lower then (1 : 𝕜) else 0)) = 0 := by
      apply Finset.sum_eq_zero
      intro k _
      have hne : Function.update upper a k ≠ lower := by
        intro h
        have hb_eq : upper b = lower b := by
          simpa [Function.update, hb] using congrFun h b
        exact hneq hb_eq
      simp [hne]
    rw [hleft_zero, hright_zero]

theorem lieDeriv_correctionL_apply_basis_slots_expanded {d s : ℕ}
    (basis : Module.Basis (Fin d) 𝕜 E)
    (ΓX : E →L[𝕜] E)
    (α : Tensor0SModel (𝕜 := 𝕜) (E := E) s)
    (lower : Fin s → Fin d) :
    ((lieDerivCorrectionL (𝕜 := 𝕜) (E := E) s ΓX α)
        (fun b : Fin s => basis (lower b))) =
      ∑ b : Fin s, ∑ k : Fin d,
        connectionEndomorphismCoeff basis ΓX (lower b) k *
          α (Function.update
            (fun c : Fin s => basis (lower c))
            b
            (basis k)) := by
  classical
  rw [lieDeriv_correctionL_apply_slots]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [tensor0SModel_eval_update_basis_sum_modelRS basis α
    (fun c : Fin s => basis (lower c)) b (ΓX (basis (lower b)))]
  simp [connectionEndomorphismCoeff]

theorem lieDeriv_correctionL_apply_basisTensor0S {d r : ℕ}
    (basis : Module.Basis (Fin d) 𝕜 E)
    (ΓX : E →L[𝕜] E)
    (upper : Fin r → Fin d) :
    lieDerivCorrectionL (𝕜 := 𝕜) (E := E) r ΓX
      ((continuousMultilinearMapBasis (𝕜 := 𝕜) (F := E) basis r) upper)
    =
      ∑ a : Fin r, ∑ k : Fin d,
        connectionEndomorphismCoeff basis ΓX k (upper a) •
          ((continuousMultilinearMapBasis (𝕜 := 𝕜) (F := E) basis r)
            (Function.update upper a k)) := by
  classical
  apply (continuousMultilinearMapBasis (𝕜 := 𝕜) (F := E) basis r).repr.injective
  ext lower
  rw [continuousMultilinearMap_basis_repr]
  simp only [map_sum, map_smul, Module.Basis.repr_self]
  simp only [Finsupp.finsetSum_apply, Finsupp.smul_apply,
    Finsupp.single_apply, smul_eq_mul]
  rw [lieDeriv_correctionL_apply_slots]
  change
    (∑ a : Fin r,
      ((continuousMultilinearMapBasis (𝕜 := 𝕜) (F := E) basis r) upper)
        (Function.update (fun b : Fin r => basis (lower b)) a (ΓX (basis (lower a))))) =
    ∑ a : Fin r,
      ∑ k : Fin d,
        connectionEndomorphismCoeff basis ΓX k (upper a) *
          (if Function.update upper a k = lower then (1 : 𝕜) else 0)
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [tensor0SModel_eval_update_basis_sum_modelRS basis
    ((continuousMultilinearMapBasis (𝕜 := 𝕜) (F := E) basis r) upper)
    (fun b : Fin r => basis (lower b)) a (ΓX (basis (lower a)))]
  simp only [connectionEndomorphismCoeff]
  trans
      ∑ k : Fin d,
        basis.coord k (ΓX (basis (lower a))) *
          (if upper = Function.update lower a k then (1 : 𝕜) else 0)
  · apply Finset.sum_congr rfl
    intro k _
    congr 1
    have hslots :
        Function.update (fun b : Fin r => basis (lower b)) a (basis k) =
          fun b : Fin r => basis (Function.update lower a k b) := by
      funext b
      by_cases hb : b = a
      · subst hb
        simp
      · simp [Function.update, hb]
    rw [hslots, continuousMultilinearMap_basis_apply_basis]
  · exact basis_coord_update_sum_comm basis ΓX upper lower a

theorem covariantDeriv_tensorRSModelAt_apply_basis_slots {d r s : ℕ}
    (basis : Module.Basis (Fin d) 𝕜 E)
    (dT_X : TensorRSModel r s 𝕜 E)
    (ΓX : E →L[𝕜] E)
    (T : TensorRSModel r s 𝕜 E)
    (upper : Fin r → Fin d)
    (lower : Fin s → Fin d) :
    (covariantDerivTensorRSModelAt
        (𝕜 := 𝕜) (E := E) r s dT_X ΓX T
        ((continuousMultilinearMapBasis (𝕜 := 𝕜) (F := E) basis r) upper))
      (fun b : Fin s => basis (lower b))
    =
      (dT_X
        ((continuousMultilinearMapBasis (𝕜 := 𝕜) (F := E) basis r) upper))
        (fun b : Fin s => basis (lower b))
      +
      ∑ a : Fin r, ∑ k : Fin d,
        connectionEndomorphismCoeff basis ΓX k (upper a) *
          (T
            ((continuousMultilinearMapBasis (𝕜 := 𝕜) (F := E) basis r)
              (Function.update upper a k)))
            (fun b : Fin s => basis (lower b))
      -
      ∑ b : Fin s, ∑ k : Fin d,
        connectionEndomorphismCoeff basis ΓX (lower b) k *
          (T
            ((continuousMultilinearMapBasis (𝕜 := 𝕜) (F := E) basis r) upper))
            (Function.update
              (fun c : Fin s => basis (lower c))
              b
              (basis k)) := by
  classical
  rw [covariantDeriv_tensorRSModelAt_eval]
  have hupper := lieDeriv_correctionL_apply_basisTensor0S
    (𝕜 := 𝕜) (E := E) basis ΓX upper
  have hlower_expanded := lieDeriv_correctionL_apply_basis_slots_expanded
    (𝕜 := 𝕜) (E := E) basis ΓX
    (T ((continuousMultilinearMapBasis (𝕜 := 𝕜) (F := E) basis r) upper))
    lower
  rw [hupper, hlower_expanded]
  simp only [map_sum, map_smul,
    sum_apply, smul_apply,
    smul_eq_mul]
  abel

theorem covDerivRS_sub_apply {d r s : ℕ}
    (basis : Module.Basis (Fin d) 𝕜 E)
    (dT_X : TensorRSModel r s 𝕜 E)
    (ΓX ΓX' : E →L[𝕜] E)
    (T : TensorRSModel r s 𝕜 E)
    (upper : Fin r → Fin d)
    (lower : Fin s → Fin d) :
    ((covariantDerivTensorRSModelAt
          (𝕜 := 𝕜) (E := E) r s dT_X ΓX T -
        covariantDerivTensorRSModelAt
          (𝕜 := 𝕜) (E := E) r s dT_X ΓX' T)
        ((continuousMultilinearMapBasis (𝕜 := 𝕜) (F := E) basis r) upper))
      (fun b : Fin s => basis (lower b))
    =
      (((∑ a : Fin r, ∑ k : Fin d,
        connectionEndomorphismCoeff basis ΓX k (upper a) *
          (T
            ((continuousMultilinearMapBasis (𝕜 := 𝕜) (F := E) basis r)
              (Function.update upper a k)))
            (fun b : Fin s => basis (lower b))) -
        (∑ a : Fin r, ∑ k : Fin d,
        connectionEndomorphismCoeff basis ΓX' k (upper a) *
          (T
            ((continuousMultilinearMapBasis (𝕜 := 𝕜) (F := E) basis r)
              (Function.update upper a k)))
            (fun b : Fin s => basis (lower b))))
      -
      ((∑ b : Fin s, ∑ k : Fin d,
        connectionEndomorphismCoeff basis ΓX (lower b) k *
          (T
            ((continuousMultilinearMapBasis (𝕜 := 𝕜) (F := E) basis r) upper))
            (Function.update
              (fun c : Fin s => basis (lower c))
              b
              (basis k))) -
        (∑ b : Fin s, ∑ k : Fin d,
        connectionEndomorphismCoeff basis ΓX' (lower b) k *
          (T
            ((continuousMultilinearMapBasis (𝕜 := 𝕜) (F := E) basis r) upper))
            (Function.update
              (fun c : Fin s => basis (lower c))
              b
              (basis k))))) := by
  classical
  simp only [sub_apply, sub_apply]
  rw [covariantDeriv_tensorRSModelAt_apply_basis_slots basis dT_X ΓX T upper lower]
  rw [covariantDeriv_tensorRSModelAt_apply_basis_slots basis dT_X ΓX' T upper lower]
  abel

theorem covariantDeriv_tensorRSModelWithin_apply_basis_slots {d r s : ℕ}
    (basis : Module.Basis (Fin d) 𝕜 E)
    (X : E → E)
    (ΓX : E → E →L[𝕜] E)
    (T : E → TensorRSModel r s 𝕜 E)
    (u : Set E)
    (x : E)
    (upper : Fin r → Fin d)
    (lower : Fin s → Fin d) :
    (covariantDerivTensorRSModelWithin
        (𝕜 := 𝕜) (E := E) r s X ΓX T u x
        ((continuousMultilinearMapBasis (𝕜 := 𝕜) (F := E) basis r) upper))
      (fun b : Fin s => basis (lower b))
    =
      (fderivWithin 𝕜 T u x (X x)
        ((continuousMultilinearMapBasis (𝕜 := 𝕜) (F := E) basis r) upper))
        (fun b : Fin s => basis (lower b))
      +
      ∑ a : Fin r, ∑ k : Fin d,
        connectionEndomorphismCoeff basis (ΓX x) k (upper a) *
          (T x
            ((continuousMultilinearMapBasis (𝕜 := 𝕜) (F := E) basis r)
              (Function.update upper a k)))
            (fun b : Fin s => basis (lower b))
      -
      ∑ b : Fin s, ∑ k : Fin d,
        connectionEndomorphismCoeff basis (ΓX x) (lower b) k *
          (T x
            ((continuousMultilinearMapBasis (𝕜 := 𝕜) (F := E) basis r) upper))
            (Function.update
              (fun c : Fin s => basis (lower c))
              b
              (basis k)) := by
  unfold covariantDerivTensorRSModelWithin
  exact covariantDeriv_tensorRSModelAt_apply_basis_slots
    (𝕜 := 𝕜) (E := E) basis
    (fderivWithin 𝕜 T u x (X x)) (ΓX x) (T x) upper lower

end ChristoffelModelRS

end ModelCovariantDerivative

end

end TensorLieDeriv
end DifferentialGeometry
end
-- ====== end DifferentialGeometry/Geometry/Connection/TensorNabla/Model/TensorRS.lean ======

-- ====== begin DifferentialGeometry/Geometry/Connection/TensorNabla/Model/Smoothness.lean ======
section


namespace DifferentialGeometry
namespace TensorLieDeriv

noncomputable section


open Bundle Set IsManifold ContinuousLinearMap VectorField Filter
    DifferentialGeometry.Tensor0SBundle Function
open scoped Manifold Topology Bundle ContDiff

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
variable [FiniteDimensional 𝕜 E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable (n : WithTop ℕ∞ := ⊤) [IsManifold I n M]
variable {x x₀ : M} {s : Set M}

variable [CompleteSpace 𝕜]

section ModelCovariantDerivative

theorem contDiffWithinAt_covariantDeriv_tensor0SModelWithin (s : ℕ)
    {m n' : WithTop ℕ∞} {X : E → E} {ΓX : E → E →L[𝕜] E}
    {α : E → Tensor0SModel (𝕜 := 𝕜) (E := E) s}
    {u : Set E} {x : E}
    (hα : ContDiffWithinAt 𝕜 n' α u x)
    (hX : ContDiffWithinAt 𝕜 m X u x)
    (hΓ : ContDiffWithinAt 𝕜 m ΓX u x)
    (hu : UniqueDiffOn 𝕜 u) (hmn : m + 1 ≤ n') (hx : x ∈ u) :
    ContDiffWithinAt 𝕜 m
      (fun y => covariantDerivTensor0SModelWithin (𝕜 := 𝕜) (E := E)
        s X ΓX α u y) u x := by
  have hprincipal :
      ContDiffWithinAt 𝕜 m
        (fun y => fderivWithin 𝕜 α u y (X y)) u x :=
    hα.fderivWithin_right_apply hX hu hmn hx
  have hα_m : ContDiffWithinAt 𝕜 m α u x :=
    hα.of_le (le_trans le_self_add hmn)
  have hCorrectionOp :
      ContDiffWithinAt 𝕜 m
        (fun y => lieDerivCorrectionL (𝕜 := 𝕜) (E := E) s (ΓX y)) u x := by
    let h := hΓ.continuousLinearMap_comp
      (lieDerivCorrectionOpL (𝕜 := 𝕜) (E := E) s)
    exact h.congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦
        (lieDeriv_correctionOpL_apply (𝕜 := 𝕜) (E := E) (s := s) (ΓX y)).symm)
      (lieDeriv_correctionOpL_apply (𝕜 := 𝕜) (E := E) (s := s) (ΓX x)).symm
  have hCorrection :
      ContDiffWithinAt 𝕜 m
        (fun y => lieDerivCorrection (𝕜 := 𝕜) (E := E) s (ΓX y) (α y)) u x := by
    simpa [lieDerivCorrectionL] using hCorrectionOp.clm_apply hα_m
  simpa [covariantDerivTensor0SModelWithin, covariantDerivTensor0SModelAt] using
    hprincipal.sub hCorrection

theorem contDiffWithinAt_covariantDeriv_tensorRSModelWithin (r s : ℕ)
    {m n' : WithTop ℕ∞} {X : E → E} {ΓX : E → E →L[𝕜] E}
    {T : E → TensorRSModel r s 𝕜 E}
    {u : Set E} {x : E}
    (hT : ContDiffWithinAt 𝕜 n' T u x)
    (hX : ContDiffWithinAt 𝕜 m X u x)
    (hΓ : ContDiffWithinAt 𝕜 m ΓX u x)
    (hu : UniqueDiffOn 𝕜 u) (hmn : m + 1 ≤ n') (hx : x ∈ u) :
    ContDiffWithinAt 𝕜 m
      (fun y => covariantDerivTensorRSModelWithin (𝕜 := 𝕜) (E := E)
        r s X ΓX T u y) u x := by
  have hprincipal :
      ContDiffWithinAt 𝕜 m
        (fun y => fderivWithin 𝕜 T u y (X y)) u x :=
    hT.fderivWithin_right_apply hX hu hmn hx
  have hT_m : ContDiffWithinAt 𝕜 m T u x :=
    hT.of_le (le_trans le_self_add hmn)
  have hCorrectionS :
      ContDiffWithinAt 𝕜 m
        (fun y => lieDerivCorrectionL (𝕜 := 𝕜) (E := E) s (ΓX y)) u x := by
    let h := hΓ.continuousLinearMap_comp
      (lieDerivCorrectionOpL (𝕜 := 𝕜) (E := E) s)
    exact h.congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦
        (lieDeriv_correctionOpL_apply (𝕜 := 𝕜) (E := E) (s := s) (ΓX y)).symm)
      (lieDeriv_correctionOpL_apply (𝕜 := 𝕜) (E := E) (s := s) (ΓX x)).symm
  have hCorrectionR :
      ContDiffWithinAt 𝕜 m
        (fun y => lieDerivCorrectionL (𝕜 := 𝕜) (E := E) r (ΓX y)) u x := by
    let h := hΓ.continuousLinearMap_comp
      (lieDerivCorrectionOpL (𝕜 := 𝕜) (E := E) r)
    exact h.congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦
        (lieDeriv_correctionOpL_apply (𝕜 := 𝕜) (E := E) (s := r) (ΓX y)).symm)
      (lieDeriv_correctionOpL_apply (𝕜 := 𝕜) (E := E) (s := r) (ΓX x)).symm
  have hOut :
      ContDiffWithinAt 𝕜 m
        (fun y => (lieDerivCorrectionL (𝕜 := 𝕜) (E := E) s (ΓX y)).comp (T y)) u x :=
    hCorrectionS.clm_comp hT_m
  have hIn :
      ContDiffWithinAt 𝕜 m
        (fun y => (T y).comp (lieDerivCorrectionL (𝕜 := 𝕜) (E := E) r (ΓX y))) u x :=
    hT_m.clm_comp hCorrectionR
  simpa [covariantDerivTensorRSModelWithin, covariantDerivTensorRSModelAt] using
    (hprincipal.sub hOut).add hIn

end ModelCovariantDerivative

end

end TensorLieDeriv
end DifferentialGeometry
end
-- ====== end DifferentialGeometry/Geometry/Connection/TensorNabla/Model/Smoothness.lean ======

-- ====== begin DifferentialGeometry/Geometry/Connection/TensorNabla/Connection/Smooth.lean ======
section


namespace CovariantDerivative

open Bundle
open scoped Manifold ContDiff

def ContMDiffCovariantDerivativeLocally
    {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I 1 M]
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (k : WithTop ℕ∞) : Prop :=
  ∀ ⦃u : Set M⦄, IsOpen u → ContMDiffCovariantDerivativeOn E k cov.toFun u

theorem ContMDiffCovariantDerivative.contMDiff_apply
    {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I 1 M] [VectorBundle 𝕜 E (TangentSpace I : M → Type _)]
    {n : WithTop ℕ∞}
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hcov : ContMDiffCovariantDerivative cov n)
    (X : ContMDiffSection I E n (TangentSpace I : M → Type _))
    (Y : ContMDiffSection I E (n + 1) (TangentSpace I : M → Type _)) :
    ContMDiff I (I.prod 𝓘(𝕜, E)) n
      (fun p : M =>
        (⟨p, (cov (fun q : M => Y q) p) (X p)⟩ :
          TotalSpace E (TangentSpace I : M → Type _))) := by
  have hY :
      ContMDiffOn I (I.prod 𝓘(𝕜, E)) (n + 1)
        (fun p : M =>
          (⟨p, Y p⟩ : TotalSpace E (TangentSpace I : M → Type _))) Set.univ :=
    Y.contMDiff.contMDiffOn
  have hcovY :
      ContMDiffOn I (I.prod 𝓘(𝕜, E →L[𝕜] E)) n
        (fun p : M =>
          (⟨p, cov (fun q : M => Y q) p⟩ :
            TotalSpace (E →L[𝕜] E)
              (fun p : M => TangentSpace I p →L[𝕜] TangentSpace I p))) Set.univ :=
    hcov.contMDiff.contMDiff hY
  have hX :
      ContMDiffOn I (I.prod 𝓘(𝕜, E)) n
        (fun p : M =>
          (⟨p, X p⟩ : TotalSpace E (TangentSpace I : M → Type _))) Set.univ :=
    X.contMDiff.contMDiffOn
  rw [← contMDiffOn_univ]
  simpa using hcovY.clm_bundle_apply hX

end CovariantDerivative
end
-- ====== end DifferentialGeometry/Geometry/Connection/TensorNabla/Connection/Smooth.lean ======
