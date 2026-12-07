-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Connection/TensorNabla/TotalPullback.lean, DifferentialGeometry/Geometry/Connection/TensorNabla/TotalHessian.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Connection.TensorNabla.Pullback
import Submission.DG.Geometry.Connection.TensorNabla.Iterated.Basic
import Submission.DG.Tensor.RSTensor.Functoriality.Pullback
import Submission.DG.Geometry.Connection.Hessian

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Connection/TensorNabla/TotalPullback.lean ======
section


set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Tensor0SBundle

open Bundle
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I ∞ M] [T2Space M]

theorem totalNabla0SFun_apply_eq_multilinear
    (s : Nat) (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (A : Tensor0SField (𝕜 := Real) (I := I) (M := M) (n := ∞) s)
    (x : M) (X : TangentSpace I x) (tail : Fin s → TangentSpace I x) :
    totalNabla0SFun s cov A x (Fin.cons X tail) =
      cov.multilinear s (fun y => A y) x X tail := by
  obtain ⟨Y, hY⟩ := ContMDiffSection.exists_eq_at
    (I := I) (F := E) (V := TangentSpace I) (n := (⊤ : ℕ∞)) x X
  choose V hV using fun i : Fin s => ContMDiffSection.exists_eq_at
    (I := I) (F := E) (V := TangentSpace I) (n := (⊤ : ℕ∞)) x (tail i)
  have htail : (fun i => V i x) = tail := funext hV
  rw [← hY, ← htail, totalNabla0SFun_apply_section,
    nabla0SFun_eval_smooth_slots]
  exact (CovariantDerivative.multilinear_apply cov s (fun i y => V i y)
    A.mdifferentiableAt (fun i => (V i).mdifferentiableAt) (Y x)).symm

theorem multilinear_pullback_eq_totalNabla0SFun
    (φ : ∀ x : M, TangentSpace I x ≃L[Real] TangentSpace I x)
    (hφ : ContMDiff I (I.prod 𝓘(Real, E →L[Real] E)) 1
      (fun x => (⟨x, (φ x).toContinuousLinearMap⟩ :
        TotalSpace (E →L[Real] E)
          (fun x => TangentSpace I x →L[Real] TangentSpace I x))))
    (s : Nat) (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (A : Tensor0SField (𝕜 := Real) (I := I) (M := M) (n := ∞) s)
    (x : M) (X : TangentSpace I x) (tail : Fin s → TangentSpace I x) :
    CovariantDerivative.multilinear
        (CovariantDerivative.pullbackFiberwiseLinearEquiv
          (fun y => (φ y).toLinearEquiv) hφ.clm_bundle_map cov) s
        (fun y => tensor0SPullbackCLE (I := I) (M := M) s (φ y).toLinearEquiv (A y))
        x (φ x X) tail =
      tensor0SPullbackCLE (I := I) (M := M) (s + 1) (φ x).toLinearEquiv
        (totalNabla0SFun s cov A x) (Fin.cons X tail) := by
  have hp := CovariantDerivative.multilinear_pullbackFiberwiseLinearEquiv
    φ hφ cov s A.mdifferentiableAt (φ x X)
  have hpull (y : M) :
      tensor0SPullbackCLE (I := I) (M := M) s (φ y).toLinearEquiv (A y) =
        (A y).compContinuousLinearMap (fun _ => (φ y).toContinuousLinearMap) := by
    apply tensor0SSpace_ext s y
    intro v
    simp only [tensor0SPullbackCLE_apply, tensor0SPullbackCLM_apply]
    rfl
  simp_rw [hpull]
  rw [hp, ContinuousMultilinearMap.compContinuousLinearMap_apply,
    tensor0SPullbackCLE_apply, tensor0SPullbackCLM_apply]
  have hslots : (fun i : Fin (s + 1) => (φ x).toLinearEquiv
      ((Fin.cons X tail : Fin (s + 1) → TangentSpace I x) i)) =
      Fin.cons (φ x X) (fun i => φ x (tail i)) := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> rfl
  rw [hslots, totalNabla0SFun_apply_eq_multilinear]
  rfl

end DifferentialGeometry.Tensor0SBundle
end
end
-- ====== end DifferentialGeometry/Geometry/Connection/TensorNabla/TotalPullback.lean ======

-- ====== begin DifferentialGeometry/Geometry/Connection/TensorNabla/TotalHessian.lean ======
section


noncomputable section

namespace DifferentialGeometry.Tensor0SBundle

open Bundle CovariantDerivative
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners Real E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]

theorem totalNabla0S_curryLeft_eq_multilinear
    (s : Nat) (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (A : Tensor0SField (𝕜 := Real) (I := I) (M := M) (n := ∞) s)
    (hreg : TotalNabla0SRegular s cov A) (x : M) :
    Bundle.continuousMultilinearMap.curryLeftEquiv
        (𝕜 := ℝ) (F := E) (E := TangentSpace I) s x
        (totalNabla0S s cov A hreg x) =
      cov.multilinear s (fun y => A y) x := by
  ext X tail
  change totalNabla0SFun s cov A x (Fin.cons X tail) = _
  exact totalNabla0SFun_apply_eq_multilinear s cov A x X tail

theorem totalNabla0SFun_totalNabla0S_apply_eq_hessian
    (s : Nat) (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (A : Tensor0SField (𝕜 := Real) (I := I) (M := M) (n := ∞) s)
    (hreg : TotalNabla0SRegular s cov A)
    (x : M) (X Y : TangentSpace I x) (tail : Fin s → TangentSpace I x) :
    totalNabla0SFun (s + 1) cov (totalNabla0S s cov A hreg) x
        (Fin.cons X (Fin.cons Y tail)) =
      (cov.multilinear s).hessian cov (fun y => A y) x X Y tail := by
  obtain ⟨Z, hZ⟩ := ContMDiffSection.exists_eq_at
    (I := I) (F := E) (V := TangentSpace I) (n := (⊤ : ℕ∞)) x Y
  let B := totalNabla0S s cov A hreg
  have hDB : (fun y => Bundle.continuousMultilinearMap.curryLeftEquiv
      (𝕜 := ℝ) (F := E) (E := TangentSpace I) s y (B y)) =
      (fun y => cov.multilinear s (fun z => A z) y) := by
    exact funext (totalNabla0S_curryLeft_eq_multilinear s cov A hreg)
  have hD : MDifferentiableAt I
      (I.prod 𝓘(ℝ, E →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin s => E) ℝ))
      (fun y => TotalSpace.mk'
        (E →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin s => E) ℝ) y
        (cov.multilinear s (fun z => A z) y)) x := by
    change MDifferentiableAt I _ (fun y => TotalSpace.mk' _ y
      ((fun z => cov.multilinear s (fun w => A w) z) y)) x
    rw [← hDB]
    exact B.mdifferentiableAt.multilinear_bundle_curry_left
  have hAB : (fun y => Bundle.continuousMultilinearMap.curryLeftEquiv
      (𝕜 := ℝ) (F := E) (E := TangentSpace I) s y (B y) (Z y)) =
      (fun y => cov.multilinear s (fun z => A z) y (Z y)) := by
    funext y
    ext v
    change B y (Fin.cons (Z y) v) = _
    exact totalNabla0SFun_apply_eq_multilinear s cov A y (Z y) v
  erw [← hZ, totalNabla0SFun_apply_eq_multilinear,
    multilinear_apply_succ cov s B.mdifferentiableAt Z.mdifferentiableAt,
    hAB, totalNabla0S_apply, totalNabla0SFun_apply_eq_multilinear,
    hessian_apply (cov.multilinear s) cov hD Z.mdifferentiableAt]
  rfl

end DifferentialGeometry.Tensor0SBundle
end
end
-- ====== end DifferentialGeometry/Geometry/Connection/TensorNabla/TotalHessian.lean ======
