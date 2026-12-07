-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Connection/TensorNabla/Naturality/MetricRestriction.lean, DifferentialGeometry/Geometry/Curvature/CurvatureOperator/Derivatives/Restriction.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Curvature.Naturality.OpenSubtype
import Submission.DG.Geometry.Connection.TensorNabla.Iterated.Basic
import Submission.DG.Geometry.Connection.TensorNabla.Naturality.OpenRestriction
import Submission.DG.Geometry.Curvature.Naturality.OpenRestriction
import Submission.DG.Geometry.Curvature.CurvatureOperator.Derivatives.Norm
import Submission.DG.Geometry.Metric.TensorInner.Tensor0S.Restriction

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Connection/TensorNabla/Naturality/MetricRestriction.lean ======
section


set_option autoImplicit false
noncomputable section
open Bundle Set Manifold
open scoped Manifold ContDiff

namespace DifferentialGeometry.Tensor0SBundle

open Geometry.Curvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
local instance : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by decide)
local instance : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by decide)

private theorem totalNabla0SFun_metric_restrictOpen
    (g : SmoothRiemannianMetric I M) (U : TopologicalSpace.Opens M) (s : ℕ)
    (AU : Tensor0SField (I := I) (M := U) (n := (∞ : WithTop ℕ∞)) s)
    (AM : Tensor0SField (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) s)
    (hA : ∀ (x : U) (slots : Fin s → TangentSpace I x), AU x slots = AM (x : M) slots)
    (x : U) (slots : Fin (s + 1) → TangentSpace I x) :
    totalNabla0SFun s (metricCov (g.restrictOpen U)) AU x slots =
      totalNabla0SFun s (metricCov g) AM (x : M) slots := by
  classical
  obtain ⟨X, hX⟩ := ContMDiffSection.exists_eq_at (I := I) (F := E)
    (V := TangentSpace I) (n := (⊤ : ℕ∞)) (x : M) (slots 0)
  let V : Fin s → ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M → Type _) :=
    fun q => (ContMDiffSection.exists_eq_at (I := I) (F := E)
      (V := TangentSpace I) (n := (⊤ : ℕ∞)) (x : M) (slots q.succ)).choose
  have hV (q : Fin s) : V q (x : M) = slots q.succ :=
    (ContMDiffSection.exists_eq_at (I := I) (F := E)
      (V := TangentSpace I) (n := (⊤ : ℕ∞)) (x : M) (slots q.succ)).choose_spec
  let XU := restrictOpenTangentSection U X
  let VU := fun q => restrictOpenTangentSection U (V q)
  have hslotsM : (Fin.cons (X (x : M)) (fun q => V q (x : M)) :
      Fin (s + 1) → TangentSpace I (x : M)) = slots := by
    funext q
    refine Fin.cases ?_ (fun p => ?_) q
    · exact hX
    · exact hV p
  have hslotsU : Fin.cons (XU x) (fun q => VU q x) = slots := by
    funext q
    refine Fin.cases ?_ (fun p => ?_) q
    · exact (restrictOpenTangentSection_apply U X x).trans hX
    · exact (restrictOpenTangentSection_apply U (V p) x).trans (hV p)
  have hl := (totalNabla0SFun_apply_section s (metricCov (g.restrictOpen U)) XU AU x
    (fun q => VU q x)).trans (nabla0SFun_eval_smooth_slots _ XU VU AU x)
  have hr := (totalNabla0SFun_apply_section s (metricCov g) X AM (x : M)
    (fun q => V q (x : M))).trans (nabla0SFun_eval_smooth_slots _ X V AM (x : M))
  rw [hslotsU] at hl
  rw [hslotsM] at hr
  rw [hl, hr]
  have hscalar : (fun y : U => AU y (fun q => VU q y)) =
      fun y : U => AM (y : M) (fun q => V q (y : M)) := by
    funext y
    simpa only [VU, restrictOpenTangentSection_apply] using hA y (fun q => VU q y)
  have hf : MDifferentiableAt I 𝓘(ℝ, ℝ)
      (fun y : M => AM y (fun q => V q y)) (x : M) :=
    (tensor0SField_eval_smooth_slots_contMDiffAt AM V (x : M)).mdifferentiableAt (by simp)
  apply congrArg₂ (· - ·)
  · rw [hscalar]
    exact (mvfderiv_restrictOpen U _ x (XU x) hf).trans
      (congrArg (fun v : TangentSpace I (x : M) =>
        mvfderiv (I := I) (fun y : M => AM y (fun q => V q y)) (x : M) v)
        (restrictOpenTangentSection_apply U X x))
  apply Finset.sum_congr rfl
  intro p _
  rw [hA]
  apply congrArg (AM (x : M))
  have hcov := (metricCov_restrictOpen_globalSection g U (V p) x (XU x)).trans
    (congrArg (fun v : TangentSpace I (x : M) =>
      (metricCov g (fun y : M => V p y) (x : M)) v)
      (restrictOpenTangentSection_apply U X x))
  ext q
  by_cases hqp : q = p
  · subst q
    simp only [Function.update_self]
    exact hcov
  · rw [Function.update_of_ne hqp, Function.update_of_ne hqp]
    exact restrictOpenTangentSection_apply U (V q) x

theorem totalNabla0SFun_metricCov_restrictOpen
    (g : SmoothRiemannianMetric I M) (U : TopologicalSpace.Opens M) (s : ℕ)
    (A : Tensor0SField (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) s) (x : U) :
    totalNabla0SFun s (metricCov (g.restrictOpen U)) (restrictOpen0S s A) x =
      totalNabla0SFun s (metricCov g) A (x : M) := by
  ext slots
  exact totalNabla0SFun_metric_restrictOpen g U s _ A (fun _ _ => rfl) x slots

end DifferentialGeometry.Tensor0SBundle
end
end
-- ====== end DifferentialGeometry/Geometry/Connection/TensorNabla/Naturality/MetricRestriction.lean ======

-- ====== begin DifferentialGeometry/Geometry/Curvature/CurvatureOperator/Derivatives/Restriction.lean ======
section


set_option autoImplicit false
noncomputable section
open Bundle Set Manifold
open scoped Manifold ContDiff

namespace DifferentialGeometry.CheegerGromovCompactness

open Geometry.Curvature DifferentialGeometry.Tensor0SBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
local instance : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by decide)
local instance : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by decide)

theorem curvCovDeriv_restrictOpen (g : SmoothRiemannianMetric I M)
    (U : TopologicalSpace.Opens M) (k : ℕ) (x : U)
    (slots : Fin (k + 4) → TangentSpace I x) :
    curvCovDeriv (g.restrictOpen U) k x slots = curvCovDeriv g k (x : M) slots := by
  induction k generalizing x with
  | zero =>
    change metricRm04 (g.restrictOpen U) x slots = metricRm04 g (x : M) slots
    rw [metricRm04_apply, metricRm04_apply]
    have hvec : vec4 (slots 0) (slots 1) (slots 2) (slots 3) = slots := by
      ext i
      fin_cases i <;> rfl
    have h := metricRm04StandardAt_restrictOpen g U x (slots 0) (slots 1) (slots 2) (slots 3)
    simp only [metricRm04StandardAt_apply, mfderiv_subtype_val_apply] at h
    rw [hvec] at h
    exact h
  | succ k ih =>
    change totalNabla0SFun (k + 4) (metricCov (g.restrictOpen U))
        (curvCovDeriv (g.restrictOpen U) k) x slots =
      totalNabla0SFun (k + 4) (metricCov g) (curvCovDeriv g k) (x : M) slots
    have hA : curvCovDeriv (g.restrictOpen U) k =
        restrictOpen0S (k + 4) (curvCovDeriv g k) := by
      ext y v
      exact ih y v
    rw [hA, totalNabla0SFun_metricCov_restrictOpen]
    rfl

theorem curvDerivNorm_restrictOpen (g : SmoothRiemannianMetric I M)
    (U : TopologicalSpace.Opens M) (k : ℕ) (x : U) :
    curvDerivNorm k (g.restrictOpen U) x = curvDerivNorm k g (x : M) := by
  have h : curvCovDeriv (g.restrictOpen U) k x = curvCovDeriv g k (x : M) := by
    ext slots
    exact curvCovDeriv_restrictOpen g U k x slots
  unfold curvDerivNorm curvDerivNormSq
  rw [normSq0S_restrictOpen_apply, h]

end DifferentialGeometry.CheegerGromovCompactness
end
end
-- ====== end DifferentialGeometry/Geometry/Curvature/CurvatureOperator/Derivatives/Restriction.lean ======
