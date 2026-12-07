-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/StandardSolution/CovariantTimeNorm.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/StandardSolution/CovariantTimeTrace.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/StandardSolution/CovariantTimeProduct.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/StandardSolution/CovariantTimeAlgebra.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/StandardSolution/RicciActionExpression.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/StandardSolution/TimeExpression.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.StandardSolution.MetricCompatibleTimeDerivative
import Submission.DG.Geometry.Metric.InverseTimeDerivative
import Submission.DG.Geometry.Metric.QuadraticBounds.FiniteArrayNorm
import Submission.DG.Geometry.Metric.TensorInner.Cotangent.Riemannian
import Submission.DG.Geometry.Operator.Laplacian.Rough
import Submission.DG.Tensor.RSTensor.Coordinates.Components
import Submission.DG.Tensor.Multilinear.Bundle.TensorProduct
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.StandardSolution.ResidualExpression
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.StandardSolution.CovariantTimeRegularity
import Submission.DG.Geometry.Metric.TensorInner.Cotangent.InverseMetric
import Submission.DG.Geometry.Flow.RicciFlow.Evolution.Curvature.Derivatives.Commutator.SecondTermBound

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/StandardSolution/CovariantTimeNorm.lean ======
section


set_option autoImplicit false
noncomputable section
open Set Bundle Manifold DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff BigOperators
namespace DifferentialGeometry.PDE.RicciFlow
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [BoundarylessManifold I M]

theorem ricciTimeCorrection_component {ι : Type*} [Fintype ι] [DecidableEq ι]
    {s : ℕ} {x : M} (g : SmoothRiemannianMetric I M) (T : Tensor0SSpace s I x)
    (basis : Module.Basis ι ℝ (TangentSpace I x))
    (horth : ∀ i j, g.inner x (basis i) (basis j) = if i = j then (1 : ℝ) else 0)
    (m : Fin s → ι) :
    tensor0SComponent (ricciTimeCorrection g T) (fun i => basis i) m =
      covariantEndomorphismActionArray (fun i j => ricciTensor g x (basis i) (basis j))
        (fun n => tensor0SComponent T (fun i => basis i) n) m := by
  have hinv := metricInverseInBasis_identity_of_orthonormal g basis horth
  have hrepr (k i : ι) : basis.repr (ricciSharp g x (basis k)) i =
      ricciTensor g x (basis k) (basis i) := by
    rw [basis_repr_eq_sum_inv_inner g x basis identityInvMetric hinv]
    simp only [inner_ricciSharp, identityInvMetric, diagonalInvMetric]
    simp
  have hexp (k : ι) : ricciSharp g x (basis k) =
      ∑ j : ι, ricciTensor g x (basis k) (basis j) • basis j := by
    conv_lhs => rw [← basis.sum_repr (ricciSharp g x (basis k))]
    simp only [hrepr]
  rw [tensor0SComponent_apply, ricciTimeCorrection_apply]
  unfold covariantEndomorphismActionArray
  apply Finset.sum_congr rfl
  intro q _
  rw [hexp (m q)]
  have hs := T.toModel.toMultilinearMap.map_update_sum Finset.univ q
    (fun j => ricciTensor g x (basis (m q)) (basis j) • basis j) (fun a => basis (m a))
  change T (Function.update (fun a => basis (m a)) q
    (∑ j : ι, ricciTensor g x (basis (m q)) (basis j) • basis j)) =
      ∑ j : ι, T (Function.update (fun a => basis (m a)) q
        (ricciTensor g x (basis (m q)) (basis j) • basis j)) at hs
  rw [hs]
  apply Finset.sum_congr rfl
  intro j _
  rw [T.map_update_smul, smul_eq_mul]
  congr 1
  apply congrArg T
  funext a
  by_cases ha : a = q
  · subst a
    simp only [Function.update_self]
  · simp only [Function.update_of_ne ha]

theorem ricciReaction_eq_two_inner_timeCorrection {ι : Type*} [Fintype ι] [DecidableEq ι]
    {s : ℕ} {x : M} (g : SmoothRiemannianMetric I M) (T : Tensor0SSpace s I x)
    (basis : Module.Basis ι ℝ (TangentSpace I x))
    (horth : ∀ i j, g.inner x (basis i) (basis j) = if i = j then (1 : ℝ) else 0) :
    metricVariationContract identityInvMetric (fun i j => ricciTensor g x (basis i) (basis j))
      (fun m => tensor0SComponent T (fun i => basis i) m)
      (fun m => tensor0SComponent T (fun i => basis i) m) =
        2 * inner0S g x s (ricciTimeCorrection g T) T := by
  rw [metricVariationContract_identityInvMetric]
  rw [inner0S_eq_coord g x s basis identityInvMetric
    (metricInverseInBasis_identity_of_orthonormal g basis horth)]
  rw [coordInner0S_identity_eq_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro m _
  rw [ricciTimeCorrection_component g T basis horth m]
  exact mul_comm _ _

theorem hasDerivWithinAt_normSq0S_covariantTime {ι : Type*} [Finite ι] [DecidableEq ι]
    {s : ℕ} {x : M} (g : ℝ → SmoothRiemannianMetric I M)
    (T : ℝ → Tensor0SSpace s I x) (Tdot : Tensor0SSpace s I x)
    (J : Set ℝ) (t : ℝ) (hJ : UniqueDiffWithinAt ℝ J t)
    (basis : Module.Basis ι ℝ (TangentSpace I x))
    (horth : ∀ i j, (g t).inner x (basis i) (basis j) = if i = j then (1 : ℝ) else 0)
    (hflow : ∀ v w : TangentSpace I x,
      HasDerivWithinAt (fun r => (g r).inner x v w) (-2 * ricciTensor (g t) x v w) J t)
    (hT : ∀ v : Fin s → TangentSpace I x,
      HasDerivWithinAt (fun r => T r v) (Tdot v) J t) :
    HasDerivWithinAt (fun r => normSq0S (g r) x s (T r))
      (2 * inner0S (g t) x s (covariantTimeDerivWithin g T J t) (T t)) J t := by
  let _ := Fintype.ofFinite ι
  let B := fun r => basisInvMetric (g r) x basis
  let ric := fun i j => ricciTensor (g t) x (basis i) (basis j)
  have hinv (r : ℝ) : MetricInverseInBasis (g r) x basis (B r) := basisInvMetric_isInverse (g r) x basis
  have hB : B t = identityInvMetric := MetricInverseInBasis.unique (g t) x basis _ _ (hinv t)
    (metricInverseInBasis_identity_of_orthonormal (g t) basis horth)
  have hd := hasDerivWithinAt_normSq0S_of_metric_variation (fun r => g r) B
    (fun i j => 2 * ∑ a : ι, ∑ b : ι, B t i a * B t j b * ric a b) ric T
    (fun m => tensor0SComponent Tdot (fun i => basis i) m) Tdot basis hinv
    (fun i j => DifferentialGeometry.Geometry.Metric.basisInvMetric_hasDerivWithinAt_ricciFlow g x basis J t hflow i j)
    (fun m => hT (fun a => basis (m a))) (fun _ => rfl) (fun _ _ => rfl)
  have he : covariantTimeDerivWithin g T J t = Tdot + ricciTimeCorrection (g t) (T t) := by
    have hh : derivWithin T J t = Tdot := (hasDerivWithinAt_tensor0S_of_eval T Tdot J t hT).derivWithin hJ
    exact congrArg (fun U : Tensor0SSpace s I x => U + ricciTimeCorrection (g t) (T t)) hh
  apply hd.congr_deriv
  rw [hB]
  change metricVariationContract identityInvMetric
    (fun i j => ricciTensor (g t) x (basis i) (basis j))
    (fun m => tensor0SComponent (T t) (fun i => basis i) m)
    (fun m => tensor0SComponent (T t) (fun i => basis i) m) + 2 * inner0S (g t) x s Tdot (T t) = _
  rw [ricciReaction_eq_two_inner_timeCorrection (g t) (T t) basis horth, he, inner0S_add_left]
  ring
end DifferentialGeometry.PDE.RicciFlow
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/StandardSolution/CovariantTimeNorm.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/StandardSolution/CovariantTimeTrace.lean ======
section


set_option autoImplicit false
noncomputable section
open Set Bundle Manifold DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Metric
open scoped Manifold ContDiff BigOperators
namespace DifferentialGeometry.PDE.RicciFlow

private theorem trace_ricStar {ι : Type*} [Fintype ι] {s : ℕ}
    (R : ι → ι → ℝ) (hR : ∀ i j, R i j = R j i)
    (A : (Fin (s + 2) → ι) → ℝ) (m : Fin s → ι) :
    (∑ i : ι, covariantEndomorphismActionArray R A (Fin.cons i (Fin.cons i m))) =
      covariantEndomorphismActionArray R (fun n => ∑ i : ι, A (Fin.cons i (Fin.cons i n))) m +
        2 * ∑ i : ι, ∑ j : ι, R i j * A (Fin.cons i (Fin.cons j m)) := by
  classical
  have he (i : ι) : covariantEndomorphismActionArray R A (Fin.cons i (Fin.cons i m)) =
      (∑ j : ι, R i j * A (Fin.cons j (Fin.cons i m))) +
        ((∑ j : ι, R i j * A (Fin.cons i (Fin.cons j m))) +
          ∑ q : Fin s, ∑ j : ι, R (m q) j * A (Fin.cons i (Fin.cons i (Function.update m q j)))) := by
    simp only [covariantEndomorphismActionArray, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
      Fin.update_cons_zero, ← Fin.cons_update]
  have hswap : (∑ i : ι, ∑ j : ι, R i j * A (Fin.cons j (Fin.cons i m))) =
      ∑ i : ι, ∑ j : ι, R i j * A (Fin.cons i (Fin.cons j m)) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [hR j i]
  have htail : (∑ i : ι, ∑ q : Fin s, ∑ j : ι,
      R (m q) j * A (Fin.cons i (Fin.cons i (Function.update m q j)))) =
        covariantEndomorphismActionArray R (fun n => ∑ i : ι, A (Fin.cons i (Fin.cons i n))) m := by
    rw [Finset.sum_comm]
    unfold covariantEndomorphismActionArray
    apply Finset.sum_congr rfl
    intro q _
    rw [Finset.sum_comm]
    simp only [Finset.mul_sum]
  simp only [he, Finset.sum_add_distrib]
  rw [hswap, htail]
  ring

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private theorem trace_eq_basis {ι : Type*} [Fintype ι] [DecidableEq ι] {s : ℕ} {x : M}
    (g : SmoothRiemannianMetric I M) (basis : Module.Basis ι ℝ (TangentSpace I x))
    (B : ι → ι → ℝ) (hB : MetricInverseInBasis g x basis B) (T : Tensor0SSpace (s + 2) I x) :
    metricTraceFirstTwo0STensor g T = metricTrace0S2TensorInBasis basis B T := by
  apply tensor0SSpace_ext s x
  intro v
  rw [metricTraceFirstTwo0STensor_apply, metricTrace0S2TensorInBasis_apply]
  exact metricTraceFirstTwo0SAt_eq_sum_basis g basis B hB T v

omit [FiniteDimensional ℝ E] in
private theorem trace_basis_component {ι : Type*} [Fintype ι] {s : ℕ} {x : M}
    (basis : Module.Basis ι ℝ (TangentSpace I x)) (B : ι → ι → ℝ)
    (T : Tensor0SSpace (s + 2) I x) (m : Fin s → ι) :
    component0S basis (metricTrace0S2TensorInBasis basis B T) m =
      ∑ i : ι, ∑ j : ι, B i j * component0S basis T (Fin.cons i (Fin.cons j m)) := by
  rw [component0S_apply, metricTrace0S2TensorInBasis_apply]
  unfold metricTrace0S2InBasis
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  rw [component0S_apply]
  apply congrArg T
  funext q
  refine Fin.cases ?_ (fun q1 => ?_) q
  · rfl
  · refine Fin.cases ?_ (fun _ => ?_) q1 <;> rfl

private theorem trace_component_orthonormal {ι : Type*} [Fintype ι] [DecidableEq ι]
    {s : ℕ} {x : M} (g : SmoothRiemannianMetric I M)
    (basis : Module.Basis ι ℝ (TangentSpace I x))
    (horth : ∀ i j, g.inner x (basis i) (basis j) = if i = j then (1 : ℝ) else 0)
    (T : Tensor0SSpace (s + 2) I x) (m : Fin s → ι) :
    component0S basis (metricTraceFirstTwo0STensor g T) m =
      ∑ i : ι, component0S basis T (Fin.cons i (Fin.cons i m)) := by
  rw [trace_eq_basis g basis identityInvMetric
    (metricInverseInBasis_identity_of_orthonormal g basis horth), trace_basis_component]
  simp only [identityInvMetric, diagonalInvMetric, ite_mul, one_mul, zero_mul]
  apply Finset.sum_congr rfl
  intro i _
  simp

variable [T2Space M] [BoundarylessManifold I M]

theorem ricciTimeCorrection_metricTrace {ι : Type*} [Fintype ι] [DecidableEq ι]
    {s : ℕ} {x : M} (g : SmoothRiemannianMetric I M) (T : Tensor0SSpace (s + 2) I x)
    (basis : Module.Basis ι ℝ (TangentSpace I x))
    (horth : ∀ i j, g.inner x (basis i) (basis j) = if i = j then (1 : ℝ) else 0) :
    metricTraceFirstTwo0STensor g (ricciTimeCorrection g T) =
      ricciTimeCorrection g (metricTraceFirstTwo0STensor g T) +
        (2 : ℝ) • metricTrace0S2TensorInBasis basis
          (fun i j => ricciTensor g x (basis i) (basis j)) T := by
  apply ext0S_basis basis
  intro m
  rw [component0S_add, component0S_smul, trace_basis_component,
    trace_component_orthonormal g basis horth]
  have hc (r : ℕ) (V : Tensor0SSpace r I x) (n : Fin r → ι) :
      component0S basis (ricciTimeCorrection g V) n =
        covariantEndomorphismActionArray (fun i j => ricciTensor g x (basis i) (basis j))
          (fun v => component0S basis V v) n :=
    ricciTimeCorrection_component g V basis horth n
  simp only [hc]
  have he : (fun n => component0S basis (metricTraceFirstTwo0STensor g T) n) =
      (fun n => ∑ i : ι, component0S basis T (Fin.cons i (Fin.cons i n))) :=
    funext (trace_component_orthonormal g basis horth T)
  rw [he]
  exact trace_ricStar (fun i j => ricciTensor g x (basis i) (basis j))
    (fun i j => ricciTensor_symm g x (basis i) (basis j)) (component0S basis T) m

omit [T2Space M] [BoundarylessManifold I M] in
private theorem basis_inverse_orthonormal {ι : Type*} [Finite ι] [DecidableEq ι]
    {x : M} (g : SmoothRiemannianMetric I M) (basis : Module.Basis ι ℝ (TangentSpace I x))
    (horth : ∀ i j, g.inner x (basis i) (basis j) = if i = j then (1 : ℝ) else 0) (i j : ι) :
    basisInvMetric g x basis i j = if i = j then (1 : ℝ) else 0 := by
  let _ := Fintype.ofFinite ι
  have hh := (basisInvMetric_isInverse g x basis i j).1
  simpa only [horth, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] using hh

theorem hasDerivWithinAt_metricTrace {ι : Type*} [Fintype ι] [DecidableEq ι]
    {s : ℕ} {x : M} (g : ℝ → SmoothRiemannianMetric I M)
    (T : ℝ → Tensor0SSpace (s + 2) I x) (Tdot : Tensor0SSpace (s + 2) I x)
    (J : Set ℝ) (t : ℝ) (basis : Module.Basis ι ℝ (TangentSpace I x))
    (horth : ∀ i j, (g t).inner x (basis i) (basis j) = if i = j then (1 : ℝ) else 0)
    (hRF : ∀ v w : TangentSpace I x,
      HasDerivWithinAt (fun r => (g r).inner x v w) (-2 * ricciTensor (g t) x v w) J t)
    (hT : ∀ v : Fin (s + 2) → TangentSpace I x,
      HasDerivWithinAt (fun r => T r v) (Tdot v) J t) :
    HasDerivWithinAt (fun r => metricTraceFirstTwo0STensor (g r) (T r))
      (metricTraceFirstTwo0STensor (g t) Tdot + (2 : ℝ) • metricTrace0S2TensorInBasis basis
        (fun i j => ricciTensor (g t) x (basis i) (basis j)) (T t)) J t := by
  classical
  have hB (i j : ι) := basis_inverse_orthonormal (g t) basis horth i j
  have hInv (i j : ι) : HasDerivWithinAt (fun r => basisInvMetric (g r) x basis i j)
      (2 * ricciTensor (g t) x (basis i) (basis j)) J t := by
    have hh := basisInvMetric_hasDerivWithinAt_ricciFlow g x basis J t hRF i j
    simpa only [hB, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true] using hh
  apply hasDerivWithinAt_tensor0S_of_eval
  intro v
  have hh := HasDerivWithinAt.fun_sum (u := Finset.univ) (fun (i : ι) _ =>
    HasDerivWithinAt.fun_sum (u := Finset.univ) (fun (j : ι) _ =>
      (hInv i j).mul (hT (metricTraceInput (basis i) (basis j) v))))
  have he : (fun r => ∑ i : ι, ∑ j : ι,
      basisInvMetric (g r) x basis i j * T r (metricTraceInput (basis i) (basis j) v)) =
        (fun r => metricTraceFirstTwo0STensor (g r) (T r) v) := by
    funext r
    rw [metricTraceFirstTwo0STensor_apply,
      metricTraceFirstTwo0SAt_eq_sum_basis (g r) basis _ (basisInvMetric_isInverse (g r) x basis)]
    rfl
  change HasDerivWithinAt (fun r => ∑ i : ι, ∑ j : ι,
    basisInvMetric (g r) x basis i j * T r (metricTraceInput (basis i) (basis j) v)) _ J t at hh
  rw [he] at hh
  apply hh.congr_deriv
  change (∑ i : ι, ∑ j : ι,
    ((2 * ricciTensor (g t) x (basis i) (basis j)) * T t (metricTraceInput (basis i) (basis j) v) +
      basisInvMetric (g t) x basis i j * Tdot (metricTraceInput (basis i) (basis j) v))) =
        metricTraceFirstTwo0STensor (g t) Tdot v +
          2 * metricTrace0S2TensorInBasis basis (fun i j => ricciTensor (g t) x (basis i) (basis j)) (T t) v
  rw [metricTraceFirstTwo0STensor_apply,
    metricTraceFirstTwo0SAt_eq_sum_basis (g t) basis _ (basisInvMetric_isInverse (g t) x basis),
    metricTrace0S2TensorInBasis_apply]
  simp only [metricTrace0S2InBasis, Finset.sum_add_distrib, mul_assoc, Finset.mul_sum]
  ring

theorem covariantTimeDerivWithin_metricTrace {ι : Type*} [Finite ι] [DecidableEq ι]
    {s : ℕ} {x : M} (g : ℝ → SmoothRiemannianMetric I M)
    (T : ℝ → Tensor0SSpace (s + 2) I x) (Tdot : Tensor0SSpace (s + 2) I x)
    (J : Set ℝ) (t : ℝ) (hJ : UniqueDiffWithinAt ℝ J t)
    (basis : Module.Basis ι ℝ (TangentSpace I x))
    (horth : ∀ i j, (g t).inner x (basis i) (basis j) = if i = j then (1 : ℝ) else 0)
    (hRF : ∀ v w : TangentSpace I x,
      HasDerivWithinAt (fun r => (g r).inner x v w) (-2 * ricciTensor (g t) x v w) J t)
    (hT : ∀ v : Fin (s + 2) → TangentSpace I x,
      HasDerivWithinAt (fun r => T r v) (Tdot v) J t) :
    covariantTimeDerivWithin g (fun r => metricTraceFirstTwo0STensor (g r) (T r)) J t =
      metricTraceFirstTwo0STensor (g t) (covariantTimeDerivWithin g T J t) := by
  let _ := Fintype.ofFinite ι
  have hd : derivWithin T J t = Tdot := (hasDerivWithinAt_tensor0S_of_eval T Tdot J t hT).derivWithin hJ
  let R := metricTrace0S2TensorInBasis basis (fun i j => ricciTensor (g t) x (basis i) (basis j)) (T t)
  have htr : derivWithin (fun r => metricTraceFirstTwo0STensor (g r) (T r)) J t =
      metricTraceFirstTwo0STensor (g t) Tdot + (2 : ℝ) • R :=
    (hasDerivWithinAt_metricTrace g T Tdot J t basis horth hRF hT).derivWithin hJ
  have ha (A B : Tensor0SSpace (s + 2) I x) :
      metricTraceFirstTwo0STensor (g t) (A + B) =
        metricTraceFirstTwo0STensor (g t) A + metricTraceFirstTwo0STensor (g t) B := by
    apply tensor0SSpace_ext s x
    intro v
    rw [Tensor0SSpace.add_apply, metricTraceFirstTwo0STensor_apply,
      metricTraceFirstTwo0STensor_apply, metricTraceFirstTwo0STensor_apply]
    exact metricTraceFirstTwo0SAt_add (g t) A B v
  change derivWithin (fun r => metricTraceFirstTwo0STensor (g r) (T r)) J t +
    ricciTimeCorrection (g t) (metricTraceFirstTwo0STensor (g t) (T t)) = _
  calc _ = (metricTraceFirstTwo0STensor (g t) Tdot + (2 : ℝ) • R) +
      ricciTimeCorrection (g t) (metricTraceFirstTwo0STensor (g t) (T t)) :=
        congrArg (fun V : Tensor0SSpace s I x => V +
          ricciTimeCorrection (g t) (metricTraceFirstTwo0STensor (g t) (T t))) htr
    _ = metricTraceFirstTwo0STensor (g t) Tdot +
        (ricciTimeCorrection (g t) (metricTraceFirstTwo0STensor (g t) (T t)) + (2 : ℝ) • R) := by module
    _ = metricTraceFirstTwo0STensor (g t) Tdot +
        metricTraceFirstTwo0STensor (g t) (ricciTimeCorrection (g t) (T t)) := by
          rw [ricciTimeCorrection_metricTrace (g t) (T t) basis horth]
    _ = metricTraceFirstTwo0STensor (g t) (Tdot + ricciTimeCorrection (g t) (T t)) := (ha _ _).symm
    _ = _ := congrArg (fun V : Tensor0SSpace (s + 2) I x =>
      metricTraceFirstTwo0STensor (g t) (V + ricciTimeCorrection (g t) (T t))) hd.symm
end DifferentialGeometry.PDE.RicciFlow
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/StandardSolution/CovariantTimeTrace.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/StandardSolution/CovariantTimeProduct.lean ======
section


set_option autoImplicit false
noncomputable section
open Set Bundle Manifold DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature Bundle.continuousMultilinearMap
open scoped Manifold ContDiff BigOperators
namespace DifferentialGeometry.PDE.RicciFlow
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private theorem castAdd_ne_natAdd {s q : ℕ} (a : Fin s) (b : Fin q) :
    Fin.castAdd q a ≠ Fin.natAdd s b := by
  intro h
  have hh := Fin.val_eq_of_eq h
  simp only [Fin.val_castAdd, Fin.val_natAdd] at hh
  omega

omit [FiniteDimensional ℝ E] in
private theorem product_eval {s q : ℕ} {x : M}
    (A : Tensor0SSpace s I x) (B : Tensor0SSpace q I x)
    (v : Fin (s + q) → TangentSpace I x) :
    (productFun (F := E) (E := TangentSpace I) A B : Tensor0SSpace (s + q) I x) v =
      A (v ∘ Fin.castAdd q) * B (v ∘ Fin.natAdd s) := by
  exact product_fun_apply A B v

theorem hasDerivWithinAt_tensor0S_product {s q : ℕ} {x : M}
    (A : ℝ → Tensor0SSpace s I x) (B : ℝ → Tensor0SSpace q I x)
    (Adot : Tensor0SSpace s I x) (Bdot : Tensor0SSpace q I x) (J : Set ℝ) (t : ℝ)
    (hA : ∀ v : Fin s → TangentSpace I x, HasDerivWithinAt (fun r => A r v) (Adot v) J t)
    (hB : ∀ v : Fin q → TangentSpace I x, HasDerivWithinAt (fun r => B r v) (Bdot v) J t) :
    HasDerivWithinAt (fun r => (productFun (F := E) (E := TangentSpace I) (A r) (B r) :
      Tensor0SSpace (s + q) I x))
      (productFun (F := E) (E := TangentSpace I) Adot (B t) +
        productFun (F := E) (E := TangentSpace I) (A t) Bdot) J t := by
  apply hasDerivWithinAt_tensor0S_of_eval (I := I)
  intro v
  have hh := (hA (v ∘ Fin.castAdd q)).mul (hB (v ∘ Fin.natAdd s))
  convert hh using 1 <;> try rfl
  · funext r
    exact product_eval (A r) (B r) v
  · exact (Tensor0SSpace.add_apply (s + q) x
      (productFun (F := E) (E := TangentSpace I) Adot (B t))
      (productFun (F := E) (E := TangentSpace I) (A t) Bdot) v).trans
        (congrArg₂ (fun z w : ℝ => z + w) (product_eval Adot (B t) v) (product_eval (A t) Bdot v))

variable [T2Space M] [BoundarylessManifold I M]

theorem ricciTimeCorrection_product {s q : ℕ} {x : M}
    (g : SmoothRiemannianMetric I M) (A : Tensor0SSpace s I x) (B : Tensor0SSpace q I x) :
    ricciTimeCorrection g (productFun (F := E) (E := TangentSpace I) A B) =
      productFun (F := E) (E := TangentSpace I) (ricciTimeCorrection g A) B +
        productFun (F := E) (E := TangentSpace I) A (ricciTimeCorrection g B) := by
  apply tensor0SSpace_ext (I := I) (s + q) x
  intro v
  have hsplit : (∑ k : Fin (s + q),
      A (Function.update v k (ricciSharp g x (v k)) ∘ Fin.castAdd q) *
        B (Function.update v k (ricciSharp g x (v k)) ∘ Fin.natAdd s)) =
          (∑ a : Fin s, A (Function.update (v ∘ Fin.castAdd q) a (ricciSharp g x (v (Fin.castAdd q a))))) *
              B (v ∘ Fin.natAdd s) + A (v ∘ Fin.castAdd q) *
          (∑ b : Fin q, B (Function.update (v ∘ Fin.natAdd s) b (ricciSharp g x (v (Fin.natAdd s b))))) := by
    rw [Fin.sum_univ_add, Finset.sum_mul, Finset.mul_sum]
    congr 1
    · apply Finset.sum_congr rfl
      intro a _
      rw [Function.update_comp_eq_of_injective v (Fin.castAdd_injective s q),
        Function.update_comp_eq_of_forall_ne v _ (fun b => Ne.symm (castAdd_ne_natAdd a b))]
    · apply Finset.sum_congr rfl
      intro b _
      rw [Function.update_comp_eq_of_forall_ne v _ (fun a => castAdd_ne_natAdd a b),
        Function.update_comp_eq_of_injective v (Fin.natAdd_injective q s)]
  have he := ricciTimeCorrection_apply g (productFun (F := E) (E := TangentSpace I) A B) v
  have hs := Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl
    (fun k _ => product_eval A B (Function.update v k (ricciSharp g x (v k))))
  have hr : (productFun (F := E) (E := TangentSpace I) (ricciTimeCorrection g A) B +
      productFun (F := E) (E := TangentSpace I) A (ricciTimeCorrection g B) : Tensor0SSpace (s + q) I x) v =
        (ricciTimeCorrection g A (v ∘ Fin.castAdd q)) * B (v ∘ Fin.natAdd s) +
          A (v ∘ Fin.castAdd q) * (ricciTimeCorrection g B (v ∘ Fin.natAdd s)) :=
    (Tensor0SSpace.add_apply (s + q) x _ _ v).trans
      (congrArg₂ (fun z w : ℝ => z + w) (product_eval (ricciTimeCorrection g A) B v)
        (product_eval A (ricciTimeCorrection g B) v))
  exact (he.trans (hs.trans hsplit)).trans ((hr.trans
    (congrArg₂ (fun z w : ℝ => z * B (v ∘ Fin.natAdd s) + A (v ∘ Fin.castAdd q) * w)
      (ricciTimeCorrection_apply g A (v ∘ Fin.castAdd q))
      (ricciTimeCorrection_apply g B (v ∘ Fin.natAdd s)))).symm)

theorem covariantTimeDerivWithin_product {s q : ℕ} {x : M}
    (g : ℝ → SmoothRiemannianMetric I M)
    (A : ℝ → Tensor0SSpace s I x) (B : ℝ → Tensor0SSpace q I x)
    (Adot : Tensor0SSpace s I x) (Bdot : Tensor0SSpace q I x)
    (J : Set ℝ) (t : ℝ) (hJ : UniqueDiffWithinAt ℝ J t)
    (hA : ∀ v : Fin s → TangentSpace I x, HasDerivWithinAt (fun r => A r v) (Adot v) J t)
    (hB : ∀ v : Fin q → TangentSpace I x, HasDerivWithinAt (fun r => B r v) (Bdot v) J t) :
    covariantTimeDerivWithin g
      (fun r => productFun (F := E) (E := TangentSpace I) (A r) (B r)) J t =
        productFun (F := E) (E := TangentSpace I) (covariantTimeDerivWithin g A J t) (B t) +
          productFun (F := E) (E := TangentSpace I) (A t) (covariantTimeDerivWithin g B J t) := by
  have ha : derivWithin A J t = Adot := (hasDerivWithinAt_tensor0S_of_eval A Adot J t hA).derivWithin hJ
  have hb : derivWithin B J t = Bdot := (hasDerivWithinAt_tensor0S_of_eval B Bdot J t hB).derivWithin hJ
  let P : ℝ → Tensor0SSpace (s + q) I x := fun r => productFun (F := E) (E := TangentSpace I) (A r) (B r)
  let Pdot : Tensor0SSpace (s + q) I x := productFun (F := E) (E := TangentSpace I) Adot (B t) +
    productFun (F := E) (E := TangentSpace I) (A t) Bdot
  have hprod : HasDerivWithinAt P Pdot J t := hasDerivWithinAt_tensor0S_product A B Adot Bdot J t hA hB
  have hp : derivWithin P J t = Pdot := hprod.derivWithin hJ
  have hca : covariantTimeDerivWithin g A J t = Adot + ricciTimeCorrection (g t) (A t) :=
    congrArg (fun V : Tensor0SSpace s I x => V + ricciTimeCorrection (g t) (A t)) ha
  have hcb : covariantTimeDerivWithin g B J t = Bdot + ricciTimeCorrection (g t) (B t) :=
    congrArg (fun V : Tensor0SSpace q I x => V + ricciTimeCorrection (g t) (B t)) hb
  have hcp : covariantTimeDerivWithin g P J t = Pdot + ricciTimeCorrection (g t) (P t) :=
    congrArg (fun V : Tensor0SSpace (s + q) I x => V + ricciTimeCorrection (g t) (P t)) hp
  change covariantTimeDerivWithin g P J t = _
  rw [hcp, hca, hcb, ricciTimeCorrection_product]
  apply tensor0SSpace_ext (s + q) x
  intro v
  let C := ricciTimeCorrection (g t) (A t)
  let D := ricciTimeCorrection (g t) (B t)
  let va := v ∘ Fin.castAdd q
  let vb := v ∘ Fin.natAdd s
  have hv (U V : Tensor0SSpace (s + q) I x) : (U + V) v = U v + V v :=
    Tensor0SSpace.add_apply (s + q) x U V v
  let C₁ : Tensor0SSpace (s + q) I x := productFun (F := E) (E := TangentSpace I) C (B t)
  let C₂ : Tensor0SSpace (s + q) I x := productFun (F := E) (E := TangentSpace I) (A t) D
  let Q₁ : Tensor0SSpace (s + q) I x := productFun (F := E) (E := TangentSpace I) (Adot + C) (B t)
  let Q₂ : Tensor0SSpace (s + q) I x := productFun (F := E) (E := TangentSpace I) (A t) (Bdot + D)
  have hL : (Pdot + (C₁ + C₂)) v =
        (Adot va * B t vb + A t va * Bdot vb) + (C va * B t vb + A t va * D vb) :=
    (hv _ _).trans (congrArg₂ (fun z w : ℝ => z + w)
      ((hv _ _).trans (congrArg₂ (fun z w : ℝ => z + w)
        (product_eval Adot (B t) v) (product_eval (A t) Bdot v)))
      ((hv _ _).trans (congrArg₂ (fun z w : ℝ => z + w)
        (product_eval C (B t) v) (product_eval (A t) D v))))
  have hR : (Q₁ + Q₂) v =
        (Adot va + C va) * B t vb + A t va * (Bdot vb + D vb) :=
    (hv _ _).trans (congrArg₂ (fun z w : ℝ => z + w)
      ((product_eval (Adot + C) (B t) v).trans
        (congrArg (fun z : ℝ => z * B t vb) (Tensor0SSpace.add_apply s x Adot C va)))
      ((product_eval (A t) (Bdot + D) v).trans
        (congrArg (fun z : ℝ => A t va * z) (Tensor0SSpace.add_apply q x Bdot D vb))))
  exact hL.trans ((by ring :
    (Adot va * B t vb + A t va * Bdot vb) + (C va * B t vb + A t va * D vb) =
      (Adot va + C va) * B t vb + A t va * (Bdot vb + D vb)).trans hR.symm)
end DifferentialGeometry.PDE.RicciFlow
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/StandardSolution/CovariantTimeProduct.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/StandardSolution/CovariantTimeAlgebra.lean ======
section


set_option autoImplicit false
noncomputable section
open Set Bundle Manifold DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff BigOperators
namespace DifferentialGeometry.PDE.RicciFlow
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [BoundarylessManifold I M]

theorem ricciTimeCorrection_add {s : ℕ} {x : M} (g : SmoothRiemannianMetric I M)
    (A B : Tensor0SSpace s I x) :
    ricciTimeCorrection g (A + B) = ricciTimeCorrection g A + ricciTimeCorrection g B := by
  apply tensor0SSpace_ext s x
  intro v
  simp only [ricciTimeCorrection_apply, Tensor0SSpace.add_apply, Finset.sum_add_distrib]

theorem covariantTimeDerivWithin_zero {s : ℕ} {x : M}
    (g : ℝ → SmoothRiemannianMetric I M) (J : Set ℝ) (t : ℝ) :
    covariantTimeDerivWithin g (fun _ => (0 : Tensor0SSpace s I x)) J t = 0 := by
  have hc : ricciTimeCorrection (g t) (0 : Tensor0SSpace s I x) = 0 := by
    simpa only [zero_smul] using ricciTimeCorrection_smul (g t) (0 : ℝ) (0 : Tensor0SSpace s I x)
  have hd : derivWithin (fun _ => (0 : Tensor0SSpace s I x)) J t = 0 :=
    congrFun (derivWithin_fun_const J (0 : Tensor0SSpace s I x)) t
  exact (congrArg₂ (fun U V : Tensor0SSpace s I x => U + V) hd hc).trans (zero_add _)

theorem covariantTimeDerivWithin_add {s : ℕ} {x : M}
    (g : ℝ → SmoothRiemannianMetric I M) (A B : ℝ → Tensor0SSpace s I x)
    (J : Set ℝ) (t : ℝ) (hJ : UniqueDiffWithinAt ℝ J t)
    (hA : DifferentiableWithinAt ℝ A J t) (hB : DifferentiableWithinAt ℝ B J t) :
    covariantTimeDerivWithin g (fun r => A r + B r) J t =
      covariantTimeDerivWithin g A J t + covariantTimeDerivWithin g B J t := by
  have hd : derivWithin (fun r => A r + B r) J t = derivWithin A J t + derivWithin B J t :=
    (hA.hasDerivWithinAt.add hB.hasDerivWithinAt).derivWithin hJ
  simp only [covariantTimeDerivWithin, hd, ricciTimeCorrection_add]
  abel

theorem covariantTimeDerivWithin_const_smul {s : ℕ} {x : M}
    (g : ℝ → SmoothRiemannianMetric I M) (T : ℝ → Tensor0SSpace s I x) (c : ℝ)
    (J : Set ℝ) (t : ℝ) (hJ : UniqueDiffWithinAt ℝ J t)
    (hT : DifferentiableWithinAt ℝ T J t) :
    covariantTimeDerivWithin g (fun r => c • T r) J t =
      c • covariantTimeDerivWithin g T J t := by
  simpa only [zero_smul, zero_add] using
    covariantTimeDerivWithin_smul g T (derivWithin T J t) (fun _ => c) 0 J t hJ
      hT.hasDerivWithinAt (hasDerivWithinAt_const t J c)

omit [T2Space M] [BoundarylessManifold I M] in
theorem hasDerivWithinAt_tensor0S_domDomCongr {s s' : ℕ} {x : M}
    (T : ℝ → Tensor0SSpace s I x) (Tdot : Tensor0SSpace s I x)
    (e : Fin s ≃ Fin s') (J : Set ℝ) (t : ℝ)
    (hT : ∀ v : Fin s → TangentSpace I x,
      HasDerivWithinAt (fun r => T r v) (Tdot v) J t) :
    HasDerivWithinAt (fun r => (T r).domDomCongr e) (Tdot.domDomCongr e) J t := by
  apply hasDerivWithinAt_tensor0S_of_eval
  intro v
  simpa only [Tensor0SSpace.domDomCongr_apply] using hT (fun i => v (e i))

theorem ricciTimeCorrection_domDomCongr {s s' : ℕ} {x : M}
    (g : SmoothRiemannianMetric I M) (T : Tensor0SSpace s I x) (e : Fin s ≃ Fin s') :
    ricciTimeCorrection g (T.domDomCongr e) = (ricciTimeCorrection g T).domDomCongr e := by
  classical
  apply tensor0SSpace_ext s' x
  intro v
  simp only [ricciTimeCorrection_apply, Tensor0SSpace.domDomCongr_apply]
  calc (∑ b : Fin s', T (fun i => Function.update v b (ricciSharp g x (v b)) (e i)))
      = ∑ a : Fin s, T (fun i => Function.update v (e a) (ricciSharp g x (v (e a))) (e i)) :=
        (e.sum_comp (fun b => T (fun i => Function.update v b (ricciSharp g x (v b)) (e i)))).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro a _
      exact congrArg T (Function.update_comp_eq_of_injective v e.injective a (ricciSharp g x (v (e a))))

theorem covariantTimeDerivWithin_domDomCongr {s s' : ℕ} {x : M}
    (g : ℝ → SmoothRiemannianMetric I M) (T : ℝ → Tensor0SSpace s I x)
    (Tdot : Tensor0SSpace s I x) (e : Fin s ≃ Fin s')
    (J : Set ℝ) (t : ℝ) (hJ : UniqueDiffWithinAt ℝ J t)
    (hT : ∀ v : Fin s → TangentSpace I x,
      HasDerivWithinAt (fun r => T r v) (Tdot v) J t) :
    covariantTimeDerivWithin g (fun r => (T r).domDomCongr e) J t =
      (covariantTimeDerivWithin g T J t).domDomCongr e := by
  have hd := (hasDerivWithinAt_tensor0S_domDomCongr T Tdot e J t hT).derivWithin hJ
  have he := (hasDerivWithinAt_tensor0S_of_eval T Tdot J t hT).derivWithin hJ
  calc covariantTimeDerivWithin g (fun r => (T r).domDomCongr e) J t
      = Tdot.domDomCongr e + (ricciTimeCorrection (g t) (T t)).domDomCongr e :=
        congrArg₂ (fun U V : Tensor0SSpace s' I x => U + V) hd
          (ricciTimeCorrection_domDomCongr (g t) (T t) e)
    _ = (Tdot + ricciTimeCorrection (g t) (T t)).domDomCongr e := by
      apply tensor0SSpace_ext s' x
      intro v
      simp only [Tensor0SSpace.add_apply, Tensor0SSpace.domDomCongr_apply]
    _ = _ := congrArg (fun U : Tensor0SSpace s I x =>
      (U + ricciTimeCorrection (g t) (T t)).domDomCongr e) he.symm
end DifferentialGeometry.PDE.RicciFlow
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/StandardSolution/CovariantTimeAlgebra.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/StandardSolution/RicciActionExpression.lean ======
section


set_option autoImplicit false
noncomputable section
open Set Bundle Manifold DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Tensor.RSTensor Bundle.continuousMultilinearMap
open scoped Manifold ContDiff BigOperators
namespace DifferentialGeometry.PDE.RicciFlow

def ricciSlotPermutation (s : ℕ) (q : Fin s) : Fin (2 + s) ≃ Fin (s + 2) :=
  (finCongr (Nat.add_comm 2 s)).trans (Equiv.swap 0 q.succ.succ)

private theorem slot_cast_zero (s : ℕ) (q : Fin s) :
    ricciSlotPermutation s q (Fin.castAdd s (0 : Fin 2)) = q.succ.succ := by
  have hc : finCongr (Nat.add_comm 2 s) (Fin.castAdd s (0 : Fin 2)) = 0 := by
    apply Fin.ext
    rfl
  simp only [ricciSlotPermutation, Equiv.trans_apply, hc, Equiv.swap_apply_left]

private theorem slot_cast_one (s : ℕ) (q : Fin s) :
    ricciSlotPermutation s q (Fin.castAdd s (1 : Fin 2)) = 1 := by
  have hc : finCongr (Nat.add_comm 2 s) (Fin.castAdd s (1 : Fin 2)) = 1 := by
    apply Fin.ext
    rfl
  have h10 : (1 : Fin (s + 2)) ≠ 0 := by
    intro h
    have he := Fin.val_eq_of_eq h
    simp only [Fin.val_one, Fin.val_zero] at he
    omega
  have h1q : (1 : Fin (s + 2)) ≠ q.succ.succ := by
    intro h
    have he := Fin.val_eq_of_eq h
    simp only [Fin.val_one, Fin.val_succ] at he
    omega
  simp only [ricciSlotPermutation, Equiv.trans_apply, hc,
    Equiv.swap_apply_of_ne_of_ne h10 h1q]

private theorem cast_nat_slot (s : ℕ) (a : Fin s) :
    finCongr (Nat.add_comm 2 s) (Fin.natAdd 2 a) = a.succ.succ := by
  apply Fin.ext
  simp only [finCongr_apply, Fin.val_cast, Fin.val_natAdd, Fin.val_succ]
  omega

private theorem slot_nat_self (s : ℕ) (q : Fin s) :
    ricciSlotPermutation s q (Fin.natAdd 2 q) = 0 := by
  simp only [ricciSlotPermutation, Equiv.trans_apply, cast_nat_slot, Equiv.swap_apply_right]

private theorem slot_nat_ne (s : ℕ) (q a : Fin s) (ha : a ≠ q) :
    ricciSlotPermutation s q (Fin.natAdd 2 a) = a.succ.succ := by
  have ha0 : a.succ.succ ≠ (0 : Fin (s + 2)) := by
    intro h
    have he := Fin.val_eq_of_eq h
    simp only [Fin.val_zero, Fin.val_succ] at he
    omega
  have haq : a.succ.succ ≠ q.succ.succ := by
    intro h
    apply ha
    apply Fin.ext
    have he := Fin.val_eq_of_eq h
    simp only [Fin.val_succ] at he
    omega
  simp only [ricciSlotPermutation, Equiv.trans_apply, cast_nat_slot,
    Equiv.swap_apply_of_ne_of_ne ha0 haq]

private theorem slot_left {V : Type*} (s : ℕ) (q : Fin s) (u w : V) (v : Fin s → V) :
    ((Fin.cons u (Fin.cons w v)) ∘ ricciSlotPermutation s q) ∘ Fin.castAdd s = ![v q, w] := by
  let f : Fin (s + 2) → V := Fin.cons u (Fin.cons w v)
  funext a
  fin_cases a
  · change f (ricciSlotPermutation s q (Fin.castAdd s (0 : Fin 2))) = v q
    rw [slot_cast_zero]
    rfl
  · change f (ricciSlotPermutation s q (Fin.castAdd s (1 : Fin 2))) = w
    rw [slot_cast_one]
    rfl

private theorem slot_right {V : Type*} (s : ℕ) (q : Fin s) (u w : V) (v : Fin s → V) :
    ((Fin.cons u (Fin.cons w v)) ∘ ricciSlotPermutation s q) ∘ Fin.natAdd 2 = Function.update v q u := by
  funext a
  by_cases ha : a = q
  · subst a
    simp only [Function.comp_apply, slot_nat_self, Fin.cons_zero, Function.update_self]
  · simp only [Function.comp_apply, slot_nat_ne s q a ha, Fin.cons_succ, Function.update_of_ne ha]

def CurvatureExpression.ricci : CurvatureExpression 2 :=
  .trace (.perm covariantFourTracePerm (.curvature 0))

def CurvatureExpression.ricciAction {s : ℕ} (A : CurvatureExpression s) : CurvatureExpression s :=
  sumFin s (fun q => .trace (.perm (ricciSlotPermutation s q) (.product ricci A)))

def CurvatureExpression.timeLeaf (k : ℕ) : CurvatureExpression (4 + k) :=
  .add (.add (.trace (.curvature (k + 2))) (residual k)) (.ricciAction (.curvature k))

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [CompleteSpace E]

theorem CurvatureExpression.eval_ricci {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (t : ℝ) (x : M) :
    ricci.eval S t x = metricRicciAt (S.base.metric t) x := by
  have h := levi_civita_ricci_section_eq_riemann_trace (S.base.metric t)
  have hp := congrArg (fun F : Tensor02Section (I := I) (M := M) => F x) h
  exact hp.symm

variable [BoundarylessManifold I M]

private theorem trace_slot_component {ι : Type*} [Fintype ι] [DecidableEq ι]
    {s : ℕ} {x : M} (g : SmoothRiemannianMetric I M) (T : Tensor0SSpace s I x)
    (basis : Module.Basis ι ℝ (TangentSpace I x)) (B : ι → ι → ℝ)
    (hB : MetricInverseInBasis g x basis B) (q : Fin s) (m : Fin s → ι) :
    component0S basis (metricTraceFirstTwo0STensor g
      ((productFun (F := E) (E := TangentSpace I) (metricRicciAt g x) T :
        Tensor0SSpace (2 + s) I x).domDomCongr (ricciSlotPermutation s q))) m =
      ∑ i : ι, ∑ j : ι, B i j * ricciTensor g x (basis (m q)) (basis j) *
        component0S basis T (Function.update m q i) := by
  let R : Tensor0SSpace 2 I x := metricRicciAt g x
  let P : Tensor0SSpace (2 + s) I x := productFun (F := E) (E := TangentSpace I) R T
  let Q : Tensor0SSpace (s + 2) I x := P.domDomCongr (ricciSlotPermutation s q)
  have hQ (v : Fin (s + 2) → TangentSpace I x) : Q v = P (v ∘ ricciSlotPermutation s q) :=
    Tensor0SSpace.domDomCongr_apply (ricciSlotPermutation s q) P v
  have hP (v : Fin (2 + s) → TangentSpace I x) :
      P v = R (v ∘ Fin.castAdd s) * T (v ∘ Fin.natAdd 2) := product_fun_apply R T v
  have hR (u w : TangentSpace I x) : R ![u, w] = ricciTensor g x u w := by
    have hv : ![u, w] = vec2 u w := by
      funext a
      fin_cases a <;> rfl
    exact (congrArg R hv).trans (metricRicciAt_apply_eq_ricciTensor g x u w)
  change component0S basis (metricTraceFirstTwo0STensor g Q) m = _
  rw [component0S_apply, metricTraceFirstTwo0STensor_apply,
    metricTraceFirstTwo0SAt_eq_sum_basis g basis B hB]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  change B i j * Q (Fin.cons (basis i) (Fin.cons (basis j) (fun a => basis (m a)))) = _
  rw [hQ, hP, slot_left, slot_right, hR]
  have hu : Function.update (fun a => basis (m a)) q (basis i) =
      (fun a => basis (Function.update m q i a)) := by
    funext a
    by_cases ha : a = q
    · subst a
      simp only [Function.update_self]
    · simp only [Function.update_of_ne ha]
  rw [hu, component0S_apply]
  ring

theorem CurvatureExpression.eval_ricciAction {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (t : ℝ) {s : ℕ} (A : CurvatureExpression s) (x : M) :
    A.ricciAction.eval S t x = ricciTimeCorrection (S.base.metric t) (A.eval S t x) := by
  classical
  let g := S.base.metric t
  let T := A.eval S t x
  let basis := Module.finBasis ℝ (TangentSpace I x)
  let B := basisInvMetric g x basis
  have hB : MetricInverseInBasis g x basis B := basisInvMetric_isInverse g x basis
  let F (q : Fin s) : Tensor0SField (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) (n := ∞) s :=
    (CurvatureExpression.trace (.perm (ricciSlotPermutation s q) (.product ricci A))).eval S t
  let ev : Tensor0SField (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) (n := ∞) s →+
      Tensor0SSpace s I x :=
    { toFun := fun U => U x, map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hsum : A.ricciAction.eval S t x = ∑ q : Fin s, F q x := by
    have hh := congrArg (fun U : Tensor0SField (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M)
      (n := ∞) s => U x) (eval_sumFin S t s (fun q =>
        CurvatureExpression.trace (.perm (ricciSlotPermutation s q) (.product ricci A))))
    exact hh.trans (map_sum ev F Finset.univ)
  have hF (q : Fin s) : F q x = metricTraceFirstTwo0STensor g
      ((productFun (F := E) (E := TangentSpace I) (metricRicciAt g x) T :
        Tensor0SSpace (2 + s) I x).domDomCongr (ricciSlotPermutation s q)) := by
    exact congrArg (fun U : Tensor0SSpace 2 I x => metricTraceFirstTwo0STensor g
      ((productFun (F := E) (E := TangentSpace I) U T : Tensor0SSpace (2 + s) I x).domDomCongr
        (ricciSlotPermutation s q))) (eval_ricci S t x)
  apply ext0S_basis basis
  intro m
  have hcomp (q : Fin s) : component0S basis (F q x) m =
      ∑ i, ∑ j, B i j * ricciTensor g x (basis (m q)) (basis j) *
        component0S basis T (Function.update m q i) :=
    (congrArg (fun U : Tensor0SSpace s I x => component0S basis U m) (hF q)).trans
      (trace_slot_component g T basis B hB q m)
  calc component0S basis (A.ricciAction.eval S t x) m
      = ∑ q : Fin s, component0S basis (F q x) m := by
        rw [hsum, component0S_apply, tensor0S_sum_apply]
        rfl
    _ = ∑ q : Fin s, ∑ i, ∑ j, B i j * ricciTensor g x (basis (m q)) (basis j) *
        component0S basis T (Function.update m q i) := Finset.sum_congr rfl fun q _ => hcomp q
    _ = component0S basis (ricciTimeCorrection g T) m := by
      rw [ricciTimeCorrection_component_in_basis g T basis B hB]
      simp only [Finset.sum_mul]

variable [NeZero (Module.finrank ℝ E)] [I.Boundaryless]

theorem covariantTimeDerivWithin_curvature_timeLeaf {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (k : ℕ) (t : RealTimeInterval.RegularTime D) (x : M) :
    covariantTimeDerivWithin S.base.metric (fun r => nablaKRm04Field S r k x) D.carrier (t : ℝ) =
      (CurvatureExpression.timeLeaf k).eval S (t : ℝ) x := by
  have he : (CurvatureExpression.timeLeaf k).eval S (t : ℝ) x =
      metricTraceFirstTwo0STensor (S.base.metric (t : ℝ))
        (nablaKRm04Field S (t : ℝ) (k + 2) x) + (CurvatureExpression.residual k).eval S (t : ℝ) x +
      ricciTimeCorrection (S.base.metric (t : ℝ)) (nablaKRm04Field S (t : ℝ) k x) := by
    change metricTraceFirstTwo0STensor (S.base.metric (t : ℝ))
        (nablaKRm04Field S (t : ℝ) (k + 2) x) + (CurvatureExpression.residual k).eval S (t : ℝ) x +
      (CurvatureExpression.curvature k).ricciAction.eval S (t : ℝ) x = _
    exact congrArg (fun U : Tensor0SSpace (4 + k) I x =>
      metricTraceFirstTwo0STensor (S.base.metric (t : ℝ))
        (nablaKRm04Field S (t : ℝ) (k + 2) x) + (CurvatureExpression.residual k).eval S (t : ℝ) x + U)
      (CurvatureExpression.eval_ricciAction S (t : ℝ) (CurvatureExpression.curvature k) x)
  exact (covariantTimeDerivWithin_curvature_fixed_expression S hS k t x).trans he.symm
end DifferentialGeometry.PDE.RicciFlow
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/StandardSolution/RicciActionExpression.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/StandardSolution/TimeExpression.lean ======
section


set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.PDE.RicciFlow Bundle.continuousMultilinearMap
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.PDE.RicciFlow

def CurvatureExpression.timeDerivative : {s : ℕ} → CurvatureExpression s → CurvatureExpression s
  | _, .curvature k => timeLeaf k
  | _, .zero s => .zero s
  | _, .add A B => .add A.timeDerivative B.timeDerivative
  | _, .smul c A => .smul c A.timeDerivative
  | _, .product A B => .add (.product A.timeDerivative B) (.product A B.timeDerivative)
  | _, .perm e A => .perm e A.timeDerivative
  | _, .trace A => .trace A.timeDerivative

def CurvatureExpression.timeIter {s : ℕ} (A : CurvatureExpression s) : ℕ → CurvatureExpression s
  | 0 => A
  | b + 1 => (A.timeIter b).timeDerivative

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [CompleteSpace E] [BoundarylessManifold I M] [NeZero (Module.finrank ℝ E)] [I.Boundaryless]

theorem CurvatureExpression.eval_differentiableWithinAt {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (t : RealTimeInterval.RegularTime D) {s : ℕ} (A : CurvatureExpression s) (x : M) :
    DifferentiableWithinAt ℝ (fun r => A.eval S r x) D.carrier (t : ℝ) := by
  have jet {q : ℕ} (F : ℝ → Tensor0SSpace q I x)
      (hF : DifferentiableWithinAt ℝ F D.carrier (t : ℝ)) (v : Fin q → TangentSpace I x) :
      HasDerivWithinAt (fun r => F r v) (derivWithin F D.carrier (t : ℝ) v) D.carrier (t : ℝ) :=
    (tensor0SEvalCLM (I := I) v).hasFDerivAt.comp_hasDerivWithinAt (f := F) (t : ℝ)
      hF.hasDerivWithinAt
  have hRF (v w : TangentSpace I x) :
      HasDerivWithinAt (fun r => (S.base.metric r).inner x v w)
        (-2 * ricciTensor (S.base.metric (t : ℝ)) x v w) D.carrier (t : ℝ) := by
    have h := metric_derivWithin_eq_neg_two_ricci S hS t x v w
    change HasDerivWithinAt (fun r => (S.base.metric r).inner x v w)
      (-2 * metricRicciAt (S.base.metric (t : ℝ)) x (vec2 v w)) D.carrier (t : ℝ) at h
    rw [metricRicciAt_apply_eq_ricciTensor] at h
    exact h
  obtain ⟨n, frame, basis, _, horth⟩ := exists_orthoBasisFrameAt S (t : ℝ) x
  induction A with
  | curvature k => exact (hasDerivWithinAt_curvature_canonical_residual S hS k t x).differentiableWithinAt
  | zero s => exact (hasDerivWithinAt_const (t : ℝ) D.carrier (0 : Tensor0SSpace s I x)).differentiableWithinAt
  | add A B ihA ihB => exact ihA.add ihB
  | smul c A ih => exact ih.const_smul c
  | product A B ihA ihB =>
      exact (hasDerivWithinAt_tensor0S_product (fun r => A.eval S r x) (fun r => B.eval S r x)
        (derivWithin (fun r => A.eval S r x) D.carrier (t : ℝ))
        (derivWithin (fun r => B.eval S r x) D.carrier (t : ℝ)) D.carrier (t : ℝ)
        (jet _ ihA) (jet _ ihB)).differentiableWithinAt
  | perm e A ih =>
      exact (hasDerivWithinAt_tensor0S_domDomCongr (fun r => A.eval S r x)
        (derivWithin (fun r => A.eval S r x) D.carrier (t : ℝ)) e D.carrier (t : ℝ)
        (jet _ ih)).differentiableWithinAt
  | trace A ih =>
      exact (hasDerivWithinAt_metricTrace S.base.metric (fun r => A.eval S r x)
        (derivWithin (fun r => A.eval S r x) D.carrier (t : ℝ)) D.carrier (t : ℝ)
        basis horth hRF (jet _ ih)).differentiableWithinAt

theorem CurvatureExpression.eval_timeDerivative {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (t : RealTimeInterval.RegularTime D) {s : ℕ} (A : CurvatureExpression s) (x : M) :
    covariantTimeDerivWithin S.base.metric (fun r => A.eval S r x) D.carrier (t : ℝ) =
      A.timeDerivative.eval S (t : ℝ) x := by
  have hJ : UniqueDiffWithinAt ℝ D.carrier (t : ℝ) :=
    uniqueDiffWithinAt_of_mem_nhds (D.regular_mem_nhds t.2)
  have jet {q : ℕ} (B : CurvatureExpression q) (v : Fin q → TangentSpace I x) :
      HasDerivWithinAt (fun r => B.eval S r x v)
        (derivWithin (fun r => B.eval S r x) D.carrier (t : ℝ) v) D.carrier (t : ℝ) :=
    (tensor0SEvalCLM (I := I) v).hasFDerivAt.comp_hasDerivWithinAt
      (f := fun r => B.eval S r x) (t : ℝ) (B.eval_differentiableWithinAt S hS t x).hasDerivWithinAt
  have hRF (v w : TangentSpace I x) :
      HasDerivWithinAt (fun r => (S.base.metric r).inner x v w)
        (-2 * ricciTensor (S.base.metric (t : ℝ)) x v w) D.carrier (t : ℝ) := by
    have h := metric_derivWithin_eq_neg_two_ricci S hS t x v w
    change HasDerivWithinAt (fun r => (S.base.metric r).inner x v w)
      (-2 * metricRicciAt (S.base.metric (t : ℝ)) x (vec2 v w)) D.carrier (t : ℝ) at h
    rw [metricRicciAt_apply_eq_ricciTensor] at h
    exact h
  obtain ⟨n, frame, basis, _, horth⟩ := exists_orthoBasisFrameAt S (t : ℝ) x
  induction A with
  | curvature k => exact covariantTimeDerivWithin_curvature_timeLeaf S hS k t x
  | zero s => exact covariantTimeDerivWithin_zero S.base.metric D.carrier (t : ℝ)
  | @add s A B ihA ihB =>
      exact (covariantTimeDerivWithin_add S.base.metric (fun r => A.eval S r x)
        (fun r => B.eval S r x) D.carrier (t : ℝ) hJ
        (A.eval_differentiableWithinAt S hS t x) (B.eval_differentiableWithinAt S hS t x)).trans
          (congrArg₂ (fun U V : Tensor0SSpace s I x => U + V) ihA ihB)
  | @smul s c A ih =>
      exact (covariantTimeDerivWithin_const_smul S.base.metric (fun r => A.eval S r x) c
        D.carrier (t : ℝ) hJ (A.eval_differentiableWithinAt S hS t x)).trans
          (congrArg (fun U : Tensor0SSpace s I x => c • U) ih)
  | @product s q A B ihA ihB =>
      exact (covariantTimeDerivWithin_product S.base.metric
        (fun r => A.eval S r x) (fun r => B.eval S r x)
        (derivWithin (fun r => A.eval S r x) D.carrier (t : ℝ))
        (derivWithin (fun r => B.eval S r x) D.carrier (t : ℝ)) D.carrier (t : ℝ) hJ
        (jet A) (jet B)).trans
          (congrArg₂ (fun (U : Tensor0SSpace s I x) (V : Tensor0SSpace q I x) =>
            (productFun (F := E) (E := TangentSpace I) U (B.eval S (t : ℝ) x) : Tensor0SSpace (s + q) I x) +
              productFun (F := E) (E := TangentSpace I) (A.eval S (t : ℝ) x) V) ihA ihB)
  | @perm s s' e A ih =>
      exact (covariantTimeDerivWithin_domDomCongr S.base.metric (fun r => A.eval S r x)
        (derivWithin (fun r => A.eval S r x) D.carrier (t : ℝ)) e D.carrier (t : ℝ) hJ (jet A)).trans
          (congrArg (fun U : Tensor0SSpace s I x => U.domDomCongr e) ih)
  | @trace s A ih =>
      exact (covariantTimeDerivWithin_metricTrace S.base.metric (fun r => A.eval S r x)
        (derivWithin (fun r => A.eval S r x) D.carrier (t : ℝ)) D.carrier (t : ℝ) hJ
        basis horth hRF (jet A)).trans
          (congrArg (fun U : Tensor0SSpace (s + 2) I x => metricTraceFirstTwo0STensor (S.base.metric (t : ℝ)) U) ih)

theorem CurvatureExpression.eval_timeIter {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {s : ℕ} (A : CurvatureExpression s) (b : ℕ) (t : RealTimeInterval.RegularTime D) (x : M) :
    iteratedCovariantTimeDerivWithin S.base.metric (fun r => A.eval S r x) D.carrier b (t : ℝ) =
      (A.timeIter b).eval S (t : ℝ) x := by
  induction b generalizing t with
  | zero => rfl
  | succ b ih =>
      let U := iteratedCovariantTimeDerivWithin S.base.metric (fun r => A.eval S r x) D.carrier b
      let V := fun r => (A.timeIter b).eval S r x
      have he : U =ᶠ[𝓝 (t : ℝ)] V := by
        filter_upwards [D.regular_isOpen.mem_nhds t.2] with r hr
        exact ih ⟨r, hr⟩
      have hd : derivWithin U D.carrier (t : ℝ) = derivWithin V D.carrier (t : ℝ) :=
        he.derivWithin_eq_of_nhds
      have hc : covariantTimeDerivWithin S.base.metric U D.carrier (t : ℝ) =
          covariantTimeDerivWithin S.base.metric V D.carrier (t : ℝ) :=
        congrArg₂ (fun W Z : Tensor0SSpace s I x => W + ricciTimeCorrection (S.base.metric (t : ℝ)) Z)
          hd (ih t)
      exact hc.trans ((A.timeIter b).eval_timeDerivative S hS t x)
end DifferentialGeometry.PDE.RicciFlow
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/StandardSolution/TimeExpression.lean ======
