-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Curvature/EuclideanQuadratic.lean, DifferentialGeometry/Geometry/Curvature/QuadraticTensor.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Analysis.InnerProductSpace.CanonicalTensor
import Mathlib.Analysis.Normed.Module.Multilinear.Curry
import Submission.DG.Geometry.Curvature.Algebraic.Form
import Mathlib.LinearAlgebra.Multilinear.Basis
import Submission.DG.Geometry.Connection.MetricTrace.CovariantDerivative
import Submission.DG.Geometry.Curvature.QuadraticContraction
import Submission.DG.Geometry.Metric.TensorInner.Cotangent.Riemannian

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Curvature/EuclideanQuadratic.lean ======
section


set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Geometry.Curvature

open scoped BigOperators TensorProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private def curvatureBilinearSlice
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin 4 => E) ℝ) (e f : E) :
    ContinuousMultilinearMap ℝ (fun _ : Fin 2 => E) ℝ :=
  (T.curryMid 3 f).curryMid 1 e

private theorem curvatureBilinearSlice_apply
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin 4 => E) ℝ) (e f : E) (v : Fin 2 → E) :
    curvatureBilinearSlice T e f v = T ![v 0, e, v 1, f] := by
  change T _ = T _
  congr 1
  ext i
  fin_cases i <;> rfl

def curvatureQuadraticContraction
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin 4 => E) ℝ) :
    ContinuousMultilinearMap ℝ (fun _ : Fin 4 => E) ℝ :=
  -∑ i, ∑ j, (((curvatureBilinearSlice T (b i) (b j)).smulRight
    (curvatureBilinearSlice T (b i) (b j))).uncurrySum.domDomCongr finSumFinEquiv)

theorem curvatureQuadraticContraction_apply
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin 4 => E) ℝ) (a c d e : E) :
    curvatureQuadraticContraction b T ![a, c, d, e] =
      -∑ i, ∑ j, T ![a, b i, c, b j] * T ![d, b i, e, b j] := by
  simp only [curvatureQuadraticContraction, neg_apply, sum_apply,
    ContinuousMultilinearMap.domDomCongr_apply, ContinuousMultilinearMap.uncurrySum_apply,
    ContinuousMultilinearMap.smulRight_apply, smul_apply, smul_eq_mul,
    curvatureBilinearSlice_apply]
  rfl

def curvatureQuadraticReaction
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin 4 => E) ℝ) :
    ContinuousMultilinearMap ℝ (fun _ : Fin 4 => E) ℝ :=
  let B := curvatureQuadraticContraction b T
  (2 : ℝ) • (B - B.domDomCongr (Equiv.swap 2 3) +
    B.domDomCongr (Equiv.swap 1 2) -
    B.domDomCongr (Equiv.ofBijective ![0, 3, 1, 2] (by decide)))

theorem curvatureQuadraticReaction_apply
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin 4 => E) ℝ) (a c d e : E) :
    curvatureQuadraticReaction b T ![a, c, d, e] =
      let B := fun a c d e => curvatureQuadraticContraction b T ![a, c, d, e]
      2 * (B a c d e - B a c e d + B a d c e - B a e c d) := by
  simp only [curvatureQuadraticReaction, smul_apply, smul_eq_mul, add_apply, sub_apply,
    ContinuousMultilinearMap.domDomCongr_apply]
  have h23 : (fun i : Fin 4 => ![a, c, d, e] (Equiv.swap 2 3 i)) = ![a, c, e, d] := by
    ext i
    fin_cases i <;> rfl
  have h12 : (fun i : Fin 4 => ![a, c, d, e] (Equiv.swap 1 2 i)) = ![a, d, c, e] := by
    ext i
    fin_cases i <;> rfl
  have hcycle : (fun i : Fin 4 => ![a, c, d, e] (![0, 3, 1, 2] i)) = ![a, e, c, d] := by
    ext i
    fin_cases i <;> rfl
  change 2 * (_ - _ + _ - (curvatureQuadraticContraction b T)
    (fun i => ![a, c, d, e] (![0, 3, 1, 2] i))) = _
  rw [h23, h12, hcycle]

theorem curvatureQuadraticReaction_isAlgCurvForm
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin 4 => E) ℝ)
    (hT : IsAlgCurvForm (fun a c d e => T ![a, c, d, e])) :
    IsAlgCurvForm (fun a c d e => curvatureQuadraticReaction b T ![a, c, d, e]) := by
  let B := fun a c d e => curvatureQuadraticContraction b T ![a, c, d, e]
  have hpair (a c d e : E) : B a c d e = B d e a c := by
    simp only [B, curvatureQuadraticContraction_apply]
    congr 1
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have hswap (a c d e : E) : B a c d e = B c a e d := by
    simp only [B, curvatureQuadraticContraction_apply]
    conv_rhs =>
      enter [1, 2, i, 2, j]
      rw [hT.pair_swap c, hT.pair_swap e]
    congr 1
    exact Finset.sum_comm
  have hP (a c d e : E) : curvatureQuadraticReaction b T ![a, c, d, e] =
      2 * (B a c d e - B a c e d + B a d c e - B a e c d) :=
    curvatureQuadraticReaction_apply b T a c d e
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro a a' c d e
    exact (curvatureQuadraticReaction b T).curryLeft.map_add a a' |> congrArg
      (fun f => f ![c, d, e])
  · intro r a c d e
    exact (curvatureQuadraticReaction b T).curryLeft.map_smul r a |> congrArg
      (fun f => f ![c, d, e])
  · intro a c d e
    simp only [hP]
    rw [hswap c a d e, hswap c a e d, hpair c d a e, hpair c e a d]
    ring
  · intro a c d e
    simp only [hP]
    ring
  · intro a c d e
    simp only [hP]
    rw [hpair c d a e, hswap c a d e, hpair c e d a, hswap d a e c,
      hswap d c a e, hpair d e a c]
    ring

private theorem sum_dual_mul_dual_eq
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    (b : OrthonormalBasis ι ℝ E) (c : OrthonormalBasis κ ℝ E)
    (f g : E →L[ℝ] ℝ) :
    ∑ i, f (b i) * g (b i) = ∑ j, f (c j) * g (c j) := by
  let _ := b.toBasis.finiteDimensional_of_finite
  let L : E →ₗ[ℝ] E →ₗ[ℝ] ℝ := f.toLinearMap.smulRight g.toLinearMap
  have h := congrArg (TensorProduct.lift L)
    ((InnerProductSpace.canonicalCovariantTensor_eq_sum E b).symm.trans
      (InnerProductSpace.canonicalCovariantTensor_eq_sum E c))
  simpa [L, map_sum, TensorProduct.lift.tmul, smul_eq_mul] using h

theorem curvatureQuadraticContraction_eq
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    (b : OrthonormalBasis ι ℝ E) (c : OrthonormalBasis κ ℝ E)
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin 4 => E) ℝ) :
    curvatureQuadraticContraction b T = curvatureQuadraticContraction c T := by
  ext v
  have hv : v = ![v 0, v 1, v 2, v 3] := by
    ext i
    fin_cases i <;> rfl
  rw [hv, curvatureQuadraticContraction_apply, curvatureQuadraticContraction_apply]
  congr 1
  have heval3 (a c d y : E) : (T.toContinuousLinearMap ![a, c, d, 0] 3) y =
      T ![a, c, d, y] := by
    change T (Function.update ![a, c, d, 0] 3 y) = _
    congr 1
    ext i
    fin_cases i <;> rfl
  have heval1 (a c d y : E) : (T.toContinuousLinearMap ![a, 0, c, d] 1) y =
      T ![a, y, c, d] := by
    change T (Function.update ![a, 0, c, d] 1 y) = _
    congr 1
    ext i
    fin_cases i <;> rfl
  have hlast (i : ι) :
      ∑ j, T ![v 0, b i, v 1, b j] * T ![v 2, b i, v 3, b j] =
        ∑ j, T ![v 0, b i, v 1, c j] * T ![v 2, b i, v 3, c j] := by
    simpa only [heval3] using sum_dual_mul_dual_eq b c
      (T.toContinuousLinearMap ![v 0, b i, v 1, 0] 3)
      (T.toContinuousLinearMap ![v 2, b i, v 3, 0] 3)
  simp_rw [hlast]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  simpa only [heval1] using sum_dual_mul_dual_eq b c
    (T.toContinuousLinearMap ![v 0, 0, v 1, c j] 1)
    (T.toContinuousLinearMap ![v 2, 0, v 3, c j] 1)

theorem curvatureQuadraticReaction_eq
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    (b : OrthonormalBasis ι ℝ E) (c : OrthonormalBasis κ ℝ E)
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin 4 => E) ℝ) :
    curvatureQuadraticReaction b T = curvatureQuadraticReaction c T := by
  simp only [curvatureQuadraticReaction, curvatureQuadraticContraction_eq b c]

variable [FiniteDimensional ℝ E]

def curvatureQuadraticReactionTensor
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin 4 => E) ℝ) :
    ContinuousMultilinearMap ℝ (fun _ : Fin 4 => E) ℝ :=
  curvatureQuadraticReaction (stdOrthonormalBasis ℝ E) T

theorem curvatureQuadraticReactionTensor_isAlgCurvForm
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin 4 => E) ℝ)
    (hT : IsAlgCurvForm (fun a c d e => T ![a, c, d, e])) :
    IsAlgCurvForm (fun a c d e => curvatureQuadraticReactionTensor T ![a, c, d, e]) :=
  curvatureQuadraticReaction_isAlgCurvForm (stdOrthonormalBasis ℝ E) T hT

theorem curvatureQuadraticReactionTensor_eq_of_orthonormalBasis
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin 4 => E) ℝ) :
    curvatureQuadraticReactionTensor T = curvatureQuadraticReaction b T :=
  curvatureQuadraticReaction_eq (stdOrthonormalBasis ℝ E) b T

theorem curvatureQuadraticReactionTensor_apply_orthonormalBasis
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin 4 => E) ℝ) (a c d e : E) :
    curvatureQuadraticReactionTensor T ![a, c, d, e] =
      let B := fun a c d e : E => -∑ i, ∑ j, T ![a, b i, c, b j] * T ![d, b i, e, b j]
      2 * (B a c d e - B a c e d + B a d c e - B a e c d) := by
  rw [curvatureQuadraticReactionTensor_eq_of_orthonormalBasis b,
    curvatureQuadraticReaction_apply]
  simp only [curvatureQuadraticContraction_apply]

end DifferentialGeometry.Geometry.Curvature
end
end
-- ====== end DifferentialGeometry/Geometry/Curvature/EuclideanQuadratic.lean ======

-- ====== begin DifferentialGeometry/Geometry/Curvature/QuadraticTensor.lean ======
section


noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow

open Bundle DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Integral.Connection
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor.RSTensor
open scoped Manifold ContDiff BigOperators Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]


variable [SigmaCompactSpace M] [T2Space M] [I.Boundaryless]


def curvatureQuadraticPairing (g : SmoothRiemannianMetric I M) (σ : Fin 8 ≃ Fin 8)
    (A B : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 4) :
    Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 4 :=
  metricTraceFirstTwoField (I := I) (M := M) (s := 4) g
    (metricTraceFirstTwoField (I := I) (M := M) (s := 6) g
      (Tensor0SField.domDomCongr (∞ : WithTop ℕ∞) σ
        (tensor0SFieldProduct (∞ : WithTop ℕ∞) A B)))

def curvatureQuadraticPairingPermutationZeroOneTwoThree : Equiv.Perm (Fin 8) :=
  Equiv.ofBijective ![4, 0, 5, 2, 6, 1, 7, 3] (by decide)

def curvatureQuadraticPairingPermutationZeroOneThreeTwo : Equiv.Perm (Fin 8) :=
  Equiv.ofBijective ![4, 0, 5, 2, 7, 1, 6, 3] (by decide)

def curvatureQuadraticPairingPermutationZeroTwoOneThree : Equiv.Perm (Fin 8) :=
  Equiv.ofBijective ![4, 0, 6, 2, 5, 1, 7, 3] (by decide)

def curvatureQuadraticPairingPermutationZeroThreeOneTwo : Equiv.Perm (Fin 8) :=
  Equiv.ofBijective ![4, 0, 7, 2, 5, 1, 6, 3] (by decide)


omit [SigmaCompactSpace M] [T2Space M] [I.Boundaryless] in
theorem curvatureQuadraticPairing_zero_one_two_three_component {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (g : SmoothRiemannianMetric I M) {x : M}
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (gInv : Idx → Idx → Real)
    (hinv : MetricInverseInBasis (I := I) g x basis gInv)
    (A B : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 4)
    (m : Fin 4 → Idx) :
    component0S (I := I) basis (curvatureQuadraticPairing (I := I) g curvatureQuadraticPairingPermutationZeroOneTwoThree A B x) m =
      ∑ f : Idx, ∑ r : Idx, ∑ e : Idx, ∑ q : Idx,
        gInv f r * gInv e q *
          component0S (I := I) basis (A x) ![m 0, e, m 1, f] *
            component0S (I := I) basis (B x) ![m 2, q, m 3, r] := by
  classical
  simp only [component0S_apply]
  unfold curvatureQuadraticPairing
  rw [metricTraceFirstTwoField_apply, metricTraceFirstTwo0STensor_apply,
    metricTraceFirstTwo0SAt_eq_sum_basis (I := I) g basis gInv hinv]
  unfold metricTrace0S2InBasis
  refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun r _ => ?_
  rw [metricTraceFirstTwoField_apply, metricTraceFirstTwo0STensor_apply,
    metricTraceFirstTwo0SAt_eq_sum_basis (I := I) g basis gInv hinv]
  unfold metricTrace0S2InBasis
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  change gInv f r * (gInv e q *
    Tensor0SSpace.eval
      ((tensor0SFieldProduct (∞ : WithTop ℕ∞) A B x).domDomCongr
        curvatureQuadraticPairingPermutationZeroOneTwoThree)
      (metricTraceInput (I := I) (basis e) (basis q)
        (metricTraceInput (I := I) (basis f) (basis r)
          (fun p => basis (m p))))) =
      (gInv f r * gInv e q *
          Tensor0SSpace.eval (A x) (fun p => basis (![m 0, e, m 1, f] p))) *
        Tensor0SSpace.eval (B x) (fun p => basis (![m 2, q, m 3, r] p))
  have hroute :
      Tensor0SSpace.eval
          ((tensor0SFieldProduct (∞ : WithTop ℕ∞) A B x).domDomCongr
            curvatureQuadraticPairingPermutationZeroOneTwoThree)
          (metricTraceInput (I := I) (basis e) (basis q)
            (metricTraceInput (I := I) (basis f) (basis r)
              (fun p => basis (m p)))) =
        Tensor0SSpace.eval (tensor0SFieldProduct (∞ : WithTop ℕ∞) A B x)
          (fun i =>
            metricTraceInput (I := I) (basis e) (basis q)
              (metricTraceInput (I := I) (basis f) (basis r)
                (fun p => basis (m p)))
              (curvatureQuadraticPairingPermutationZeroOneTwoThree i)) := by
    exact Tensor0SSpace.domDomCongr_apply (I := I)
      curvatureQuadraticPairingPermutationZeroOneTwoThree _ _
  rw [hroute, tensor0SField_product_eval]
  have hA :
      (fun i : Fin 8 =>
        metricTraceInput (I := I) (basis e) (basis q)
          (metricTraceInput (I := I) (basis f) (basis r) (fun p => basis (m p)))
          (curvatureQuadraticPairingPermutationZeroOneTwoThree i)) ∘ Fin.castAdd 4 =
        fun p => basis (![m 0, e, m 1, f] p) := by
    funext p
    fin_cases p <;>
      simp [curvatureQuadraticPairingPermutationZeroOneTwoThree, Equiv.ofBijective, Fin.castAdd, Fin.castLE, metricTraceInput_apply]
  have hB :
      (fun i : Fin 8 =>
        metricTraceInput (I := I) (basis e) (basis q)
          (metricTraceInput (I := I) (basis f) (basis r) (fun p => basis (m p)))
          (curvatureQuadraticPairingPermutationZeroOneTwoThree i)) ∘ Fin.natAdd 4 =
        fun p => basis (![m 2, q, m 3, r] p) := by
    funext p
    fin_cases p <;>
      simp [curvatureQuadraticPairingPermutationZeroOneTwoThree, Equiv.ofBijective, Fin.natAdd, metricTraceInput_apply]
  rw [hA, hB]
  ring


omit [SigmaCompactSpace M] [T2Space M] [I.Boundaryless] in
theorem curvatureQuadraticPairing_zero_one_three_two_component {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (g : SmoothRiemannianMetric I M) {x : M}
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (gInv : Idx → Idx → Real)
    (hinv : MetricInverseInBasis (I := I) g x basis gInv)
    (A B : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 4)
    (m : Fin 4 → Idx) :
    component0S (I := I) basis (curvatureQuadraticPairing (I := I) g curvatureQuadraticPairingPermutationZeroOneThreeTwo A B x) m =
      ∑ f : Idx, ∑ r : Idx, ∑ e : Idx, ∑ q : Idx,
        gInv f r * gInv e q *
          component0S (I := I) basis (A x) ![m 0, e, m 1, f] *
            component0S (I := I) basis (B x) ![m 3, q, m 2, r] := by
  classical
  simp only [component0S_apply]
  unfold curvatureQuadraticPairing
  rw [metricTraceFirstTwoField_apply, metricTraceFirstTwo0STensor_apply,
    metricTraceFirstTwo0SAt_eq_sum_basis (I := I) g basis gInv hinv]
  unfold metricTrace0S2InBasis
  refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun r _ => ?_
  rw [metricTraceFirstTwoField_apply, metricTraceFirstTwo0STensor_apply,
    metricTraceFirstTwo0SAt_eq_sum_basis (I := I) g basis gInv hinv]
  unfold metricTrace0S2InBasis
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  change gInv f r * (gInv e q *
    Tensor0SSpace.eval
      ((tensor0SFieldProduct (∞ : WithTop ℕ∞) A B x).domDomCongr
        curvatureQuadraticPairingPermutationZeroOneThreeTwo)
      (metricTraceInput (I := I) (basis e) (basis q)
        (metricTraceInput (I := I) (basis f) (basis r)
          (fun p => basis (m p))))) =
      (gInv f r * gInv e q *
          Tensor0SSpace.eval (A x) (fun p => basis (![m 0, e, m 1, f] p))) *
        Tensor0SSpace.eval (B x) (fun p => basis (![m 3, q, m 2, r] p))
  have hroute :
      Tensor0SSpace.eval
          ((tensor0SFieldProduct (∞ : WithTop ℕ∞) A B x).domDomCongr
            curvatureQuadraticPairingPermutationZeroOneThreeTwo)
          (metricTraceInput (I := I) (basis e) (basis q)
            (metricTraceInput (I := I) (basis f) (basis r)
              (fun p => basis (m p)))) =
        Tensor0SSpace.eval (tensor0SFieldProduct (∞ : WithTop ℕ∞) A B x)
          (fun i =>
            metricTraceInput (I := I) (basis e) (basis q)
              (metricTraceInput (I := I) (basis f) (basis r)
                (fun p => basis (m p)))
              (curvatureQuadraticPairingPermutationZeroOneThreeTwo i)) := by
    exact Tensor0SSpace.domDomCongr_apply (I := I)
      curvatureQuadraticPairingPermutationZeroOneThreeTwo _ _
  rw [hroute, tensor0SField_product_eval]
  have hA :
      (fun i : Fin 8 =>
        metricTraceInput (I := I) (basis e) (basis q)
          (metricTraceInput (I := I) (basis f) (basis r) (fun p => basis (m p)))
          (curvatureQuadraticPairingPermutationZeroOneThreeTwo i)) ∘ Fin.castAdd 4 =
        fun p => basis (![m 0, e, m 1, f] p) := by
    funext p
    fin_cases p <;>
      simp [curvatureQuadraticPairingPermutationZeroOneThreeTwo, Equiv.ofBijective, Fin.castAdd, Fin.castLE, metricTraceInput_apply]
  have hB :
      (fun i : Fin 8 =>
        metricTraceInput (I := I) (basis e) (basis q)
          (metricTraceInput (I := I) (basis f) (basis r) (fun p => basis (m p)))
          (curvatureQuadraticPairingPermutationZeroOneThreeTwo i)) ∘ Fin.natAdd 4 =
        fun p => basis (![m 3, q, m 2, r] p) := by
    funext p
    fin_cases p <;>
      simp [curvatureQuadraticPairingPermutationZeroOneThreeTwo, Equiv.ofBijective, Fin.natAdd, metricTraceInput_apply]
  rw [hA, hB]
  ring


omit [SigmaCompactSpace M] [T2Space M] [I.Boundaryless] in
theorem curvatureQuadraticPairing_zero_two_one_three_component {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (g : SmoothRiemannianMetric I M) {x : M}
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (gInv : Idx → Idx → Real)
    (hinv : MetricInverseInBasis (I := I) g x basis gInv)
    (A B : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 4)
    (m : Fin 4 → Idx) :
    component0S (I := I) basis (curvatureQuadraticPairing (I := I) g curvatureQuadraticPairingPermutationZeroTwoOneThree A B x) m =
      ∑ f : Idx, ∑ r : Idx, ∑ e : Idx, ∑ q : Idx,
        gInv f r * gInv e q *
          component0S (I := I) basis (A x) ![m 0, e, m 2, f] *
            component0S (I := I) basis (B x) ![m 1, q, m 3, r] := by
  classical
  simp only [component0S_apply]
  unfold curvatureQuadraticPairing
  rw [metricTraceFirstTwoField_apply, metricTraceFirstTwo0STensor_apply,
    metricTraceFirstTwo0SAt_eq_sum_basis (I := I) g basis gInv hinv]
  unfold metricTrace0S2InBasis
  refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun r _ => ?_
  rw [metricTraceFirstTwoField_apply, metricTraceFirstTwo0STensor_apply,
    metricTraceFirstTwo0SAt_eq_sum_basis (I := I) g basis gInv hinv]
  unfold metricTrace0S2InBasis
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  change gInv f r * (gInv e q *
    Tensor0SSpace.eval
      ((tensor0SFieldProduct (∞ : WithTop ℕ∞) A B x).domDomCongr
        curvatureQuadraticPairingPermutationZeroTwoOneThree)
      (metricTraceInput (I := I) (basis e) (basis q)
        (metricTraceInput (I := I) (basis f) (basis r)
          (fun p => basis (m p))))) =
      (gInv f r * gInv e q *
          Tensor0SSpace.eval (A x) (fun p => basis (![m 0, e, m 2, f] p))) *
        Tensor0SSpace.eval (B x) (fun p => basis (![m 1, q, m 3, r] p))
  have hroute :
      Tensor0SSpace.eval
          ((tensor0SFieldProduct (∞ : WithTop ℕ∞) A B x).domDomCongr
            curvatureQuadraticPairingPermutationZeroTwoOneThree)
          (metricTraceInput (I := I) (basis e) (basis q)
            (metricTraceInput (I := I) (basis f) (basis r)
              (fun p => basis (m p)))) =
        Tensor0SSpace.eval (tensor0SFieldProduct (∞ : WithTop ℕ∞) A B x)
          (fun i =>
            metricTraceInput (I := I) (basis e) (basis q)
              (metricTraceInput (I := I) (basis f) (basis r)
                (fun p => basis (m p)))
              (curvatureQuadraticPairingPermutationZeroTwoOneThree i)) := by
    exact Tensor0SSpace.domDomCongr_apply (I := I)
      curvatureQuadraticPairingPermutationZeroTwoOneThree _ _
  rw [hroute, tensor0SField_product_eval]
  have hA :
      (fun i : Fin 8 =>
        metricTraceInput (I := I) (basis e) (basis q)
          (metricTraceInput (I := I) (basis f) (basis r) (fun p => basis (m p)))
          (curvatureQuadraticPairingPermutationZeroTwoOneThree i)) ∘ Fin.castAdd 4 =
        fun p => basis (![m 0, e, m 2, f] p) := by
    funext p
    fin_cases p <;>
      simp [curvatureQuadraticPairingPermutationZeroTwoOneThree, Equiv.ofBijective, Fin.castAdd, Fin.castLE, metricTraceInput_apply]
  have hB :
      (fun i : Fin 8 =>
        metricTraceInput (I := I) (basis e) (basis q)
          (metricTraceInput (I := I) (basis f) (basis r) (fun p => basis (m p)))
          (curvatureQuadraticPairingPermutationZeroTwoOneThree i)) ∘ Fin.natAdd 4 =
        fun p => basis (![m 1, q, m 3, r] p) := by
    funext p
    fin_cases p <;>
      simp [curvatureQuadraticPairingPermutationZeroTwoOneThree, Equiv.ofBijective, Fin.natAdd, metricTraceInput_apply]
  rw [hA, hB]
  ring


omit [SigmaCompactSpace M] [T2Space M] [I.Boundaryless] in
theorem curvatureQuadraticPairing_zero_three_one_two_component {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (g : SmoothRiemannianMetric I M) {x : M}
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (gInv : Idx → Idx → Real)
    (hinv : MetricInverseInBasis (I := I) g x basis gInv)
    (A B : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 4)
    (m : Fin 4 → Idx) :
    component0S (I := I) basis (curvatureQuadraticPairing (I := I) g curvatureQuadraticPairingPermutationZeroThreeOneTwo A B x) m =
      ∑ f : Idx, ∑ r : Idx, ∑ e : Idx, ∑ q : Idx,
        gInv f r * gInv e q *
          component0S (I := I) basis (A x) ![m 0, e, m 3, f] *
            component0S (I := I) basis (B x) ![m 1, q, m 2, r] := by
  classical
  simp only [component0S_apply]
  unfold curvatureQuadraticPairing
  rw [metricTraceFirstTwoField_apply, metricTraceFirstTwo0STensor_apply,
    metricTraceFirstTwo0SAt_eq_sum_basis (I := I) g basis gInv hinv]
  unfold metricTrace0S2InBasis
  refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun r _ => ?_
  rw [metricTraceFirstTwoField_apply, metricTraceFirstTwo0STensor_apply,
    metricTraceFirstTwo0SAt_eq_sum_basis (I := I) g basis gInv hinv]
  unfold metricTrace0S2InBasis
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  change gInv f r * (gInv e q *
    Tensor0SSpace.eval
      ((tensor0SFieldProduct (∞ : WithTop ℕ∞) A B x).domDomCongr
        curvatureQuadraticPairingPermutationZeroThreeOneTwo)
      (metricTraceInput (I := I) (basis e) (basis q)
        (metricTraceInput (I := I) (basis f) (basis r)
          (fun p => basis (m p))))) =
      (gInv f r * gInv e q *
          Tensor0SSpace.eval (A x) (fun p => basis (![m 0, e, m 3, f] p))) *
        Tensor0SSpace.eval (B x) (fun p => basis (![m 1, q, m 2, r] p))
  have hroute :
      Tensor0SSpace.eval
          ((tensor0SFieldProduct (∞ : WithTop ℕ∞) A B x).domDomCongr
            curvatureQuadraticPairingPermutationZeroThreeOneTwo)
          (metricTraceInput (I := I) (basis e) (basis q)
            (metricTraceInput (I := I) (basis f) (basis r)
              (fun p => basis (m p)))) =
        Tensor0SSpace.eval (tensor0SFieldProduct (∞ : WithTop ℕ∞) A B x)
          (fun i =>
            metricTraceInput (I := I) (basis e) (basis q)
              (metricTraceInput (I := I) (basis f) (basis r)
                (fun p => basis (m p)))
              (curvatureQuadraticPairingPermutationZeroThreeOneTwo i)) := by
    exact Tensor0SSpace.domDomCongr_apply (I := I)
      curvatureQuadraticPairingPermutationZeroThreeOneTwo _ _
  rw [hroute, tensor0SField_product_eval]
  have hA :
      (fun i : Fin 8 =>
        metricTraceInput (I := I) (basis e) (basis q)
          (metricTraceInput (I := I) (basis f) (basis r) (fun p => basis (m p)))
          (curvatureQuadraticPairingPermutationZeroThreeOneTwo i)) ∘ Fin.castAdd 4 =
        fun p => basis (![m 0, e, m 3, f] p) := by
    funext p
    fin_cases p <;>
      simp [curvatureQuadraticPairingPermutationZeroThreeOneTwo, Equiv.ofBijective, Fin.castAdd, Fin.castLE, metricTraceInput_apply]
  have hB :
      (fun i : Fin 8 =>
        metricTraceInput (I := I) (basis e) (basis q)
          (metricTraceInput (I := I) (basis f) (basis r) (fun p => basis (m p)))
          (curvatureQuadraticPairingPermutationZeroThreeOneTwo i)) ∘ Fin.natAdd 4 =
        fun p => basis (![m 1, q, m 2, r] p) := by
    funext p
    fin_cases p <;>
      simp [curvatureQuadraticPairingPermutationZeroThreeOneTwo, Equiv.ofBijective, Fin.natAdd, metricTraceInput_apply]
  rw [hA, hB]
  ring

def curvatureQuadraticCombination (g : SmoothRiemannianMetric I M)
    (A : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 4) :
    Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 4 :=
  (curvatureQuadraticPairing (I := I) g curvatureQuadraticPairingPermutationZeroOneTwoThree A A - curvatureQuadraticPairing (I := I) g curvatureQuadraticPairingPermutationZeroOneThreeTwo A A) +
    (curvatureQuadraticPairing (I := I) g curvatureQuadraticPairingPermutationZeroTwoOneThree A A - curvatureQuadraticPairing (I := I) g curvatureQuadraticPairingPermutationZeroThreeOneTwo A A)


omit [SigmaCompactSpace M] [T2Space M] [I.Boundaryless] in
theorem curvatureQuadraticCombination_component {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (g : SmoothRiemannianMetric I M) {x : M}
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (gInv : Idx → Idx → Real)
    (hinv : MetricInverseInBasis (I := I) g x basis gInv)
    (A : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 4)
    (m : Fin 4 → Idx) :
    component0S (I := I) basis (curvatureQuadraticCombination (I := I) g A x) m =
      (∑ f : Idx, ∑ r : Idx, ∑ e : Idx, ∑ q : Idx,
        gInv f r * gInv e q *
          component0S (I := I) basis (A x) ![m 0, e, m 1, f] *
            component0S (I := I) basis (A x) ![m 2, q, m 3, r]) -
      (∑ f : Idx, ∑ r : Idx, ∑ e : Idx, ∑ q : Idx,
        gInv f r * gInv e q *
          component0S (I := I) basis (A x) ![m 0, e, m 1, f] *
            component0S (I := I) basis (A x) ![m 3, q, m 2, r]) +
      (∑ f : Idx, ∑ r : Idx, ∑ e : Idx, ∑ q : Idx,
        gInv f r * gInv e q *
          component0S (I := I) basis (A x) ![m 0, e, m 2, f] *
            component0S (I := I) basis (A x) ![m 1, q, m 3, r]) -
      (∑ f : Idx, ∑ r : Idx, ∑ e : Idx, ∑ q : Idx,
        gInv f r * gInv e q *
          component0S (I := I) basis (A x) ![m 0, e, m 3, f] *
            component0S (I := I) basis (A x) ![m 1, q, m 2, r]) := by
  have h1 := curvatureQuadraticPairing_zero_one_two_three_component (I := I) g basis gInv hinv A A m
  have h2 := curvatureQuadraticPairing_zero_one_three_two_component (I := I) g basis gInv hinv A A m
  have h3 := curvatureQuadraticPairing_zero_two_one_three_component (I := I) g basis gInv hinv A A m
  have h4 := curvatureQuadraticPairing_zero_three_one_two_component (I := I) g basis gInv hinv A A m
  change
    (curvatureQuadraticPairing (I := I) g curvatureQuadraticPairingPermutationZeroOneTwoThree A A x) (fun p => basis (m p)) = _ at h1
  change
    (curvatureQuadraticPairing (I := I) g curvatureQuadraticPairingPermutationZeroOneThreeTwo A A x) (fun p => basis (m p)) = _ at h2
  change
    (curvatureQuadraticPairing (I := I) g curvatureQuadraticPairingPermutationZeroTwoOneThree A A x) (fun p => basis (m p)) = _ at h3
  change
    (curvatureQuadraticPairing (I := I) g curvatureQuadraticPairingPermutationZeroThreeOneTwo A A x) (fun p => basis (m p)) = _ at h4
  simp only [curvatureQuadraticCombination, component0S_apply, ContMDiffSection.coe_add,
    ContMDiffSection.coe_sub, Pi.add_apply, Pi.sub_apply,
    Tensor0SSpace.add_apply, Tensor0SSpace.sub_apply]
  rw [h1, h2, h3, h4]
  simp only [component0S_apply]
  ring

end DifferentialGeometry.PDE.RicciFlow

namespace DifferentialGeometry.PDE.RicciFlow

open Bundle
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

theorem curvatureQuadraticCombination_apply_isometry_basis
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (g : SmoothRiemannianMetric I M) (x : M)
    (ι : F ≃L[ℝ] TangentSpace I x) (h : F →L[ℝ] F →L[ℝ] ℝ)
    (hι : ∀ v w, g.inner x (ι v) (ι w) = h v w)
    (b : Module.Basis Idx ℝ F) (hInv : Idx → Idx → ℝ)
    (hinv : ∀ i j,
      (∑ k, hInv i k * h (b k) (b j)) = (if i = j then 1 else 0) ∧
      (∑ k, h (b i) (b k) * hInv k j) = (if i = j then 1 else 0))
    (A : Tensor0SField (𝕜 := ℝ) (I := I) (M := M) (n := ∞) 4)
    (m : Fin 4 → Idx) :
    curvatureQuadraticCombination g A x (fun q => ι (b (m q))) =
      bComp hInv (fun a b' c d => A x (vec4 (ι (b a)) (ι (b b')) (ι (b c)) (ι (b d))))
          (m 0) (m 1) (m 2) (m 3) -
        bComp hInv (fun a b' c d => A x (vec4 (ι (b a)) (ι (b b')) (ι (b c)) (ι (b d))))
          (m 0) (m 1) (m 3) (m 2) +
        bComp hInv (fun a b' c d => A x (vec4 (ι (b a)) (ι (b b')) (ι (b c)) (ι (b d))))
          (m 0) (m 2) (m 1) (m 3) -
        bComp hInv (fun a b' c d => A x (vec4 (ι (b a)) (ι (b b')) (ι (b c)) (ι (b d))))
          (m 0) (m 3) (m 1) (m 2) := by
  let basis := b.map ι.toLinearEquiv
  have hb (a : Idx) : basis a = ι (b a) := rfl
  have hreal : MetricInverseInBasis (I := I) g x basis hInv := by
    intro i j
    change (∑ k, hInv i k * g.inner x (basis k) (basis j)) = _ ∧
      (∑ k, g.inner x (basis i) (basis k) * hInv k j) = _
    simpa only [hb, hι] using hinv i j
  let R := fun a b' c d => A x (vec4 (ι (b a)) (ι (b b')) (ι (b c)) (ι (b d)))
  have hRm (a b' c d : Idx) :
      component0S (I := I) basis (A x) ![a, b', c, d] = R a b' c d := by
    change A x _ = A x _
    congr 1
    funext q
    fin_cases q <;> rfl
  have hB (a b' c d : Idx) :
      bComp hInv R a b' c d =
        ∑ f, ∑ r, ∑ e, ∑ q, hInv f r * hInv e q * R a e b' f * R c q d r := by
    unfold bComp
    rw [DifferentialGeometry.Tensor.SlotAlgebra.sum_rotate4_two]
    refine Finset.sum_congr rfl fun f _ => ?_
    refine Finset.sum_congr rfl fun r _ => ?_
    refine Finset.sum_congr rfl fun e _ => ?_
    refine Finset.sum_congr rfl fun q _ => ?_
    ring
  have hcomp := curvatureQuadraticCombination_component g basis hInv hreal A m
  simp only [hRm] at hcomp
  rw [← hB, ← hB, ← hB, ← hB] at hcomp
  exact hcomp

end DifferentialGeometry.PDE.RicciFlow

namespace DifferentialGeometry.Geometry.Curvature

open Bundle
open PDE.RicciFlow
open Tensor0SBundle
open scoped Manifold ContDiff BigOperators RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

omit [FiniteDimensional ℝ F] in
theorem curvatureQuadraticContraction_compContinuousLinearMap
    {Idx : Type*} [Fintype Idx] (b : OrthonormalBasis Idx ℝ F)
    (g : SmoothRiemannianMetric I M) (x : M)
    (ι : F ≃L[ℝ] TangentSpace I x)
    (hι : ∀ v w, g.inner x (ι v) (ι w) = ⟪v, w⟫)
    (A : Tensor0SField (𝕜 := ℝ) (I := I) (M := M) (n := ∞) 4) :
    curvatureQuadraticContraction b
        ((A x).compContinuousLinearMap (fun _ => ι.toContinuousLinearMap)) =
      -((curvatureQuadraticPairing g curvatureQuadraticPairingPermutationZeroOneTwoThree A A x).compContinuousLinearMap
        (fun _ => ι.toContinuousLinearMap)) := by
  classical
  let basis := b.toBasis.map ι.toLinearEquiv
  let δ : Idx → Idx → ℝ := fun i j => if i = j then 1 else 0
  have hb (i : Idx) : basis i = ι (b i) := rfl
  have hinv : MetricInverseInBasis g x basis δ := by
    intro i j
    change (∑ k, δ i k * g.inner x (basis k) (basis j)) = _ ∧
      (∑ k, g.inner x (basis i) (basis k) * δ k j) = _
    simp only [hb, hι]
    simp [δ, b.inner_eq_ite]
  apply ContinuousMultilinearMap.toMultilinearMap_injective
  apply Module.Basis.ext_multilinear (fun _ : Fin 4 => b.toBasis)
  intro m
  change curvatureQuadraticContraction b _ (fun q => b (m q)) =
    -((curvatureQuadraticPairing g curvatureQuadraticPairingPermutationZeroOneTwoThree A A x).compContinuousLinearMap
      (fun _ => ι.toContinuousLinearMap)) (fun q => b (m q))
  have hvec : (fun q : Fin 4 => b (m q)) = ![b (m 0), b (m 1), b (m 2), b (m 3)] := by
    ext q
    fin_cases q <;> rfl
  rw [hvec, curvatureQuadraticContraction_apply]
  have hcomp := curvatureQuadraticPairing_zero_one_two_three_component
    g basis δ hinv A A m
  have heval (a c d e : F) :
      ((A x).compContinuousLinearMap (fun _ => ι.toContinuousLinearMap)) ![a, c, d, e] =
        A x ![ι a, ι c, ι d, ι e] := by
    change A x _ = _
    congr 1
    ext q
    fin_cases q <;> rfl
  simp only [heval]
  have hc : ∀ a c d e : Idx,
      component0S basis (A x) ![a, c, d, e] = A x ![ι (b a), ι (b c), ι (b d), ι (b e)] := by
    intro a c d e
    change A x _ = _
    congr 1
    ext q
    fin_cases q <;> rfl
  simp only [hc] at hcomp
  have hsum :
      (curvatureQuadraticPairing g curvatureQuadraticPairingPermutationZeroOneTwoThree A A x)
        (fun q => basis (m q)) =
      ∑ f, ∑ e, A x ![ι (b (m 0)), ι (b e), ι (b (m 1)), ι (b f)] *
        A x ![ι (b (m 2)), ι (b e), ι (b (m 3)), ι (b f)] := by
    simpa [δ] using hcomp
  change _ = -(curvatureQuadraticPairing g
    curvatureQuadraticPairingPermutationZeroOneTwoThree A A x)
      (fun q => ι (![b (m 0), b (m 1), b (m 2), b (m 3)] q))
  have harg : (fun q : Fin 4 => ι (![b (m 0), b (m 1), b (m 2), b (m 3)] q)) =
      fun q => basis (m q) := by
    ext q
    fin_cases q <;> rfl
  rw [harg, hsum]
  congr 1
  exact Finset.sum_comm

theorem curvatureQuadraticReactionTensor_compContinuousLinearMap
    (g : SmoothRiemannianMetric I M) (x : M)
    (ι : F ≃L[ℝ] TangentSpace I x)
    (hι : ∀ v w, g.inner x (ι v) (ι w) = ⟪v, w⟫)
    (A : Tensor0SField (𝕜 := ℝ) (I := I) (M := M) (n := ∞) 4) :
    curvatureQuadraticReactionTensor
        ((A x).compContinuousLinearMap (fun _ => ι.toContinuousLinearMap)) =
      (-2 : ℝ) • (curvatureQuadraticCombination g A x).compContinuousLinearMap
        (fun _ => ι.toContinuousLinearMap) := by
  classical
  let b := stdOrthonormalBasis ℝ F
  let δ : Fin (Module.finrank ℝ F) → Fin (Module.finrank ℝ F) → ℝ :=
    fun i j => if i = j then 1 else 0
  let T := (A x).compContinuousLinearMap (fun _ => ι.toContinuousLinearMap)
  apply ContinuousMultilinearMap.toMultilinearMap_injective
  apply Module.Basis.ext_multilinear (fun _ : Fin 4 => b.toBasis)
  intro m
  change curvatureQuadraticReactionTensor T (fun q => b (m q)) =
    (-2 : ℝ) * ((curvatureQuadraticCombination g A x).compContinuousLinearMap
      (fun _ => ι.toContinuousLinearMap)) (fun q => b (m q))
  have hvec : (fun q : Fin 4 => b (m q)) = ![b (m 0), b (m 1), b (m 2), b (m 3)] := by
    ext q
    fin_cases q <;> rfl
  rw [hvec, curvatureQuadraticReactionTensor_eq_of_orthonormalBasis b,
    curvatureQuadraticReaction_apply]
  have hinv : ∀ i j,
      (∑ k, δ i k * ⟪b k, b j⟫) = (if i = j then 1 else 0) ∧
      (∑ k, ⟪b i, b k⟫ * δ k j) = (if i = j then 1 else 0) := by
    intro i j
    simp [δ, b.inner_eq_ite]
  have hr := curvatureQuadraticCombination_apply_isometry_basis g x ι
    (innerSL ℝ : F →L[ℝ] F →L[ℝ] ℝ) hι b.toBasis δ hinv A m
  simp only [OrthonormalBasis.coe_toBasis] at hr
  have heval : ((curvatureQuadraticCombination g A x).compContinuousLinearMap
      (fun _ => ι.toContinuousLinearMap)) ![b (m 0), b (m 1), b (m 2), b (m 3)] =
      curvatureQuadraticCombination g A x (fun q => ι (b (m q))) := by
    change curvatureQuadraticCombination g A x _ = _
    congr 1
    ext q
    fin_cases q <;> rfl
  rw [heval, hr]
  have hB (a c d e : Fin (Module.finrank ℝ F)) :
      curvatureQuadraticContraction b T ![b a, b c, b d, b e] =
        -bComp δ (fun a c d e => A x (vec4 (ι (b a)) (ι (b c)) (ι (b d)) (ι (b e))))
          a c d e := by
    have heval (a c d e : F) : T ![a, c, d, e] = A x (vec4 (ι a) (ι c) (ι d) (ι e)) := by
      change A x _ = A x _
      congr 1
      ext q
      fin_cases q <;> rfl
    simp [curvatureQuadraticContraction_apply, bComp, δ, heval]
  dsimp only
  rw [hB, hB, hB, hB]
  ring

end DifferentialGeometry.Geometry.Curvature
end
end
-- ====== end DifferentialGeometry/Geometry/Curvature/QuadraticTensor.lean ======
