-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Calculus/MultilinearZero.lean, DifferentialGeometry/Geometry/Connection/ParallelTransport/Derivative/CovariantDerivativeDifference.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Evolution/Ricci/Transport/BackwardConnection.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Jacobi/Regularized.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Analysis.Calculus.Multilinear
import Submission.DG.Geometry.Metric.DeTurck.ConnectionDifference.Basic
import Submission.DG.Geometry.Connection.ParallelTransport.Naturality.Pullback
import Submission.DG.Geometry.Curvature.Metric.Defs
import Submission.DG.Geometry.Flow.RicciFlow.Evolution.Ricci.Derivation.CoordinateRegularity
import Submission.DG.Geometry.Flow.RicciFlow.Uniqueness.Forward.Connection.Bounds
import Submission.DG.Analysis.Calculus.Derivative.Curve
import Submission.DG.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong
import Submission.DG.Geometry.Operator.Gradient.MetricSharpSmoothness
import Submission.DG.Geometry.Connection.TensorNabla.InducedConnection
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.LGeometry.Geodesic.ExponentialMap
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.LGeometry.Variation.MovingMetric
import Submission.DG.Geometry.Comparison.Variation.Covariant.Jets
import Submission.DG.Geometry.Exponential.Variation.Jacobi
import Submission.DG.Geometry.Connection.ParallelTransport.Derivative.TensorDerivativeAlong
import Submission.DG.Geometry.Flow.RicciFlow.Solution.Regularity
import Submission.DG.Geometry.Operator.Hessian.Trace.Realization
import Submission.DG.Geometry.Connection.TensorNabla.Iterated.Basic
import Submission.DG.Geometry.Metric.TensorInner.Cotangent.Riemannian
import Submission.DG.Geometry.Metric.TensorInner.Tensor0S.Coordinates.Expansion

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Calculus/MultilinearZero.lean ======
section


noncomputable section

namespace DifferentialGeometry.Analysis.Calculus

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem cml_deriv_zero {n : ℕ}
    {A : ℝ → ContinuousMultilinearMap ℝ (fun _ : Fin n => E) F}
    {A' : ContinuousMultilinearMap ℝ (fun _ : Fin n => E) F}
    {V : Fin n → ℝ → E} {V' : Fin n → E} {s : ℝ}
    (hA : HasDerivAt A A' s) (hV : ∀ i, HasDerivAt (V i) (V' i) s)
    (hzero : A s = 0) :
    HasDerivAt (fun r => A r (fun i => V i r))
      (A' (fun i => V i s)) s := by
  simpa only [hzero, zero_apply, Finset.sum_const_zero, add_zero] using
    hA.continuousMultilinearMap_apply hV

end DifferentialGeometry.Analysis.Calculus
end
end
-- ====== end DifferentialGeometry/Analysis/Calculus/MultilinearZero.lean ======

-- ====== begin DifferentialGeometry/Geometry/Connection/ParallelTransport/Derivative/CovariantDerivativeDifference.lean ======
section


set_option autoImplicit false

noncomputable section

open Set Function Filter Bundle Manifold
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian.AlongCurve

namespace DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong

universe uE uH uM

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E] [CompleteSpace E]
  [NeZero (Module.finrank Real E)]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type uM} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
  [BoundarylessManifold I M]

omit [NeZero (Module.finrank Real E)] [SigmaCompactSpace M] in
theorem covAlong_diff
    (g₁ g₂ : SmoothRiemannianMetric I M) (gamma : Real → M)
    (V : ∀ r, TangentSpace I (gamma r)) (t : Real)
    (hgamma : MDifferentiableAt (modelWithCornersSelf Real Real) I gamma t) :
    covDerivAlong (I := I) g₁ gamma V t -
        covDerivAlong (I := I) g₂ gamma V t =
      (CovariantDerivative.difference
        (metricCov (I := I) g₁) (metricCov (I := I) g₂) (gamma t))
        (V t)
        ((mfderiv (modelWithCornersSelf Real Real) I gamma t :
          Real →L[Real] TangentSpace I (gamma t)) (1 : Real)) := by
  classical
  obtain ⟨Y, hY⟩ := ContMDiffSection.exists_eq_at
    (I := I) (F := E) (V := TangentSpace I) (n := (⊤ : ℕ∞))
    (gamma t) (V t)
  let W : ∀ r, TangentSpace I (gamma r) := fun r ↦ Y (gamma r)
  have hrep : chartRepAt (I := I) gamma V t t =
      chartRepAt (I := I) gamma W t t := by
    simp only [chartRepAt_apply, W, hY]
  have hfield :
      covDerivAlong (I := I) g₁ gamma V t -
          covDerivAlong (I := I) g₂ gamma V t =
        covDerivAlong (I := I) g₁ gamma W t -
          covDerivAlong (I := I) g₂ gamma W t := by
    simp only [covDerivAlong_def, ← map_sub]
    congr 1
    simp only [chartCovDerivAlong_def]
    rw [hrep]
    abel
  rw [hfield, covAlong_sec (I := I) g₁ gamma Y t hgamma,
    covAlong_sec (I := I) g₂ gamma Y t hgamma]
  have hdiff := DifferentialGeometry.PDE.DeTurck.connectionDifference_apply
    (I := I) g₁ g₂ Y.mdifferentiableAt
    ((mfderiv (modelWithCornersSelf Real Real) I gamma t :
      Real →L[Real] TangentSpace I (gamma t)) (1 : Real))
  simpa only [DifferentialGeometry.PDE.DeTurck.connectionDifference, metricCov,
    LeviCivita, hY] using hdiff.symm

end DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
end
end
-- ====== end DifferentialGeometry/Geometry/Connection/ParallelTransport/Derivative/CovariantDerivativeDifference.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Evolution/Ricci/Transport/BackwardConnection.lean ======
section


set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow

open Bundle Filter DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Analysis.Calculus
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Tensor.Multilinear
open DifferentialGeometry.TensorLieDeriv
open scoped Manifold ContDiff Topology BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]

omit [SigmaCompactSpace M] in
theorem connBack_pair
    {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S) (T tau : Real)
    (ht : T - tau ∈ D.regular) (x : M)
    (X Y W : TangentSpace I x) :
    HasDerivAt
      (fun r : Real ↦
        (S.base.metric (T - tau)).inner x
          (CovariantDerivative.difference
            (metricCov (I := I) (S.base.metric (T - r)))
            (metricCov (I := I) (S.base.metric (T - tau))) x Y X)
          W)
      (let dRic := totalNabla0SFun (𝕜 := Real) (I := I)
          2 (S.base.connection (T - tau)) (S.ricci (T - tau)) x;
        dRic (vec3 X Y W) + dRic (vec3 Y X W) - dRic (vec3 W X Y))
      tau := by
  classical
  let frame := coordinateFrameAt (I := I) x
  let hframe := coordinateFrameAt_isLocalFrame_one (I := I) x
  let u := coordinateFrameSet (I := I) x
  have hx : x ∈ u := coordinateFrameAt_mem (I := I) x
  let b := hframe.toBasisAt hx
  let gInv := coordInv (I := I) S x
  let nr := nablaRicComp (I := I) S frame
  let rhs : CoordinateIdx (𝕜 := Real) E → CoordinateIdx (𝕜 := Real) E →
      CoordinateIdx (𝕜 := Real) E → Real :=
    fun i j k ↦ christoffelEvolutionRHSInFrame (M := M) gInv nr
      (T - tau) x i j k
  let Af : TangentSpace I x →L[Real]
      TangentSpace I x →L[Real] TangentSpace I x :=
    bilinOfComp (I := I) b rhs
  let A : TangentSpace I x →L[Real]
      TangentSpace I x →L[Real] TangentSpace I x := -Af
  let Adot : (y : M) →
      TangentSpace I y →L[Real] TangentSpace I y →L[Real] TangentSpace I y :=
    fun y ↦ dite (y = x) (fun h ↦ h.symm ▸ A) (fun _ ↦ 0)
  let g₁ : Real → SmoothRiemannianMetric I M :=
    fun r ↦ S.base.metric (T - r)
  let g₂ : Real → SmoothRiemannianMetric I M :=
    fun _ ↦ S.base.metric (T - tau)
  have hAat : Adot x = A := by
    simp [Adot]
  have hcoeff : ∀ i j k : CoordinateIdx (𝕜 := Real) E,
      hframe.coeff k x ((Adot x (frame j x)) (frame i x)) = -rhs i j k := by
    intro i j k
    rw [hAat]
    simp only [A, neg_apply, map_neg]
    rw [coeff_bilinOfComp (I := I) frame hframe hx rhs i j k]
  have hGamma : ∀ i j k : CoordinateIdx (𝕜 := Real) E,
      HasDerivAt
        (fun r : Real ↦
          christoffelSymbolInFrame
              (metricCov (I := I) (g₁ r)) frame hframe x i j k -
            christoffelSymbolInFrame
              (metricCov (I := I) (g₂ r)) frame hframe x i j k)
        (hframe.coeff k x ((Adot x (frame j x)) (frame i x))) tau := by
    intro i j k
    have hback := coordGammaBack (I := I) S hS x T tau ht x hx i j k
    have hsub := hback.sub_const
      (christoffelSymbolInFrame
        (metricCov (I := I) (S.base.metric (T - tau))) frame hframe x i j k)
    simpa [g₁, g₂, frame, hframe, rhs, gInv, nr,
      SolutionOn.family_connection, SolutionFamily.connection, metricCov,
      hcoeff i j k] using hsub
  have hvec := connectionDifferenceVec_hasDerivAt (I := I) g₁ g₂ frame hframe
    (coordinateFrameSet_open (I := I) x) hx Adot hGamma X Y
  have hpair := ((S.base.metric (T - tau)).inner x).flip W
    |>.hasFDerivAt.comp_hasDerivAt tau hvec
  let N : Tensor0SSpace 3 I x :=
    totalNabla0SFun (𝕜 := Real) (I := I)
      2 (S.base.connection (T - tau)) (S.ricci (T - tau)) x
  have hinv : MetricInverseInBasis (I := I)
      (S.base.metric (T - tau)) x b
      (fun i j ↦ gInv (T - tau) x i j) := by
    have hb : b = coordinateFrameAtBasis (I := I) x hx := by
      ext i
      simp [b]
    rw [hb]
    simpa [frame, gInv, u, coordInv] using
      (gInvBasisAt (I := I) (S.base.metric (T - tau)) x hx)
  have hnr : ∀ d a c : CoordinateIdx (𝕜 := Real) E,
      nr (T - tau) x d a c =
        component0S (I := I) b N
          (fun s : Fin 3 ↦ if s = 0 then d else if s = 1 then a else c) := by
    intro d a c
    simp only [nr, nablaRicComp_apply, N, component0S_apply]
    congr 1
    funext q
    fin_cases q <;> simp [vec3, b, frame]
  have hfwd := lower_connection_difference_eq_hamilton_combination
    (I := I) (S.base.metric (T - tau)) b
    (fun i j ↦ gInv (T - tau) x i j) hinv N
    (fun d a c ↦ nr (T - tau) x d a c) hnr
  have hspeed :
      (S.base.metric (T - tau)).inner x ((A Y) X) W =
        N (vec3 X Y W) + N (vec3 Y X W) - N (vec3 W X Y) := by
    have heval := congrArg
      (fun Q : Tensor0SSpace 3 I x ↦ Q (vec3 X Y W)) hfwd
    have hham : hamiltonConnectionDifferenceCombination (I := I) N (vec3 X Y W) =
        -N (vec3 X Y W) - N (vec3 Y X W) + N (vec3 W X Y) := by
      change Tensor0SSpace.eval (hamiltonConnectionDifferenceCombination (I := I) N)
        (vec3 X Y W) = _
      unfold hamiltonConnectionDifferenceCombination
      simp only [Tensor0SSpace.eval_add, Tensor0SSpace.eval_smul,
        reindexCovariantThreeTensor_apply, smul_eq_mul]
      have hswap :
          (fun q : Fin 3 ↦ vec3 X Y W (Equiv.swap (0 : Fin 3) 1 q)) =
            vec3 Y X W := by
        funext q
        fin_cases q <;> rfl
      rw [hswap]
      ring_nf
      congr 1
      apply congrArg N
      funext q
      fin_cases q <;> rfl
    change lowerBilin (I := I)
        (metricTensorField (I := I) (S.base.metric (T - tau)) x) Af
          (vec3 X Y W) = hamiltonConnectionDifferenceCombination (I := I) N (vec3 X Y W) at heval
    change Tensor0SSpace.eval
        (lowerBilin (I := I)
          (metricTensorField (I := I) (S.base.metric (T - tau)) x) Af)
          (vec3 X Y W) =
        Tensor0SSpace.eval (hamiltonConnectionDifferenceCombination (I := I) N)
          (vec3 X Y W) at heval
    rw [lowerBilin_apply, metricTensorField_eval] at heval
    change Tensor0SSpace.eval (hamiltonConnectionDifferenceCombination (I := I) N)
      (vec3 X Y W) = _ at hham
    rw [hham] at heval
    have heval' :
        (S.base.metric (T - tau)).inner x ((Af Y) X) W =
          -N (vec3 X Y W) - N (vec3 Y X W) + N (vec3 W X Y) := by
      simpa [vec3] using heval
    simp only [A, neg_apply, map_neg]
    linarith [heval']
  have hspeed' :
      ((S.base.metric (T - tau)).inner x).flip W ((Adot x Y) X) =
        N (vec3 X Y W) + N (vec3 Y X W) - N (vec3 W X Y) := by
    rw [hAat]
    exact hspeed
  have hpair' := hpair.congr_deriv hspeed'
  convert hpair' using 1; rfl

omit [SigmaCompactSpace M] in
private theorem connBack_frame_sq
    {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S) (T : Real)
    (alpha : Real → M) (s : Real)
    (ht : T - s ^ 2 ∈ D.regular)
    (halpha : MDifferentiableAt 𝓘(Real, Real) I alpha s)
    (K : Fin 3 → CoordinateIdx (𝕜 := Real) E) :
    HasDerivAt
      (fun r : Real ↦
        (S.base.metric (T - s ^ 2)).inner (alpha r)
          (CovariantDerivative.difference
            (metricCov (I := I) (S.base.metric (T - r ^ 2)))
            (metricCov (I := I) (S.base.metric (T - s ^ 2)))
            (alpha r)
            (coordinateFrameAt (I := I) (alpha s) (K 1) (alpha r))
            (coordinateFrameAt (I := I) (alpha s) (K 0) (alpha r)))
          (coordinateFrameAt (I := I) (alpha s) (K 2) (alpha r)))
      ((2 * s) *
        (let N := totalNabla0SFun (𝕜 := Real) (I := I)
            2 (S.base.connection (T - s ^ 2))
              (S.ricci (T - s ^ 2)) (alpha s)
         N (vec3
              (coordinateFrameAt (I := I) (alpha s) (K 0) (alpha s))
              (coordinateFrameAt (I := I) (alpha s) (K 1) (alpha s))
              (coordinateFrameAt (I := I) (alpha s) (K 2) (alpha s))) +
         N (vec3
              (coordinateFrameAt (I := I) (alpha s) (K 1) (alpha s))
              (coordinateFrameAt (I := I) (alpha s) (K 0) (alpha s))
              (coordinateFrameAt (I := I) (alpha s) (K 2) (alpha s))) -
         N (vec3
              (coordinateFrameAt (I := I) (alpha s) (K 2) (alpha s))
              (coordinateFrameAt (I := I) (alpha s) (K 0) (alpha s))
              (coordinateFrameAt (I := I) (alpha s) (K 1) (alpha s)))))
      s := by
  classical
  let x₀ := alpha s
  let q := S.base.metric (T - s ^ 2)
  let frame := coordinateFrameAt (I := I) x₀
  let hframe := coordinateFrameAt_isLocalFrame_one (I := I) x₀
  let u := coordinateFrameSet (I := I) x₀
  have hu : IsOpen u := coordinateFrameSet_open (I := I) x₀
  have hx₀ : x₀ ∈ u := coordinateFrameAt_mem (I := I) x₀
  let F : Real → M → Real := fun r x ↦
    q.inner x
      (CovariantDerivative.difference
        (metricCov (I := I) (S.base.metric (T - r ^ 2)))
        (metricCov (I := I) q) x (frame (K 1) x) (frame (K 0) x))
      (frame (K 2) x)
  have htime : ContMDiffAt (𝓘(Real, Real).prod I)
      (𝓘(Real, Real).prod I) ∞
      (fun p : Real × M ↦ (T - p.1 ^ 2, p.2)) (s, x₀) := by
    exact (contMDiffAt_const.sub (contMDiffAt_fst.pow 2)).prodMk
      contMDiffAt_snd
  have hfrozen : ContMDiffAt (𝓘(Real, Real).prod I)
      (𝓘(Real, Real).prod I) ∞
      (fun p : Real × M ↦ (T - s ^ 2, p.2)) (s, x₀) :=
    contMDiffAt_const.prodMk contMDiffAt_snd
  have hsum : ContMDiffAt (𝓘(Real, Real).prod I) 𝓘(Real, Real) 1
      (fun p : Real × M ↦
        ∑ k : CoordinateIdx (𝕜 := Real) E,
          (christoffelSymbolInFrame
                (S.family.connection (T - p.1 ^ 2)) frame hframe p.2
                (K 0) (K 1) k -
            christoffelSymbolInFrame
                (S.family.connection (T - s ^ 2)) frame hframe p.2
                (K 0) (K 1) k) *
            q.inner p.2 (frame k p.2) (frame (K 2) p.2))
      (s, x₀) := by
    refine ContMDiffAt.sum fun k _ ↦ ?_
    have hvar : ContMDiffAt (𝓘(Real, Real).prod I) 𝓘(Real, Real) 1
        (fun p : Real × M ↦ christoffelSymbolInFrame
          (S.family.connection (T - p.1 ^ 2)) frame hframe p.2
          (K 0) (K 1) k) (s, x₀) :=
      ((coordGammaSmoothInf (I := I) S hS x₀
        ⟨T - s ^ 2, ht⟩ x₀ hx₀ (K 0) (K 1) k).of_le
          (by norm_num)).comp (s, x₀) (htime.of_le (by norm_num))
    have hbase : ContMDiffAt (𝓘(Real, Real).prod I) 𝓘(Real, Real) 1
        (fun p : Real × M ↦ christoffelSymbolInFrame
          (S.family.connection (T - s ^ 2)) frame hframe p.2
          (K 0) (K 1) k) (s, x₀) :=
      ((coordGammaSmoothInf (I := I) S hS x₀
        ⟨T - s ^ 2, ht⟩ x₀ hx₀ (K 0) (K 1) k).of_le
          (by norm_num)).comp (s, x₀) (hfrozen.of_le (by norm_num))
    have hmetric : ContMDiffAt I 𝓘(Real, Real) 1
        (fun x : M ↦ q.inner x (frame k x) (frame (K 2) x)) x₀ :=
      DifferentialGeometry.Geometry.Curvature.CovariantDerivative.metric_inner_contMDiffAt
        q (hframe.contMDiffAt hu hx₀ k)
          (hframe.contMDiffAt hu hx₀ (K 2)) (by simp)
    exact (hvar.sub hbase).mul
      (hmetric.comp (s, x₀) contMDiffAt_snd)
  have hFjoint : MDifferentiableAt (𝓘(Real, Real).prod I)
      𝓘(Real, Real) (fun p : Real × M ↦ F p.1 p.2) (s, x₀) := by
    have heq : (fun p : Real × M ↦ F p.1 p.2) =ᶠ[𝓝 (s, x₀)]
        fun p : Real × M ↦
          ∑ k : CoordinateIdx (𝕜 := Real) E,
            (christoffelSymbolInFrame
                  (S.family.connection (T - p.1 ^ 2)) frame hframe p.2
                  (K 0) (K 1) k -
              christoffelSymbolInFrame
                  (S.family.connection (T - s ^ 2)) frame hframe p.2
                  (K 0) (K 1) k) *
              q.inner p.2 (frame k p.2) (frame (K 2) p.2) := by
      have hmem : ∀ᶠ p : Real × M in 𝓝 (s, x₀), p.2 ∈ u :=
        (continuous_snd.tendsto (s, x₀)).eventually (hu.mem_nhds hx₀)
      filter_upwards [hmem] with p hp
      rw [show F p.1 p.2 = q.inner p.2
          (CovariantDerivative.difference
            (metricCov (I := I) (S.base.metric (T - p.1 ^ 2)))
            (metricCov (I := I) q) p.2 (frame (K 1) p.2)
              (frame (K 0) p.2)) (frame (K 2) p.2) from rfl]
      rw [christoffelSymbolDifference_expansion
        (metricCov (I := I) (S.base.metric (T - p.1 ^ 2)))
        (metricCov (I := I) q) frame hframe hp (K 0) (K 1)]
      simp only [map_sum, map_smul, FunLike.coe_sum,
        Finset.sum_apply, smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [christoffelSymbolDifferenceInFrame_eq_sub]
      · rfl
      · exact (hframe.contMDiffAt hu hp (K 1)).mdifferentiableAt
          one_ne_zero
    exact (hsum.congr_of_eventuallyEq heq).mdifferentiableAt
      (by simp)
  have hzero : (fun x : M ↦ F s x) =ᶠ[𝓝 x₀] fun _ ↦ 0 := by
    filter_upwards [hu.mem_nhds hx₀] with x hx
    rw [show F s x = q.inner x
        (CovariantDerivative.difference
          (metricCov (I := I) q) (metricCov (I := I) q) x
          (frame (K 1) x) (frame (K 0) x)) (frame (K 2) x) from rfl]
    rw [christoffelSymbolDifference_expansion
      (metricCov (I := I) q) (metricCov (I := I) q)
      frame hframe hx (K 0) (K 1)]
    simp only [map_sum, map_smul, FunLike.coe_sum,
      Finset.sum_apply, smul_apply, smul_eq_mul]
    apply Finset.sum_eq_zero
    intro k _
    rw [christoffelSymbolDifferenceInFrame_eq_sub]
    · simp
    · exact (hframe.contMDiffAt hu hx (K 1)).mdifferentiableAt
        one_ne_zero
  have hfixed : HasDerivAt (fun r : Real ↦ F r x₀)
      ((2 * s) *
        (let N := totalNabla0SFun (𝕜 := Real) (I := I)
            2 (S.base.connection (T - s ^ 2))
              (S.ricci (T - s ^ 2)) x₀
         N (vec3 (frame (K 0) x₀) (frame (K 1) x₀)
              (frame (K 2) x₀)) +
         N (vec3 (frame (K 1) x₀) (frame (K 0) x₀)
              (frame (K 2) x₀)) -
         N (vec3 (frame (K 2) x₀) (frame (K 0) x₀)
              (frame (K 1) x₀)))) s := by
    have houter := connBack_pair (I := I) S hS T (s ^ 2) ht x₀
      (frame (K 0) x₀) (frame (K 1) x₀) (frame (K 2) x₀)
    have hsquare : HasDerivAt (fun r : Real ↦ r ^ 2) (2 * s) s := by
      simpa using hasDerivAt_pow 2 s
    have hcomp := houter.comp_of_eq s hsquare (by rfl)
    simpa [F, q, Function.comp_def, mul_comm] using hcomp
  have hdiag := hasDerivAt_diag0 hFjoint halpha hzero hfixed
  simpa only [F, q, frame, x₀, SolutionOn.family_connection] using hdiag

omit [SigmaCompactSpace M] in
private theorem connBack_low_sq_diff
    {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S) (T : Real)
    (alpha : Real → M) (s : Real)
    (ht : T - s ^ 2 ∈ D.regular)
    (halpha : MDifferentiableAt 𝓘(Real, Real) I alpha s) :
    DifferentiableAt Real
      (fun r ↦ tensor0SModelAt (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        3 (alpha s) (alpha r)
        (lowerBilin (I := I)
          (metricTensorField (I := I) (S.base.metric (T - s ^ 2)) (alpha r))
          (CovariantDerivative.difference
            (metricCov (I := I) (S.base.metric (T - r ^ 2)))
            (metricCov (I := I) (S.base.metric (T - s ^ 2))) (alpha r)))) s := by
  classical
  let : CompleteSpace E := FiniteDimensional.complete Real E
  let : NormedAddCommGroup
      (ContinuousMultilinearMap Real (fun _ : Fin 3 => E) Real) :=
    ContinuousMultilinearMap.normedAddCommGroup
  let : NormedSpace Real
      (ContinuousMultilinearMap Real (fun _ : Fin 3 => E) Real) :=
    ContinuousMultilinearMap.normedSpace
  let x₀ := alpha s
  let q := S.base.metric (T - s ^ 2)
  let e := trivializationAt E (TangentSpace I : M → Type _) x₀
  let b := Module.finBasis Real E
  let b₃ := continuousMultilinearMapBasis (𝕜 := Real) (F := E) b 3
  let frame := coordinateFrameAt (I := I) x₀
  let C : (r : Real) → Tensor0SSpace 3 I (alpha r) := fun r ↦
    lowerBilin (I := I) (metricTensorField (I := I) q (alpha r))
      (CovariantDerivative.difference
        (metricCov (I := I) (S.base.metric (T - r ^ 2)))
        (metricCov (I := I) q) (alpha r))
  let Cm : Real → Tensor0SModel 3 Real E := fun r ↦
    tensor0SModelAt (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      3 x₀ (alpha r) (C r)
  let c : (Fin 3 → CoordinateIdx (𝕜 := Real) E) → Real → Real :=
    fun K r ↦ C r (fun i ↦ frame (K i) (alpha r))
  let B : Real → Tensor0SModel 3 Real E := fun r ↦
    ∑ K, c K r • b₃ K
  have hc : ∀ K, DifferentiableAt Real (c K) s := by
    intro K
    exact (connBack_frame_sq (I := I) S hS T alpha s ht halpha K).differentiableAt
  have hB : DifferentiableAt Real B s := by
    exact DifferentiableAt.fun_sum fun K _ ↦ (hc K).smul_const (b₃ K)
  have hx₀ : x₀ ∈ e.baseSet := by
    exact mem_baseSet_trivializationAt E (TangentSpace I : M → Type _) x₀
  have hbase : ∀ᶠ r in 𝓝 s, alpha r ∈ e.baseSet :=
    halpha.continuousAt (e.open_baseSet.mem_nhds hx₀)
  have hframe : ∀ (r : Real), alpha r ∈ e.baseSet → ∀ i,
      e.symmL Real (alpha r) (b i) = frame i (alpha r) := by
    intro r hr i
    change e.symmL Real (alpha r) (b i) = e.localFrame b i (alpha r)
    simp [Bundle.Trivialization.localFrame, hr, Bundle.Trivialization.basisAt]
  have hc_repr : ∀ (r : Real), alpha r ∈ e.baseSet → ∀ K,
      c K r = b₃.repr (Cm r) K := by
    intro r hr K
    rw [continuousMultilinearMap_basis_repr]
    have hslots : (fun i ↦ e.symmL Real (alpha r) (b (K i))) =
        fun i ↦ frame (K i) (alpha r) := by
      funext i
      exact hframe r hr (K i)
    have htriv := Tensor0SSpace.trivializationAt_apply
      (𝕜 := Real) (I := I) (x₀ := x₀) (x := alpha r) 3 (C r)
        (fun i ↦ b (K i))
    rw [hslots] at htriv
    simpa only [c, Cm, tensor0SModelAt, hslots] using htriv.symm
  have hBC : B =ᶠ[𝓝 s] Cm := by
    filter_upwards [hbase] with r hr
    calc
      B r = ∑ K, b₃.repr (Cm r) K • b₃ K := by
        apply Finset.sum_congr rfl
        intro K _
        rw [← hc_repr r hr K]
      _ = Cm r := b₃.sum_repr (Cm r)
  simpa only [x₀, q, C, Cm] using hB.congr_of_eventuallyEq hBC.symm

omit [SigmaCompactSpace M] in
theorem connBack_along_sq
    {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S) (T : Real)
    (alpha : Real → M)
    (A Y W : ∀ r, TangentSpace I (alpha r)) (s : Real)
    (ht : T - s ^ 2 ∈ D.regular)
    (halpha : MDifferentiableAt 𝓘(Real, Real) I alpha s)
    (hA : DifferentiableAt Real (chartRepAt (I := I) alpha A s) s)
    (hY : DifferentiableAt Real (chartRepAt (I := I) alpha Y s) s)
    (hW : DifferentiableAt Real (chartRepAt (I := I) alpha W s) s) :
    HasDerivAt
      (fun r : Real ↦
        (S.base.metric (T - s ^ 2)).inner (alpha r)
          (CovariantDerivative.difference
            (metricCov (I := I) (S.base.metric (T - r ^ 2)))
            (metricCov (I := I) (S.base.metric (T - s ^ 2)))
            (alpha r) (Y r) (A r))
          (W r))
      ((2 * s) *
        (let N := totalNabla0SFun (𝕜 := Real) (I := I)
            2 (S.base.connection (T - s ^ 2))
              (S.ricci (T - s ^ 2)) (alpha s)
         N (vec3 (A s) (Y s) (W s)) +
         N (vec3 (Y s) (A s) (W s)) -
         N (vec3 (W s) (A s) (Y s))))
      s := by
  classical
  let : CompleteSpace E := FiniteDimensional.complete Real E
  let : NormedAddCommGroup
      (ContinuousMultilinearMap Real (fun _ : Fin 3 => E) Real) :=
    ContinuousMultilinearMap.normedAddCommGroup
  let : NormedSpace Real
      (ContinuousMultilinearMap Real (fun _ : Fin 3 => E) Real) :=
    ContinuousMultilinearMap.normedSpace
  let x₀ := alpha s
  let q := S.base.metric (T - s ^ 2)
  let e := trivializationAt E (TangentSpace I : M → Type _) x₀
  let b := Module.finBasis Real E
  let b₃ := continuousMultilinearMapBasis (𝕜 := Real) (F := E) b 3
  let frame := coordinateFrameAt (I := I) x₀
  let C : (r : Real) → Tensor0SSpace 3 I (alpha r) := fun r ↦
    lowerBilin (I := I) (metricTensorField (I := I) q (alpha r))
      (CovariantDerivative.difference
        (metricCov (I := I) (S.base.metric (T - r ^ 2)))
        (metricCov (I := I) q) (alpha r))
  let Cm : Real → Tensor0SModel 3 Real E := fun r ↦
    tensor0SModelAt (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      3 x₀ (alpha r) (C r)
  let c : (Fin 3 → CoordinateIdx (𝕜 := Real) E) → Real → Real :=
    fun K r ↦ C r (fun i ↦ frame (K i) (alpha r))
  let B : Real → Tensor0SModel 3 Real E := fun r ↦
    ∑ K, c K r • b₃ K
  let N : Tensor0SSpace 3 I x₀ :=
    totalNabla0SFun (𝕜 := Real) (I := I)
      2 (S.base.connection (T - s ^ 2)) (S.ricci (T - s ^ 2)) x₀
  let R : Tensor0SSpace 3 I x₀ := -hamiltonConnectionDifferenceCombination (I := I) N
  let B' : Tensor0SModel 3 Real E :=
    ∑ K, ((2 * s) * R (fun i ↦ frame (K i) x₀)) • b₃ K
  have hR : ∀ v : Fin 3 → TangentSpace I x₀,
      R v = N (vec3 (v 0) (v 1) (v 2)) +
        N (vec3 (v 1) (v 0) (v 2)) -
        N (vec3 (v 2) (v 0) (v 1)) := by
    intro v
    have hv : v = vec3 (v 0) (v 1) (v 2) := by
      funext a
      fin_cases a <;> rfl
    rw [hv]
    have hham : hamiltonConnectionDifferenceCombination (I := I) N
        (vec3 (v 0) (v 1) (v 2)) =
          -N (vec3 (v 0) (v 1) (v 2)) -
            N (vec3 (v 1) (v 0) (v 2)) +
            N (vec3 (v 2) (v 0) (v 1)) := by
      change Tensor0SSpace.eval (hamiltonConnectionDifferenceCombination (I := I) N)
        (vec3 (v 0) (v 1) (v 2)) = _
      unfold hamiltonConnectionDifferenceCombination
      simp only [Tensor0SSpace.eval_add, Tensor0SSpace.eval_smul,
        reindexCovariantThreeTensor_apply, smul_eq_mul]
      have hswap :
          (fun a : Fin 3 ↦
            vec3 (v 0) (v 1) (v 2) (Equiv.swap (0 : Fin 3) 1 a)) =
            vec3 (v 1) (v 0) (v 2) := by
        funext a
        fin_cases a <;> rfl
      rw [hswap]
      ring_nf
      congr 1
      apply congrArg N
      funext a
      fin_cases a <;> rfl
    simp only [R, Tensor0SSpace.neg_apply, hham]
    simp [vec3]
    ring
  have hc : ∀ K, HasDerivAt (c K)
      ((2 * s) * R (fun i ↦ frame (K i) x₀)) s := by
    intro K
    have h := connBack_frame_sq (I := I) S hS T alpha s ht halpha K
    apply h.congr_deriv
    rw [hR]
  have hB : HasDerivAt B B' s := by
    exact HasDerivAt.fun_sum fun K _ ↦ (hc K).smul_const (b₃ K)
  have hc0 : ∀ K, c K s = 0 := by
    intro K
    simp only [c, C, q]
    have hself := connectionDifferenceLowAt_self (I := I) q (alpha s)
    rw [connectionDifferenceLow_eq_lower] at hself
    rw [hself]
    rfl
  have hB0 : B s = 0 := by
    simp only [B, hc0, zero_smul, Finset.sum_const_zero]
  have hx₀ : x₀ ∈ e.baseSet := by
    exact mem_baseSet_trivializationAt E (TangentSpace I : M → Type _) x₀
  have hbase : ∀ᶠ r in 𝓝 s, alpha r ∈ e.baseSet :=
    halpha.continuousAt (e.open_baseSet.mem_nhds hx₀)
  have hframe : ∀ (r : Real), alpha r ∈ e.baseSet → ∀ i,
      e.symmL Real (alpha r) (b i) = frame i (alpha r) := by
    intro r hr i
    change e.symmL Real (alpha r) (b i) = e.localFrame b i (alpha r)
    simp [Bundle.Trivialization.localFrame, hr, Bundle.Trivialization.basisAt]
  have hc_repr : ∀ (r : Real), alpha r ∈ e.baseSet → ∀ K,
      c K r = b₃.repr (Cm r) K := by
    intro r hr K
    rw [continuousMultilinearMap_basis_repr]
    have hslots : (fun i ↦ e.symmL Real (alpha r) (b (K i))) =
        fun i ↦ frame (K i) (alpha r) := by
      funext i
      exact hframe r hr (K i)
    have htriv := Tensor0SSpace.trivializationAt_apply
      (𝕜 := Real) (I := I) (x₀ := x₀) (x := alpha r) 3 (C r)
        (fun i ↦ b (K i))
    rw [hslots] at htriv
    simpa only [c, Cm, tensor0SModelAt, hslots] using htriv.symm
  have hBC : ∀ᶠ r in 𝓝 s, B r = Cm r := by
    filter_upwards [hbase] with r hr
    calc
      B r = ∑ K, b₃.repr (Cm r) K • b₃ K := by
        apply Finset.sum_congr rfl
        intro K _
        rw [← hc_repr r hr K]
      _ = Cm r := b₃.sum_repr (Cm r)
  let V : Fin 3 → Real → E := fun i r ↦
    if i = 0 then chartRepAt (I := I) alpha A s r
    else if i = 1 then chartRepAt (I := I) alpha Y s r
    else chartRepAt (I := I) alpha W s r
  have hV : ∀ i, HasDerivAt (V i) (deriv (V i) s) s := by
    intro i
    fin_cases i
    · change HasDerivAt (chartRepAt (I := I) alpha A s)
        (deriv (chartRepAt (I := I) alpha A s) s) s
      exact hA.hasDerivAt
    · change HasDerivAt (chartRepAt (I := I) alpha Y s)
        (deriv (chartRepAt (I := I) alpha Y s) s) s
      exact hY.hasDerivAt
    · change HasDerivAt (chartRepAt (I := I) alpha W s)
        (deriv (chartRepAt (I := I) alpha W s) s) s
      exact hW.hasDerivAt
  have hmove := cml_deriv_zero hB hV hB0
  have heval : (fun r ↦ B r (fun i ↦ V i r)) =ᶠ[𝓝 s]
      fun r ↦ q.inner (alpha r)
        (CovariantDerivative.difference
          (metricCov (I := I) (S.base.metric (T - r ^ 2)))
          (metricCov (I := I) q) (alpha r) (Y r) (A r))
        (W r) := by
    filter_upwards [hbase, hBC] with r hr hBr
    rw [hBr]
    have hslot : ∀ i,
        e.symmL Real (alpha r) (V i r) =
          if i = 0 then A r else if i = 1 then Y r else W r := by
      intro i
      fin_cases i
      · change e.symmL Real (alpha r)
          (chartRepAt (I := I) alpha A s r) = A r
        simpa only [chartRepAt_apply, e, x₀] using
          e.symmL_continuousLinearMapAt (R := Real) hr (A r)
      · change e.symmL Real (alpha r)
          (chartRepAt (I := I) alpha Y s r) = Y r
        simpa only [chartRepAt_apply, e, x₀] using
          e.symmL_continuousLinearMapAt (R := Real) hr (Y r)
      · change e.symmL Real (alpha r)
          (chartRepAt (I := I) alpha W s r) = W r
        simpa only [chartRepAt_apply, e, x₀] using
          e.symmL_continuousLinearMapAt (R := Real) hr (W r)
    have htriv := Tensor0SSpace.trivializationAt_apply
      (𝕜 := Real) (I := I) (x₀ := x₀) (x := alpha r) 3 (C r)
        (fun i ↦ V i r)
    calc
      Cm r (fun i ↦ V i r) =
          C r (fun i ↦ e.symmL Real (alpha r) (V i r)) := by
        simpa only [Cm, tensor0SModelAt] using htriv
      _ = q.inner (alpha r)
          (CovariantDerivative.difference
            (metricCov (I := I) (S.base.metric (T - r ^ 2)))
            (metricCov (I := I) q) (alpha r) (Y r) (A r))
          (W r) := by
        have hslots : (fun i ↦ e.symmL Real (alpha r) (V i r)) =
            vec3 (A r) (Y r) (W r) := by
          funext i
          fin_cases i <;> simp only [vec3, hslot, Fin.zero_eta, Fin.mk_one,
            ↓reduceIte]
        rw [hslots]
        rfl
  have hB' : B' (fun i ↦ V i s) =
      (2 * s) *
        (N (vec3 (A s) (Y s) (W s)) +
          N (vec3 (Y s) (A s) (W s)) -
          N (vec3 (W s) (A s) (Y s))) := by
    let Rc := tensor0SSpaceFiberContinuousLinearEquiv (I := I) 3 x₀ R
    have hsum := b₃.sum_repr
      ((Rc.compContinuousLinearMap fun _ ↦ e.symmL Real x₀) :
        Tensor0SModel 3 Real E)
    have hrepr : ∀ K,
        b₃.repr
            ((Rc.compContinuousLinearMap fun _ ↦ e.symmL Real x₀) :
              Tensor0SModel 3 Real E) K =
          R (fun i ↦ frame (K i) x₀) := by
      intro K
      rw [continuousMultilinearMap_basis_repr]
      simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply, Rc,
        tensor0SSpaceFiberContinuousLinearEquiv_apply_apply]
      congr 1
      funext i
      exact hframe s (by simpa only [x₀] using hx₀) (K i)
    have hB'eq : B' =
        (2 * s) •
          ((Rc.compContinuousLinearMap fun _ ↦ e.symmL Real x₀) :
            Tensor0SModel 3 Real E) := by
      change (∑ K, ((2 * s) * R (fun i ↦ frame (K i) x₀)) • b₃ K) = _
      apply ContinuousMultilinearMap.ext
      intro z
      simp only [sum_apply,
        smul_apply, smul_eq_mul]
      have heval := congrArg (fun L : Tensor0SModel 3 Real E ↦ L z) hsum
      simp only [sum_apply,
        smul_apply, smul_eq_mul] at heval
      rw [← heval, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro K _
      rw [hrepr]
      ring
    rw [hB'eq]
    simp only [smul_apply, smul_eq_mul,
      ContinuousMultilinearMap.compContinuousLinearMap_apply, Rc,
      tensor0SSpaceFiberContinuousLinearEquiv_apply_apply]
    have hslot0 : ∀ i,
        e.symmL Real x₀ (V i s) =
          if i = 0 then A s else if i = 1 then Y s else W s := by
      intro i
      fin_cases i
      · change e.symmL Real x₀ (chartRepAt (I := I) alpha A s s) = A s
        simpa only [e, x₀] using symmL_chartRepAt_self (I := I) alpha A s
      · change e.symmL Real x₀ (chartRepAt (I := I) alpha Y s s) = Y s
        simpa only [e, x₀] using symmL_chartRepAt_self (I := I) alpha Y s
      · change e.symmL Real x₀ (chartRepAt (I := I) alpha W s s) = W s
        simpa only [e, x₀] using symmL_chartRepAt_self (I := I) alpha W s
    have hslots : (fun i ↦ e.symmL Real x₀ (V i s)) =
        vec3 (A s) (Y s) (W s) := by
      funext i
      fin_cases i <;> simp only [vec3, hslot0, Fin.zero_eta, Fin.mk_one,
        ↓reduceIte]
    rw [hslots]
    congr 1
    exact hR (vec3 (A s) (Y s) (W s))
  apply (hmove.congr_of_eventuallyEq heval.symm).congr_deriv
  simpa only [q, N, x₀] using hB'

omit [SigmaCompactSpace M] in
theorem connBack_vec_sq
    {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S) (T : Real)
    (alpha : Real → M)
    (A Y : ∀ r, TangentSpace I (alpha r)) (s : Real)
    (ht : T - s ^ 2 ∈ D.regular)
    (halpha : MDifferentiableAt 𝓘(Real, Real) I alpha s)
    (hA : DifferentiableAt Real (chartRepAt (I := I) alpha A s) s)
    (hY : DifferentiableAt Real (chartRepAt (I := I) alpha Y s) s) :
    DifferentiableAt Real
      (chartRepAt (I := I) alpha
        (fun r ↦ CovariantDerivative.difference
          (metricCov (I := I) (S.base.metric (T - r ^ 2)))
          (metricCov (I := I) (S.base.metric (T - s ^ 2)))
          (alpha r) (Y r) (A r)) s) s := by
  classical
  let : CompleteSpace E := FiniteDimensional.complete Real E
  let : NormedAddCommGroup
      (ContinuousMultilinearMap Real (fun _ : Fin 3 => E) Real) :=
    ContinuousMultilinearMap.normedAddCommGroup
  let : NormedSpace Real
      (ContinuousMultilinearMap Real (fun _ : Fin 3 => E) Real) :=
    ContinuousMultilinearMap.normedSpace
  let x₀ := alpha s
  let q := S.base.metric (T - s ^ 2)
  let C : ∀ r, TangentSpace I (alpha r) := fun r ↦
    CovariantDerivative.difference
      (metricCov (I := I) (S.base.metric (T - r ^ 2)))
      (metricCov (I := I) q) (alpha r) (Y r) (A r)
  let Cm : Real → Tensor0SModel 3 Real E := fun r ↦
    tensor0SModelAt (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      3 x₀ (alpha r)
      (lowerBilin (I := I) (metricTensorField (I := I) q (alpha r))
        (CovariantDerivative.difference
          (metricCov (I := I) (S.base.metric (T - r ^ 2)))
          (metricCov (I := I) q) (alpha r)))
  have hCm : DifferentiableAt Real Cm s := by
    simpa only [Cm, x₀, q] using connBack_low_sq_diff (I := I) S hS T alpha s ht halpha
  have hCm0 : Cm s = 0 := by
    simp only [Cm, x₀, q]
    have hself := connectionDifferenceLowAt_self (I := I) q (alpha s)
    rw [connectionDifferenceLow_eq_lower] at hself
    rw [hself]
    rfl
  let X : Real → E := chartRepAt (I := I) alpha A s
  let Z : Real → E := chartRepAt (I := I) alpha Y s
  let b := chartModelBasis E
  let v3 : E → E → E → Fin 3 → E := fun u v w i ↦
    if i = 0 then u else if i = 1 then v else w
  let f : Fin (Module.finrank Real E) → Real → Real := fun j r ↦
    Cm r (v3 (X r) (Z r) (b j))
  have hf : ∀ j, DifferentiableAt Real (f j) s := by
    intro j
    let V : Fin 3 → Real → E := fun i r ↦
      if i = 0 then X r else if i = 1 then Z r else b j
    have hV : ∀ i, HasDerivAt (V i) (deriv (V i) s) s := by
      intro i
      fin_cases i
      · change HasDerivAt X (deriv X s) s
        exact hA.hasDerivAt
      · change HasDerivAt Z (deriv Z s) s
        exact hY.hasDerivAt
      · change HasDerivAt (fun _ : Real ↦ b j) (deriv (fun _ : Real ↦ b j) s) s
        simpa using hasDerivAt_const s (b j)
    have hcomp := cml_deriv_zero (A' := deriv Cm s) hCm.hasDerivAt hV hCm0
    have hEq : (fun r ↦ Cm r (fun i ↦ V i r)) = f j := by
      funext r
      simp [f, V, X, Z, b, v3]
    rw [← hEq]
    exact hcomp.differentiableAt
  have hx₀ : x₀ ∈ (trivializationAt E (TangentSpace I : M → Type _) x₀).baseSet :=
    mem_baseSet_trivializationAt E (TangentSpace I : M → Type _) x₀
  have hbase : ∀ᶠ r in 𝓝 s,
      alpha r ∈ (trivializationAt E (TangentSpace I : M → Type _) x₀).baseSet :=
    halpha.continuousAt
      ((trivializationAt E (TangentSpace I : M → Type _) x₀).open_baseSet.mem_nhds hx₀)
  have hinv : ∀ i j : Fin (Module.finrank Real E),
      DifferentiableAt Real
        (fun r ↦ chartInvGramMatrix (I := I) q x₀ (alpha r) i j) s := by
    intro i j
    have hreg := (chartInvGramMatrix_entry_contMDiffOn (I := I) q x₀ i j).contMDiffAt
      ((trivializationAt E (TangentSpace I : M → Type _) x₀).open_baseSet.mem_nhds hx₀)
    exact mdifferentiableAt_iff_differentiableAt.mp
      ((hreg.mdifferentiableAt (by simp)).comp s halpha)
  let G : Real → E := fun r ↦
    ∑ i : Fin (Module.finrank Real E),
      (∑ j : Fin (Module.finrank Real E),
        chartInvGramMatrix (I := I) q x₀ (alpha r) i j * f j r) • b i
  have hG : DifferentiableAt Real G s := by
    refine DifferentiableAt.fun_sum fun i _ ↦ ?_
    refine (DifferentiableAt.fun_sum fun j _ ↦ ?_).smul_const (b i)
    exact (hinv i j).mul (hf j)
  have hCeq : C =ᶠ[𝓝 s] fun r ↦
      (trivializationAt E (TangentSpace I : M → Type _) x₀).symmL Real
        (alpha r) (G r) := by
    filter_upwards [hbase] with r hr
    rw [← (trivializationAt E (TangentSpace I : M → Type _) x₀).symmL_continuousLinearMapAt
      (R := Real) hr (C r)]
    congr 1
    let cv : ∀ x : M, TangentSpace I x →ₗ[Real] Real := fun x ↦
      if h : x = alpha r then
        h ▸ (q.inner (alpha r) (C r)).toLinearMap
      else 0
    have hsharp : metricSharp (I := I) q (alpha r) (cv (alpha r)) = C r := by
      apply metricFlatLinear_injective (I := I) q (alpha r)
      ext w
      simp only [metricFlatLinear_apply, inner_metricSharp]
      simp only [cv, dite_eq_left]
      rfl
    have hmodel := trivToE_metricSharp (I := I) q x₀ cv hr
    rw [← hsharp, hmodel]
    simp only [G, b]
    apply Finset.sum_congr rfl
    intro i _
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    congr 1
    have htriv := Tensor0SSpace.trivializationAt_apply
      (𝕜 := Real) (I := I) (x₀ := x₀) (x := alpha r) 3
      (lowerBilin (I := I) (metricTensorField (I := I) q (alpha r))
        (CovariantDerivative.difference
          (metricCov (I := I) (S.base.metric (T - r ^ 2)))
          (metricCov (I := I) q) (alpha r)))
        (v3 (X r) (Z r) (b j))
    change cv (alpha r) (chartBasisVecFiber (I := I) x₀ j (alpha r)) = f j r
    simp only [cv, dite_eq_left]
    change q.inner (alpha r) (C r)
      (chartBasisVecFiber (I := I) x₀ j (alpha r)) = f j r
    rw [show chartBasisVecFiber (I := I) x₀ j (alpha r) =
        (trivializationAt E (TangentSpace I : M → Type _) x₀).symmL Real
          (alpha r) (b j) by rfl]
    calc
      q.inner (alpha r) (C r)
          ((trivializationAt E (TangentSpace I : M → Type _) x₀).symmL Real
            (alpha r) (b j)) =
          (lowerBilin (I := I) (metricTensorField (I := I) q (alpha r))
            (CovariantDerivative.difference
              (metricCov (I := I) (S.base.metric (T - r ^ 2)))
              (metricCov (I := I) q) (alpha r))
            (vec3 (A r) (Y r)
              ((trivializationAt E (TangentSpace I : M → Type _) x₀).symmL Real
                (alpha r) (b j)))) := by rfl
      _ = Cm r (v3 (X r) (Z r) (b j)) := by
        let e := trivializationAt E (TangentSpace I : M → Type _) x₀
        have hslots : (fun i ↦
            e.symmL Real (alpha r) (v3 (X r) (Z r) (b j) i)) =
            vec3 (A r) (Y r)
              (e.symmL Real (alpha r) (b j)) := by
          funext i
          fin_cases i
          · simpa [e, X, v3, vec3, chartRepAt_apply] using
              e.symmL_continuousLinearMapAt (R := Real) hr (A r)
          · simpa [e, Z, v3, vec3, chartRepAt_apply] using
              e.symmL_continuousLinearMapAt (R := Real) hr (Y r)
          · simp [v3, vec3]
        rw [hslots] at htriv
        simpa only [Cm, tensor0SModelAt] using htriv.symm
      _ = f j r := rfl
  have hGrep : (fun r ↦ chartRepAt (I := I) alpha C s r) =ᶠ[𝓝 s] G := by
    filter_upwards [hbase, hCeq] with r hrbase hr
    change trivToE (I := I) x₀ (alpha r) (C r) = G r
    rw [hr]
    exact (trivializationAt E (TangentSpace I : M → Type _) x₀).continuousLinearMapAt_symmL
      (R := Real) hrbase (G r)
  simpa only [C, q] using hG.congr_of_eventuallyEq hGrep

end DifferentialGeometry.PDE.RicciFlow
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Evolution/Ricci/Transport/BackwardConnection.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Jacobi/Regularized.lean ======
section


set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman

section normedSpaceCompatibility

attribute [-instance] InnerProductSpace.toNormedSpace

open Bundle Filter Set
open scoped Manifold ContDiff Topology

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Riemannian.AlongCurve
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Riemannian.Variation
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.TensorLieDeriv

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
  [InnerProductSpace Real E] [FiniteDimensional Real E]
  [NeZero (Module.finrank Real E)]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
variable {D : RealTimeInterval}

noncomputable def lRegularizedJacobiPair
    (S : SolutionOn (I := I) (M := M) D) (T : Real)
    (alpha : Real → M) (Y : ∀ s, TangentSpace I (alpha s))
    (s : Real) (W : TangentSpace I (alpha s)) : Real :=
  let t := T - s ^ 2
  let g := S.base.metric t
  let cov := S.base.connection t
  let A := lVelocity (I := I) alpha s
  let DY := covDerivAlong (I := I) g alpha Y s
  let D2Y := covDerivAlong (I := I) g alpha
    (fun r => covDerivAlong (I := I) g alpha Y r) s
  g.inner (alpha s) W D2Y +
      S.base.rm04 t (alpha s) (vec4 (Y s) A A W) -
    2 * s ^ 2 *
      hessianSec (I := I) cov (metricCov_smooth (I := I) g)
        (S.scalar t) (scalarSmoothOfSolution (I := I) S t) (alpha s)
        (vec2 (Y s) W) +
    4 * s * totalNabla0SFun (𝕜 := Real) (I := I)
      2 cov (S.ricci t) (alpha s) (vec3 (Y s) A W) +
    4 * s * S.ricciAt t (alpha s) (vec2 DY W)

omit [InnerProductSpace Real E] [NeZero (Module.finrank Real E)]
  [SigmaCompactSpace M] in
private theorem lRegularized_curv_pair
    (S : SolutionOn (I := I) (M := M) D) (T s : Real) (x : M)
    (Y A W : TangentSpace I x) :
    (S.base.metric (T - s ^ 2)).inner x W
        (riemannOp (LeviCivita (I := I) (S.base.metric (T - s ^ 2))) x Y A A) =
      S.base.rm04 (T - s ^ 2) x (vec4 Y A A W) := by
  let g := S.base.metric (T - s ^ 2)
  have hcov :=
    leviCivita_contMDiffCovariantDerivativeLocally (I := I) g
  symm
  change metricRm04 (I := I) (M := M) g x (vec4 Y A A W) = _
  rw [metricRm04_apply,
    metricRm04At_eq_riemannCurvature04At,
    CovariantDerivative.riemannCurvature04At_apply_const,
    connectionRiemannCurvatureField_tangentConst_eq_riemannOp
      (cov := LeviCivita (I := I) g) (hcov := hcov)]

omit [InnerProductSpace Real E] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
private theorem lRegularized_accel_var
    (g : SmoothRiemannianMetric I M) (f : Real → Real → M)
    (hf : IsSmoothVariation (I := I) f) (s : Real) :
    covFstSnd (I := I) g f
        (varSnd (I := I) f) 0 s =
      covSnd2 (I := I) g f
          (varFst (I := I) f) 0 s +
        riemannOp (LeviCivita (I := I) g) (f 0 s)
          (varFst (I := I) f 0 s)
          (varSnd (I := I) f 0 s)
          (varSnd (I := I) f 0 s) := by
  have hV : ContMDiffAt
      ((modelWithCornersSelf Real Real).prod
        (modelWithCornersSelf Real Real))
      (I.prod 𝓘(Real, E)) 2
      (fun q : Real × Real ↦
        (TotalSpace.mk' E (E := (TangentSpace I : M → Type _))
          (f q.1 q.2) (varSnd (I := I) f q.1 q.2) :
            TangentBundle I M)) (0, s) := by
    simpa only [varSnd] using
      (velocity_totalSpace_contMDiff (I := I) (M := M) f hf).contMDiffAt.of_le
        (by norm_num)
  have hraw := cov_commute_at (I := I) g f
    (varSnd (I := I) f) 0 s hV
  change
    covFstSnd (I := I) g f (varSnd (I := I) f) 0 s -
        covSndFst (I := I) g f (varSnd (I := I) f) 0 s =
      riemannOp (LeviCivita (I := I) g) (f 0 s)
        (varFst (I := I) f 0 s) (varSnd (I := I) f 0 s)
        (varSnd (I := I) f 0 s) at hraw
  have hswap :
      (fun r : Real ↦ covFst (I := I) g f
        (varSnd (I := I) f) 0 r) =
        fun r : Real ↦ covSnd (I := I) g f
          (varFst (I := I) f) 0 r := by
    funext r
    simpa only [covFst, covSnd, varFst, varSnd] using
        commute_ds_dt_intrinsic (I := I) g f hf r
  have hsnd :
      covSndFst (I := I) g f
          (varSnd (I := I) f) 0 s =
        covSnd2 (I := I) g f
          (varFst (I := I) f) 0 s := by
    change
      covDerivAlong (I := I) g (fun r : Real ↦ f 0 r)
          (fun r : Real ↦ covFst (I := I) g f
            (varSnd (I := I) f) 0 r) s =
        covDerivAlong (I := I) g (fun r : Real ↦ f 0 r)
          (fun r : Real ↦ covSnd (I := I) g f
            (varFst (I := I) f) 0 r) s
    rw [hswap]
  rw [hsnd] at hraw
  linear_combination (norm := module) hraw

omit [InnerProductSpace Real E] [T2Space M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem lRegularizedVar_regularity
    (S : SolutionOn (I := I) (M := M) D) (T s : Real)
    (f : Real → Real → M) (hf : IsSmoothVariation (I := I) f) :
    MDifferentiableAt 𝓘(Real, Real) I (fun r : Real ↦ f 0 r) s ∧
      DifferentiableAt Real
        (chartRepAt (I := I) (fun r : Real ↦ f 0 r)
          (fun r : Real ↦ lVelocity (I := I) (fun u : Real ↦ f u r) 0) s) s ∧
      DifferentiableAt Real
        (chartRepAt (I := I) (fun r : Real ↦ f 0 r)
          (fun r : Real ↦ covDerivAlong (I := I)
            (S.base.metric (T - s ^ 2)) (fun w : Real ↦ f 0 w)
            (fun w : Real ↦ lVelocity (I := I) (fun u : Real ↦ f u w) 0) r) s) s := by
  have hcentral : MDifferentiableAt 𝓘(Real, Real) I
      (fun r : Real ↦ f 0 r) s := by
    have hincl : ContMDiff 𝓘(Real, Real)
        (𝓘(Real, Real).prod 𝓘(Real, Real)) (8 : Nat)
        (fun r : Real ↦ ((0 : Real), r)) :=
      contMDiff_const.prodMk contMDiff_id
    exact ((hf : ContMDiff _ _ _ _).comp hincl).mdifferentiableAt
      (by norm_num)
  have hYdiff : DifferentiableAt Real
      (chartRepAt (I := I) (fun r : Real ↦ f 0 r)
        (fun r : Real ↦ lVelocity (I := I) (fun u : Real ↦ f u r) 0) s) s := by
    simpa only [lVelocity, varFst] using
      variationField_chartRep_differentiableAt (I := I) f hf s
  have hswap : IsSmoothVariation (I := I)
      (fun a b : Real ↦ f b a) := by
    exact (hf : ContMDiff _ _ _ _).comp
      (contMDiff_snd.prodMk contMDiff_fst)
  have hVfstAll : ContMDiff
      (𝓘(Real, Real).prod 𝓘(Real, Real)) (I.prod 𝓘(Real, E)) (7 : Nat)
      (fun q : Real × Real ↦
        (TotalSpace.mk' E (E := (TangentSpace I : M → Type _))
          (f q.1 q.2) (varFst (I := I) f q.1 q.2) : TangentBundle I M)) := by
    have hbase := velocity_totalSpace_contMDiff
      (I := I) (M := M) (fun a b : Real ↦ f b a) hswap
    have hcomp := hbase.comp
      (contMDiff_snd.prodMk contMDiff_fst :
        ContMDiff (𝓘(Real, Real).prod 𝓘(Real, Real))
          (𝓘(Real, Real).prod 𝓘(Real, Real)) (7 : Nat)
          (fun q : Real × Real ↦ (q.2, q.1)))
    simpa only [Function.comp_def, varFst] using hcomp
  have hVfst : ContMDiffAt
      (𝓘(Real, Real).prod 𝓘(Real, Real)) (I.prod 𝓘(Real, E)) 2
      (fun q : Real × Real ↦
        (TotalSpace.mk' E (E := (TangentSpace I : M → Type _))
          (f q.1 q.2) (varFst (I := I) f q.1 q.2) : TangentBundle I M))
      (0, s) := hVfstAll.contMDiffAt.of_le (by norm_num)
  have hDYdiff : DifferentiableAt Real
      (chartRepAt (I := I) (fun r : Real ↦ f 0 r)
        (fun r : Real ↦ covDerivAlong (I := I)
          (S.base.metric (T - s ^ 2)) (fun w : Real ↦ f 0 w)
          (fun w : Real ↦ lVelocity (I := I) (fun u : Real ↦ f u w) 0) r) s) s := by
    simpa only [lVelocity, varFst] using
      cov_snd_diff_at (I := I) (S.base.metric (T - s ^ 2)) f
        (varFst (I := I) f) 0 s hVfst
  exact ⟨hcentral, hYdiff, hDYdiff⟩

omit [InnerProductSpace Real E] [NeZero (Module.finrank Real E)]
  [SigmaCompactSpace M] in
private theorem lRegularized_du_deriv
    (S : SolutionOn (I := I) (M := M) D) (T s : Real)
    (beta : Real → M) (W : ∀ u, TangentSpace I (beta u))
    (hbeta : MDifferentiableAt 𝓘(Real, Real) I beta 0)
    (hW : DifferentiableAt Real (chartRepAt (I := I) beta W 0) 0) :
    HasDerivAt
      (fun u : Real ↦
        duSec (I := I) (S.scalar (T - s ^ 2))
          (scalarSmoothOfSolution (I := I) S (T - s ^ 2)) (beta u)
          (fun _ : Fin 1 ↦ W u))
      (hessianSec (I := I)
          (LeviCivita (I := I) (S.base.metric (T - s ^ 2)))
          (leviCivita_contMDiffCovariantDerivativeLocally
            (I := I) (S.base.metric (T - s ^ 2)))
          (S.scalar (T - s ^ 2))
          (scalarSmoothOfSolution (I := I) S (T - s ^ 2)) (beta 0)
          (vec2 (lVelocity (I := I) beta 0) (W 0)) +
        duSec (I := I) (S.scalar (T - s ^ 2))
          (scalarSmoothOfSolution (I := I) S (T - s ^ 2)) (beta 0)
          (fun _ : Fin 1 ↦ covDerivAlong (I := I)
            (S.base.metric (T - s ^ 2)) beta W 0)) 0 := by
  have h := tensor_eval_deriv (I := I)
    (S.base.metric (T - s ^ 2))
    (duSec (I := I) (S.scalar (T - s ^ 2))
      (scalarSmoothOfSolution (I := I) S (T - s ^ 2)))
    beta (fun _ : Fin 1 ↦ W) 0 hbeta (fun _ ↦ hW)
  convert h using 1
  rw [← hessianSec_apply (cov :=
    LeviCivita (I := I) (S.base.metric (T - s ^ 2))) (hcov :=
      leviCivita_contMDiffCovariantDerivativeLocally
        (I := I) (S.base.metric (T - s ^ 2)))]
  congr 1
  · apply congrArg
    funext q
    fin_cases q <;> rfl
  · rw [Fin.sum_univ_one]
    congr 1
    funext q
    fin_cases q
    simp [Function.update]

omit [InnerProductSpace Real E] [NeZero (Module.finrank Real E)]
  [SigmaCompactSpace M] in
private theorem lRegularized_ricci_deriv
    (S : SolutionOn (I := I) (M := M) D) (T s : Real)
    (beta : Real → M)
    (A W : ∀ u, TangentSpace I (beta u))
    (hbeta : MDifferentiableAt 𝓘(Real, Real) I beta 0)
    (hA : DifferentiableAt Real (chartRepAt (I := I) beta A 0) 0)
    (hW : DifferentiableAt Real (chartRepAt (I := I) beta W 0) 0) :
    HasDerivAt
      (fun u : Real ↦ S.ricci (T - s ^ 2) (beta u) (vec2 (A u) (W u)))
      (totalNabla0SFun (𝕜 := Real) (I := I) 2
          (S.base.connection (T - s ^ 2)) (S.ricci (T - s ^ 2)) (beta 0)
          (vec3 (lVelocity (I := I) beta 0) (A 0) (W 0)) +
        (S.ricci (T - s ^ 2) (beta 0)
            (vec2 (covDerivAlong (I := I) (S.base.metric (T - s ^ 2))
              beta A 0) (W 0)) +
          S.ricci (T - s ^ 2) (beta 0)
            (vec2 (A 0) (covDerivAlong (I := I)
              (S.base.metric (T - s ^ 2)) beta W 0)))) 0 := by
  let slots : Fin 2 → (u : Real) → TangentSpace I (beta u) :=
    fun q u ↦ vec2 (A u) (W u) q
  have hslot0 : slots 0 = A := by
    funext u
    rfl
  have hslot1 : slots 1 = W := by
    funext u
    rfl
  let DA := covDerivAlong (I := I) (S.base.metric (T - s ^ 2)) beta A 0
  let DW := covDerivAlong (I := I) (S.base.metric (T - s ^ 2)) beta W 0
  have hupdate0 :
      Function.update (fun b ↦ slots b 0) 0
          (covDerivAlong (I := I) (S.base.metric (T - s ^ 2)) beta
            (slots 0) 0) =
        vec2 DA (W 0) := by
    rw [hslot0]
    change Function.update (fun b ↦ slots b 0) 0 DA = vec2 DA (W 0)
    funext q
    fin_cases q <;> rfl
  have hupdate1 :
      Function.update (fun b ↦ slots b 0) 1
          (covDerivAlong (I := I) (S.base.metric (T - s ^ 2)) beta
            (slots 1) 0) =
        vec2 (A 0) DW := by
    rw [hslot1]
    change Function.update (fun b ↦ slots b 0) 1 DW = vec2 (A 0) DW
    funext q
    fin_cases q <;> rfl
  have h := tensor_eval_deriv (I := I)
    (S.base.metric (T - s ^ 2)) (S.ricci (T - s ^ 2))
    beta slots 0 hbeta (fun q ↦ by
      fin_cases q
      · change DifferentiableAt Real (chartRepAt (I := I) beta (slots 0) 0) 0
        rw [hslot0]
        exact hA
      · change DifferentiableAt Real (chartRepAt (I := I) beta (slots 1) 0) 0
        rw [hslot1]
        exact hW)
  convert h using 1
  congr 1
  · apply congrArg
    funext q
    fin_cases q <;> rfl
  · rw [Fin.sum_univ_two, hupdate0, hupdate1]

omit [InnerProductSpace Real E] [FiniteDimensional Real E]
  [NeZero (Module.finrank Real E)]
  [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private theorem lRegularized_test_field
    (beta : Real → M) (s : Real) (hbeta : ContinuousAt beta s)
    (W0 : TangentSpace I (beta s)) :
    ∃ W : (u : Real) → TangentSpace I (beta u),
      W s = W0 ∧
        DifferentiableAt Real (chartRepAt (I := I) beta W s) s := by
  let x : M := beta s
  let e := trivializationAt E (TangentSpace I : M → Type _) x
  let w : E := e.continuousLinearMapAt Real x W0
  let W : (u : Real) → TangentSpace I (beta u) :=
    fun u ↦ tangentConstInChart (I := I) x w (beta u)
  have hxbase : x ∈ e.baseSet :=
    FiberBundle.mem_baseSet_trivializationAt E
      (TangentSpace I : M → Type _) x
  have hWzero : W s = W0 := by
    change tangentConstInChart (I := I) x
      (e.continuousLinearMapAt Real x W0) x = W0
    exact tangentConstInChart_self_continuousLinearMapAt (I := I) x W0
  have hpre : {u : Real | beta u ∈ e.baseSet} ∈ 𝓝 s :=
    hbeta.preimage_mem_nhds
      (e.open_baseSet.mem_nhds (by simpa only [x] using hxbase))
  have hWrep : chartRepAt (I := I) beta W s =ᶠ[𝓝 s]
      fun _ : Real ↦ w := by
    filter_upwards [hpre] with u hu
    change e.continuousLinearMapAt Real (beta u)
      (e.symmL Real (beta u) w) = w
    exact e.continuousLinearMapAt_symmL (R := Real) hu w
  refine ⟨W, hWzero, ?_⟩
  exact (differentiableAt_const (c := w)).congr_of_eventuallyEq hWrep

omit [InnerProductSpace Real E] [FiniteDimensional Real E]
  [NeZero (Module.finrank Real E)] [I.Boundaryless] [T2Space M]
  [SigmaCompactSpace M] in
private theorem lRegularized_chart_diff
    (gamma : Real → M) (V : ∀ r, TangentSpace I (gamma r)) (t : Real)
    (hV : ContMDiffAt 𝓘(Real, Real) (I.prod 𝓘(Real, E)) 1
      (fun r : Real ↦
        (TotalSpace.mk' E (E := (TangentSpace I : M → Type _))
          (gamma r) (V r) : TangentBundle I M)) t) :
    DifferentiableAt Real (chartRepAt (I := I) gamma V t) t := by
  let Q : Real → TangentBundle I M := fun r ↦
    TotalSpace.mk' E (E := (TangentSpace I : M → Type _)) (gamma r) (V r)
  have hAt : ContMDiffAt 𝓘(Real, Real) (I.prod 𝓘(Real, E)) 1 Q t := by
    simpa only [Q] using hV
  rw [Bundle.contMDiffAt_totalSpace] at hAt
  have hbase := hAt.1
  have hfiber := hAt.2
  have hmem :
      gamma t ∈ (trivializationAt E (TangentSpace I) (gamma t)).baseSet :=
    FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (gamma t)
  have hpre :
      gamma ⁻¹' (trivializationAt E (TangentSpace I) (gamma t)).baseSet ∈
        𝓝 t :=
    hbase.continuousAt.preimage_mem_nhds
      ((trivializationAt E (TangentSpace I) (gamma t)).open_baseSet.mem_nhds hmem)
  have heq :
      (fun r : Real ↦
        ((trivializationAt E (TangentSpace I) (gamma t)) (Q r)).2) =ᶠ[𝓝 t]
      fun r : Real ↦
        (trivializationAt E (TangentSpace I) (gamma t)).continuousLinearMapAt
          Real (gamma r) (V r) := by
    filter_upwards [hpre] with r hr
    simp only [Q, TotalSpace.mk']
    rw [(trivializationAt E (TangentSpace I) (gamma t)).continuousLinearMapAt_apply
      (R := Real)]
    rw [(trivializationAt E (TangentSpace I) (gamma t)).coe_linearMapAt_of_mem hr]
  have hfiber' := hfiber.congr_of_eventuallyEq heq.symm
  have hfiberDiff : ContDiffAt Real 1
      (fun r : Real ↦
        (trivializationAt E (TangentSpace I) (gamma t)).continuousLinearMapAt
          Real (gamma r) (V r)) t := by
    rw [← contMDiffAt_iff_contDiffAt]
    exact hfiber'
  change DifferentiableAt Real
    (fun r : Real ↦
      (trivializationAt E (TangentSpace I) (gamma t)).continuousLinearMapAt
        Real (gamma r) (V r)) t
  exact hfiberDiff.differentiableAt (by norm_num)

omit [InnerProductSpace Real E] [FiniteDimensional Real E]
  [NeZero (Module.finrank Real E)] [I.Boundaryless] [T2Space M]
  [SigmaCompactSpace M] in
private theorem lRegularized_vsnd_at
    (f : Real → Real → M) (s : Real)
    (hf : ContMDiffAt (𝓘(Real, Real).prod 𝓘(Real, Real)) I 3
      (fun q : Real × Real ↦ f q.1 q.2) (0, s)) :
    ContMDiffAt (𝓘(Real, Real).prod 𝓘(Real, Real)) (I.prod 𝓘(Real, E)) 2
      (fun q : Real × Real ↦
        (TotalSpace.mk' E (E := (TangentSpace I : M → Type _))
          (f q.1 q.2) (varSnd (I := I) f q.1 q.2) : TangentBundle I M))
      (0, s) := by
  change ContMDiffAt (𝓘(Real, Real).prod 𝓘(Real, Real))
    (I.prod 𝓘(Real, E)) ((2 : Nat) : ℕ∞)
    (fun q : Real × Real ↦
      (TotalSpace.mk' E (E := (TangentSpace I : M → Type _))
        (f q.1 q.2) (varSnd (I := I) f q.1 q.2) : TangentBundle I M))
    (0, s)
  simpa only [varSnd] using
    velocity_mdiff_at (I := I) (M := M) ((2 : Nat) : ℕ∞) f (0, s) hf

omit [InnerProductSpace Real E] [FiniteDimensional Real E]
  [NeZero (Module.finrank Real E)] [I.Boundaryless] [T2Space M]
  [SigmaCompactSpace M] in
private theorem lRegularized_vfst_at
    (f : Real → Real → M) (s : Real)
    (hf : ContMDiffAt (𝓘(Real, Real).prod 𝓘(Real, Real)) I 3
      (fun q : Real × Real ↦ f q.1 q.2) (0, s)) :
    ContMDiffAt (𝓘(Real, Real).prod 𝓘(Real, Real)) (I.prod 𝓘(Real, E)) 2
      (fun q : Real × Real ↦
        (TotalSpace.mk' E (E := (TangentSpace I : M → Type _))
          (f q.1 q.2) (varFst (I := I) f q.1 q.2) : TangentBundle I M))
      (0, s) := by
  let ft : Real → Real → M := fun a u ↦ f u a
  have hswap : ContMDiffAt
      (𝓘(Real, Real).prod 𝓘(Real, Real))
      (𝓘(Real, Real).prod 𝓘(Real, Real)) 3
      (fun q : Real × Real ↦ (q.2, q.1)) (s, 0) :=
    (contMDiff_snd.prodMk contMDiff_fst).contMDiffAt
  have hft : ContMDiffAt (𝓘(Real, Real).prod 𝓘(Real, Real)) I 3
      (fun q : Real × Real ↦ ft q.1 q.2) (s, 0) := by
    simpa only [ft, Function.comp_def] using hf.comp (s, 0) hswap
  have hvel := velocity_mdiff_at (I := I) (M := M) 2 ft (s, 0) hft
  have hback : ContMDiffAt
      (𝓘(Real, Real).prod 𝓘(Real, Real))
      (𝓘(Real, Real).prod 𝓘(Real, Real)) 2
      (fun q : Real × Real ↦ (q.2, q.1)) (0, s) :=
    (contMDiff_snd.prodMk contMDiff_fst).contMDiffAt
  simpa only [Function.comp_def, ft, varFst] using
    hvel.comp (0, s) hback

omit [InnerProductSpace Real E] [NeZero (Module.finrank Real E)]
  [I.Boundaryless] [T2Space M]
  [SigmaCompactSpace M] in
private theorem lRegularized_var_comm
    (g : SmoothRiemannianMetric I M) (f : Real → Real → M) (s : Real)
    (hf : ContMDiffAt (𝓘(Real, Real).prod 𝓘(Real, Real)) I 2
      (fun q : Real × Real ↦ f q.1 q.2) (0, s)) :
    covDerivAlong (I := I) g (fun u : Real ↦ f u s)
        (fun u : Real ↦ lVelocity (I := I) (f u) s) 0 =
      covDerivAlong (I := I) g (fun r : Real ↦ f 0 r)
        (fun r : Real ↦ lVelocity (I := I) (fun u : Real ↦ f u r) 0) s := by
  let F : Real × Real → M := fun q ↦ f q.1 q.2
  have hfev : ∀ᶠ q in 𝓝 ((0 : Real), s),
      ContMDiffAt (𝓘(Real, Real).prod 𝓘(Real, Real)) I 2 F q :=
    (contMDiffAt_iff_contMDiffAt_nhds (by norm_num)).mp (by
      simpa only [F] using hf)
  have hlineU : Tendsto (fun u : Real ↦ (u, s)) (𝓝 0) (𝓝 (0, s)) :=
    (continuous_id.prodMk continuous_const).continuousAt
  have hlineR : Tendsto (fun r : Real ↦ ((0 : Real), r))
      (𝓝 s) (𝓝 (0, s)) :=
    (continuous_const.prodMk continuous_id).continuousAt
  have hslice_u : ∀ᶠ u in 𝓝 (0 : Real),
      ContMDiffAt 𝓘(Real, Real) I 2 (fun r : Real ↦ f u r) s := by
    filter_upwards [hlineU.eventually hfev] with u hu
    have hincl : ContMDiffAt 𝓘(Real, Real)
        (𝓘(Real, Real).prod 𝓘(Real, Real)) 2
        (fun r : Real ↦ (u, r)) s :=
      (contMDiff_const.prodMk contMDiff_id).contMDiffAt
    simpa only [F, Function.comp_def] using hu.comp s hincl
  have hslice_v : ∀ᶠ r in 𝓝 s,
      ContMDiffAt 𝓘(Real, Real) I 2 (fun u : Real ↦ f u r) 0 := by
    filter_upwards [hlineR.eventually hfev] with r hr
    have hincl : ContMDiffAt 𝓘(Real, Real)
        (𝓘(Real, Real).prod 𝓘(Real, Real)) 2
        (fun u : Real ↦ (u, r)) 0 :=
      (contMDiff_id.prodMk contMDiff_const).contMDiffAt
    simpa only [F, Function.comp_def] using hr.comp 0 hincl
  have htrans : ContinuousAt (fun u : Real ↦ f u s) 0 := by
    have hincl : ContMDiffAt 𝓘(Real, Real)
        (𝓘(Real, Real).prod 𝓘(Real, Real)) 2
        (fun u : Real ↦ (u, s)) 0 :=
      (contMDiff_id.prodMk contMDiff_const).contMDiffAt
    exact (hf.comp 0 hincl).continuousAt
  have hcentral : ContinuousAt (fun r : Real ↦ f 0 r) s := by
    have hincl : ContMDiffAt 𝓘(Real, Real)
        (𝓘(Real, Real).prod 𝓘(Real, Real)) 2
        (fun r : Real ↦ ((0 : Real), r)) s :=
      (contMDiff_const.prodMk contMDiff_id).contMDiffAt
    exact (hf.comp s hincl).continuousAt
  have hsrc : f 0 s ∈ (chartAt H (f 0 s)).source :=
    mem_chart_source H (f 0 s)
  have hext : ContMDiffAt I 𝓘(Real, E) 2
      (extChartAt I (f 0 s)) (f 0 s) :=
    contMDiffAt_extChartAt' (I := I) (n := 2) (x := f 0 s) hsrc
  have hpull : ContMDiffAt
      (𝓘(Real, Real).prod 𝓘(Real, Real)) 𝓘(Real, E) 2
      (fun q : Real × Real ↦ extChartAt I (f 0 s) (f q.1 q.2))
      (0, s) := by
    simpa only [Function.comp_def] using hext.comp (0, s) hf
  have hF2 : ContDiffAt Real 2
      (fun q : Real × Real ↦ extChartAt I (f 0 s) (f q.1 q.2))
      (0, s) := by
    rw [← contMDiffAt_iff_contDiffAt, modelWithCornersSelf_prod,
      ← chartedSpaceSelf_prod]
    exact hpull
  simpa only [lVelocity] using
    covDerivAlong_commute_transverse_longitudinal_of_variation
      (I := I) g f s hF2 hslice_u hslice_v htrans hcentral

omit [InnerProductSpace Real E] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
private theorem lRegularized_accel_var_at
    (g : SmoothRiemannianMetric I M) (f : Real → Real → M) (s : Real)
    (hf : ContMDiffAt (𝓘(Real, Real).prod 𝓘(Real, Real)) I 2
      (fun q : Real × Real ↦ f q.1 q.2) (0, s))
    (hV : ContMDiffAt
      (𝓘(Real, Real).prod 𝓘(Real, Real)) (I.prod 𝓘(Real, E)) 2
      (fun q : Real × Real ↦
        (TotalSpace.mk' E (E := (TangentSpace I : M → Type _))
          (f q.1 q.2) (varSnd (I := I) f q.1 q.2) : TangentBundle I M))
      (0, s)) :
    covFstSnd (I := I) g f (varSnd (I := I) f) 0 s =
      covSnd2 (I := I) g f (varFst (I := I) f) 0 s +
        riemannOp (LeviCivita (I := I) g) (f 0 s)
          (varFst (I := I) f 0 s)
          (varSnd (I := I) f 0 s)
          (varSnd (I := I) f 0 s) := by
  have hraw := cov_commute_at (I := I) g f
    (varSnd (I := I) f) 0 s hV
  change
    covFstSnd (I := I) g f (varSnd (I := I) f) 0 s -
        covSndFst (I := I) g f (varSnd (I := I) f) 0 s =
      riemannOp (LeviCivita (I := I) g) (f 0 s)
        (varFst (I := I) f 0 s) (varSnd (I := I) f 0 s)
        (varSnd (I := I) f 0 s) at hraw
  let F : Real × Real → M := fun q ↦ f q.1 q.2
  have hfev : ∀ᶠ q in 𝓝 ((0 : Real), s),
      ContMDiffAt (𝓘(Real, Real).prod 𝓘(Real, Real)) I 2 F q :=
    (contMDiffAt_iff_contMDiffAt_nhds (by norm_num)).mp (by
      simpa only [F] using hf)
  have hlineR : Tendsto (fun r : Real ↦ ((0 : Real), r))
      (𝓝 s) (𝓝 (0, s)) :=
    (continuous_const.prodMk continuous_id).continuousAt
  have hcomm : ∀ᶠ r in 𝓝 s,
      covFst (I := I) g f (varSnd (I := I) f) 0 r =
        covSnd (I := I) g f (varFst (I := I) f) 0 r := by
    filter_upwards [hlineR.eventually hfev] with r hr
    simpa only [covFst, covSnd, varFst, varSnd, lVelocity,
      Function.comp_def] using
      lRegularized_var_comm (I := I) g f r
        (by simpa only [F, Function.comp_def] using hr)
  have hsnd :
      covSndFst (I := I) g f (varSnd (I := I) f) 0 s =
        covSnd2 (I := I) g f (varFst (I := I) f) 0 s := by
    change covDerivAlong (I := I) g (fun r : Real ↦ f 0 r)
        (fun r : Real ↦ covFst (I := I) g f (varSnd (I := I) f) 0 r) s =
      covDerivAlong (I := I) g (fun r : Real ↦ f 0 r)
        (fun r : Real ↦ covSnd (I := I) g f (varFst (I := I) f) 0 r) s
    exact covDerivAlong_congr_of_eventuallyEq (I := I) g
      (fun r : Real ↦ f 0 r) hcomm
  rw [hsnd] at hraw
  linear_combination (norm := module) hraw

omit [InnerProductSpace Real E] [NeZero (Module.finrank Real E)]
  [I.Boundaryless] [SigmaCompactSpace M] in
private theorem lRegularized_ricci_apply
    (S : SolutionOn (I := I) (M := M) D) (t : Real) (x : M)
    (A W : TangentSpace I x) :
    S.ricci t x (vec2 A W) = S.ricciAt t x (vec2 A W) := by
  change metricRicci (I := I) (S.base.metric t) x (vec2 A W) =
    metricRicciAt (I := I) (S.base.metric t) x (vec2 A W)
  rw [metricRicci_apply]

omit [InnerProductSpace Real E] [NeZero (Module.finrank Real E)]
  [SigmaCompactSpace M] in
private theorem lRegularized_ricci_symm
    (S : SolutionOn (I := I) (M := M) D) (t : Real) (x : M)
    (A W : TangentSpace I x) :
    S.ricciAt t x (vec2 A W) = S.ricciAt t x (vec2 W A) := by
  change metricRicciAt (I := I) (S.base.metric t) x (vec2 A W) =
    metricRicciAt (I := I) (S.base.metric t) x (vec2 W A)
  rw [metricRicciAt_apply_eq_ricciTensor,
    metricRicciAt_apply_eq_ricciTensor, ricciTensor_symm]

noncomputable def lRegularizedEulerPair
    (S : SolutionOn (I := I) (M := M) D) (T : Real)
    (alpha : Real → M) (s : Real)
    (W : TangentSpace I (alpha s)) : Real :=
  let g := S.base.metric (T - s ^ 2)
  g.inner (alpha s) W
    (covDerivAlong (I := I) g alpha
        (fun r ↦ lVelocity (I := I) alpha r) s -
      lRegularizedAccel S T s (alpha s) (lVelocity (I := I) alpha s))

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
omit [InnerProductSpace Real E] [NeZero (Module.finrank Real E)]
  [SigmaCompactSpace M] in
theorem lRegularizedEuler_sq
    (S : SolutionOn (I := I) (M := M) D) (T : Real)
    (gamma : Real → M) (s : Real)
    (Y : TangentSpace I (gamma (s ^ 2))) (hs : 0 < s)
    (hgamma : MDifferentiableAt 𝓘(Real, Real) I gamma (s ^ 2))
    (hvel : DifferentiableAt Real
      (chartRepAt (I := I) gamma
        (fun tau : Real ↦ lVelocity (I := I) gamma tau) (s ^ 2))
        (s ^ 2)) :
    4 * s ^ 2 * lEulerPair S T gamma (s ^ 2) Y =
      lRegularizedEulerPair S T (squareReparametrization gamma) s Y := by
  rw [lEuler_sq (I := I) S T gamma s Y hs hgamma hvel]
  simp only [lRegularizedEulerPair, squareReparametrization]
  have hsub :
      (S.base.metric (T - s ^ 2)).inner (squareReparametrization gamma s) Y
          (covDerivAlong (I := I) (S.base.metric (T - s ^ 2))
              (squareReparametrization gamma)
              (fun r ↦ lVelocity (I := I) (squareReparametrization gamma) r) s -
            lRegularizedAccel S T s (squareReparametrization gamma s)
              (lVelocity (I := I) (squareReparametrization gamma) s)) =
        (S.base.metric (T - s ^ 2)).inner (squareReparametrization gamma s) Y
            (covDerivAlong (I := I) (S.base.metric (T - s ^ 2))
              (squareReparametrization gamma)
              (fun r ↦ lVelocity (I := I) (squareReparametrization gamma) r) s) -
          (S.base.metric (T - s ^ 2)).inner (squareReparametrization gamma s) Y
            (lRegularizedAccel S T s (squareReparametrization gamma s)
              (lVelocity (I := I) (squareReparametrization gamma) s)) :=
    ((S.base.metric (T - s ^ 2)).inner (squareReparametrization gamma s) Y).map_sub _ _
  change _ =
    (S.base.metric (T - s ^ 2)).inner (squareReparametrization gamma s) Y
      (covDerivAlong (I := I) (S.base.metric (T - s ^ 2))
          (squareReparametrization gamma)
          (fun r ↦ lVelocity (I := I) (squareReparametrization gamma) r) s -
        lRegularizedAccel S T s (squareReparametrization gamma s)
          (lVelocity (I := I) (squareReparametrization gamma) s))
  conv_rhs =>
    rw [hsub]
    rw [lRegularizedAccel_inner (I := I) S T s (squareReparametrization gamma s)
      (lVelocity (I := I) (squareReparametrization gamma) s) Y]
  simp only [squareReparametrization]
  ring_nf
  rfl

omit [InnerProductSpace Real E] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem lRegularizedEuler_deriv
    (S : SolutionOn (I := I) (M := M) D) (T s : Real)
    (f : Real → Real → M)
    (W : (u : Real) → TangentSpace I (f u s))
    (hf : ContMDiffAt (𝓘(Real, Real).prod 𝓘(Real, Real)) I 3
      (fun q : Real × Real ↦ f q.1 q.2) (0, s))
    (hW : DifferentiableAt Real
      (chartRepAt (I := I) (fun u ↦ f u s) W 0) 0) :
    HasDerivAt
      (fun u : Real ↦ lRegularizedEulerPair S T (f u) s (W u))
      (lRegularizedJacobiPair S T (f 0)
          (fun r ↦ lVelocity (I := I) (fun u ↦ f u r) 0)
          s (W 0) +
        lRegularizedEulerPair S T (f 0) s
          (covDerivAlong (I := I) (S.base.metric (T - s ^ 2))
            (fun u ↦ f u s) W 0))
      0 := by
  classical
  let g := S.base.metric (T - s ^ 2)
  let alpha : Real → M := fun r ↦ f 0 r
  let Y : (r : Real) → TangentSpace I (alpha r) :=
    fun r ↦ lVelocity (I := I) (fun u ↦ f u r) 0
  let beta : Real → M := fun u ↦ f u s
  let A : (u : Real) → TangentSpace I (beta u) :=
    fun u ↦ lVelocity (I := I) (f u) s
  let B : (u : Real) → TangentSpace I (beta u) := fun u ↦
    covDerivAlong (I := I) g (f u)
      (fun r ↦ lVelocity (I := I) (f u) r) s
  have hbeta : ContMDiffAt 𝓘(Real, Real) I 3 beta 0 := by
    have hline : ContMDiffAt 𝓘(Real, Real)
        (𝓘(Real, Real).prod 𝓘(Real, Real)) 3
        (fun u : Real ↦ (u, s)) 0 :=
      (contMDiff_id.prodMk contMDiff_const).contMDiffAt
    simpa only [beta, Function.comp_def] using hf.comp 0 hline
  have hbetaAt : MDifferentiableAt 𝓘(Real, Real) I beta 0 :=
    hbeta.mdifferentiableAt (by norm_num)
  have hVsnd := lRegularized_vsnd_at (I := I) f s hf
  have hVfst := lRegularized_vfst_at (I := I) f s hf
  have hBdiff : DifferentiableAt Real
      (chartRepAt (I := I) beta B 0) 0 := by
    simpa only [beta, B, g, lVelocity, varSnd] using
      cov_snd_fst_at (I := I) g f (varSnd (I := I) f) 0 s hVsnd
  have hAtotal : ContMDiffAt 𝓘(Real, Real) (I.prod 𝓘(Real, E)) 1
      (fun u : Real ↦
        (TotalSpace.mk' E (E := (TangentSpace I : M → Type _))
          (f u s) (varSnd (I := I) f u s) : TangentBundle I M)) 0 := by
    have hline : ContMDiffAt 𝓘(Real, Real)
        (𝓘(Real, Real).prod 𝓘(Real, Real)) 2
        (fun u : Real ↦ (u, s)) 0 :=
      (contMDiff_id.prodMk contMDiff_const).contMDiffAt
    simpa only [Function.comp_def] using
      (hVsnd.comp 0 hline).of_le (by norm_num)
  have hAdiff : DifferentiableAt Real
      (chartRepAt (I := I) beta A 0) 0 := by
    simpa only [beta, A, lVelocity, varSnd] using
      lRegularized_chart_diff (I := I) beta A 0 hAtotal
  have hDA :
      covDerivAlong (I := I) g beta A 0 =
        covDerivAlong (I := I) g alpha Y s := by
    simpa only [g, beta, A, alpha, Y, lVelocity, varFst, varSnd] using
      lRegularized_var_comm (I := I) g f s (hf.of_le (by norm_num))
  have hacc :
      covDerivAlong (I := I) g beta B 0 =
        covDerivAlong (I := I) g alpha
            (fun r ↦ covDerivAlong (I := I) g alpha Y r) s +
          riemannOp (LeviCivita (I := I) g) (beta 0)
            (Y s) (A 0) (A 0) := by
    simpa only [g, beta, B, alpha, Y, A, covFstSnd, covFst,
      covSnd2, covSnd, varFst, varSnd, lVelocity] using
      lRegularized_accel_var_at (I := I) g f s (hf.of_le (by norm_num)) hVsnd
  have hinner := inner_deriv_at
    (I := I) (n := (3 : WithTop ENat)) (by norm_num)
    g beta W B 0 hbeta hW hBdiff
  have hdu := lRegularized_du_deriv (I := I) S T s beta W hbetaAt hW
  have hric := lRegularized_ricci_deriv
    (I := I) S T s beta A W hbetaAt hAdiff hW
  let F : Real → Real := fun u ↦
    g.inner (beta u) (W u) (B u) -
      2 * s ^ 2 *
        duSec (I := I) (S.scalar (T - s ^ 2))
          (scalarSmoothOfSolution (I := I) S (T - s ^ 2)) (beta u)
          (fun _ : Fin 1 ↦ W u) +
      4 * s * S.ricci (T - s ^ 2) (beta u) (vec2 (A u) (W u))
  have hcalc :=
    (hinner.sub (hdu.const_mul (2 * s ^ 2))).add
      (hric.const_mul (4 * s))
  have hfun :
      (fun u : Real ↦ lRegularizedEulerPair S T (f u) s (W u)) = F := by
    funext u
    simp only [lRegularizedEulerPair, F, g, beta, A, B]
    rw [((S.base.metric (T - s ^ 2)).inner (f u s) (W u)).map_sub,
      lRegularizedAccel_inner, duSec_apply,
      differential1FormFun_apply_eq_inner_gradientFun,
      lRegularized_ricci_apply,
      lRegularized_ricci_symm (S := S) (t := T - s ^ 2) (x := f u s)
        (A := A u) (W := W u)]
    ring
  have hHess :
      hessianSec (I := I) (S.base.connection (T - s ^ 2))
          (metricCov_smooth (I := I) (S.base.metric (T - s ^ 2)))
          (S.scalar (T - s ^ 2))
          (scalarSmoothOfSolution (I := I) S (T - s ^ 2)) (f 0 s)
          (vec2 (lVelocity (I := I) (fun u ↦ f u s) 0) (W 0)) =
        hessianSec (I := I)
          (LeviCivita (I := I) (S.base.metric (T - s ^ 2)))
          (leviCivita_contMDiffCovariantDerivativeLocally
            (I := I) (S.base.metric (T - s ^ 2)))
          (S.scalar (T - s ^ 2))
          (scalarSmoothOfSolution (I := I) S (T - s ^ 2)) (f 0 s)
          (vec2 (lVelocity (I := I) (fun u ↦ f u s) 0) (W 0)) := by
    rfl
  rw [hfun]
  apply hcalc.congr_deriv
  rw [hacc, hDA,
    (g.inner (beta 0) (W 0)).map_add,
    lRegularized_curv_pair (I := I) S T s (beta 0) (Y s) (A 0) (W 0),
    duSec_apply,
    differential1FormFun_apply_eq_inner_gradientFun,
    lRegularized_ricci_apply, lRegularized_ricci_apply,
    lRegularized_ricci_symm (S := S) (t := T - s ^ 2) (x := beta 0)
      (A := A 0) (W := covDerivAlong (I := I) g beta W 0)]
  · rw [show beta 0 = f 0 s by rfl, ← hHess]
    simp only [lRegularizedJacobiPair, lRegularizedEulerPair, g, alpha, Y, beta, A, B]
    rw [((S.base.metric (T - s ^ 2)).inner (f 0 s)
        (covDerivAlong (I := I) (S.base.metric (T - s ^ 2))
          (fun u ↦ f u s) W 0)).map_sub,
      lRegularizedAccel_inner]
    ring

def HasLRegularizedJacobiAt
    (S : SolutionOn (I := I) (M := M) D) (T : Real)
    (alpha : Real → M) (Y : ∀ s, TangentSpace I (alpha s))
    (s : Real) : Prop :=
  let g := S.base.metric (T - s ^ 2)
  MDifferentiableAt 𝓘(Real, Real) I alpha s ∧
    DifferentiableAt Real (chartRepAt (I := I) alpha Y s) s ∧
    DifferentiableAt Real
      (chartRepAt (I := I) alpha
        (fun r => covDerivAlong (I := I) g alpha Y r) s) s ∧
    ∀ W : TangentSpace I (alpha s), lRegularizedJacobiPair S T alpha Y s W = 0

def IsLRegularizedJacobi
    (S : SolutionOn (I := I) (M := M) D) (T : Real)
    (alpha : Real → M) (Y : ∀ s, TangentSpace I (alpha s))
    (J : Set Real) : Prop :=
  ∀ s ∈ J, HasLRegularizedJacobiAt S T alpha Y s

omit [InnerProductSpace Real E] [NeZero (Module.finrank Real E)]
  [I.Boundaryless] [SigmaCompactSpace M] in
theorem HasLRegularizedJacobiAt.congr_of_eqOn
    (S : SolutionOn (I := I) (M := M) D) (T : Real)
    {alpha beta : Real → M}
    (Y : ∀ r, TangentSpace I (alpha r))
    (Y' : ∀ r, TangentSpace I (beta r))
    (s : Real) (U : Set Real) (hU : IsOpen U) (hsU : s ∈ U)
    (hcurve : Set.EqOn alpha beta U)
    (hfield : ∀ r ∈ U, (Y r : E) = (Y' r : E))
    (h : HasLRegularizedJacobiAt S T alpha Y s) :
    HasLRegularizedJacobiAt S T beta Y' s := by
  let g := S.base.metric (T - s ^ 2)
  have hcurveEv : alpha =ᶠ[𝓝 s] beta := by
    filter_upwards [hU.mem_nhds hsU] with r hr
    exact hcurve hr
  have hfieldEv : ∀ᶠ r in 𝓝 s, (Y r : E) = (Y' r : E) := by
    filter_upwards [hU.mem_nhds hsU] with r hr
    exact hfield r hr
  have hD1Ev : ∀ᶠ r in 𝓝 s,
      (covDerivAlong (I := I) g alpha Y r : E) =
        (covDerivAlong (I := I) g beta Y' r : E) := by
    filter_upwards [hU.mem_nhds hsU] with r hr
    apply DifferentialGeometry.Geometry.Riemannian.covDerivAlong_congr_curve
      (I := I) g Y Y'
    · filter_upwards [hU.mem_nhds hr] with q hq
      exact hcurve hq
    · filter_upwards [hU.mem_nhds hr] with q hq
      exact hfield q hq
  rcases h with ⟨halpha, hYdiff, hDYdiff, hzero⟩
  refine ⟨halpha.congr_of_eventuallyEq hcurveEv.symm, ?_, ?_, ?_⟩
  · have hrep := DifferentialGeometry.Geometry.Riemannian.chartRep_congr_curve
      (I := I) Y Y' hcurveEv hfieldEv
    exact hrep.differentiableAt_iff.mp hYdiff
  · have hrep := DifferentialGeometry.Geometry.Riemannian.chartRep_congr_curve
      (I := I) (fun r ↦ covDerivAlong (I := I) g alpha Y r)
        (fun r ↦ covDerivAlong (I := I) g beta Y' r) hcurveEv hD1Ev
    exact hrep.differentiableAt_iff.mp hDYdiff
  · intro W
    have hcurve0 : alpha s = beta s := hcurve hsU
    have hfield0 : (Y s : E) = (Y' s : E) := hfield s hsU
    have hvel0 : (lVelocity (I := I) alpha s : E) =
        (lVelocity (I := I) beta s : E) := by
      exact congrArg (fun L : Real →L[Real] E ↦ L (1 : Real))
        (Filter.EventuallyEq.mfderiv_eq (I := 𝓘(Real, Real)) (I' := I)
          hcurveEv)
    have hD10 := hD1Ev.self_of_nhds
    have hD2 :
        (covDerivAlong (I := I) g alpha
          (fun r ↦ covDerivAlong (I := I) g alpha Y r) s : E) =
        (covDerivAlong (I := I) g beta
          (fun r ↦ covDerivAlong (I := I) g beta Y' r) s : E) := by
      exact DifferentialGeometry.Geometry.Riemannian.covDerivAlong_congr_curve
        (I := I) g
        (fun r ↦ covDerivAlong (I := I) g alpha Y r)
        (fun r ↦ covDerivAlong (I := I) g beta Y' r) hcurveEv hD1Ev
    unfold lRegularizedJacobiPair at hzero ⊢
    dsimp only at hzero ⊢
    rw [hcurve0] at hzero
    have hzero' := hzero W
    rw [← hfield0, ← hvel0, ← hD10, ← hD2]
    exact hzero'

noncomputable def lRegularizedEnergy
    (S : SolutionOn (I := I) (M := M) D) (T : Real)
    (alpha : Real → M) (Y : ∀ s, TangentSpace I (alpha s))
    (s : Real) : Real :=
  let q := S.base.metric (T - s ^ 2)
  let P := covDerivAlong (I := I) q alpha Y s
  q.inner (alpha s) (Y s) (Y s) + q.inner (alpha s) P P

omit [InnerProductSpace Real E] [NeZero (Module.finrank Real E)]
  [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
theorem lRegularizedEnergy_nonneg
    (S : SolutionOn (I := I) (M := M) D) (T : Real)
    (alpha : Real → M) (Y : ∀ s, TangentSpace I (alpha s))
    (s : Real) : 0 ≤ lRegularizedEnergy S T alpha Y s := by
  unfold lRegularizedEnergy
  dsimp only
  have hYnonneg : 0 ≤
      (S.base.metric (T - s ^ 2)).inner (alpha s) (Y s) (Y s) := by
    by_cases hzero : Y s = 0
    · simpa only [hzero, map_zero] using (le_refl (0 : Real))
    · exact ((S.base.metric (T - s ^ 2)).pos (alpha s) (Y s) hzero).le
  have hPnonneg : 0 ≤
      (S.base.metric (T - s ^ 2)).inner (alpha s)
        (covDerivAlong (I := I) (S.base.metric (T - s ^ 2)) alpha Y s)
        (covDerivAlong (I := I) (S.base.metric (T - s ^ 2)) alpha Y s) := by
    by_cases hzero :
        covDerivAlong (I := I) (S.base.metric (T - s ^ 2)) alpha Y s = 0
    · simpa only [hzero, map_zero] using (le_refl (0 : Real))
    · exact ((S.base.metric (T - s ^ 2)).pos (alpha s)
        (covDerivAlong (I := I) (S.base.metric (T - s ^ 2)) alpha Y s)
        hzero).le
  exact add_nonneg hYnonneg hPnonneg

omit [InnerProductSpace Real E] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem lRegularizedVar_jacobiAt
    (S : SolutionOn (I := I) (M := M) D) (T : Real)
    (f : Real → Real → M) (s : Real)
    (hf : ContMDiffAt (𝓘(Real, Real).prod 𝓘(Real, Real)) I 3
      (fun q : Real × Real ↦ f q.1 q.2) (0, s))
    (hgeo : ∀ᶠ u in 𝓝 (0 : Real),
      covDerivAlong (I := I) (S.base.metric (T - s ^ 2)) (f u)
          (fun r ↦ lVelocity (I := I) (f u) r) s =
        lRegularizedAccel S T s (f u s) (lVelocity (I := I) (f u) s)) :
    HasLRegularizedJacobiAt S T (fun r ↦ f 0 r)
      (fun r ↦ lVelocity (I := I) (fun u ↦ f u r) 0) s := by
  classical
  let g := S.base.metric (T - s ^ 2)
  let alpha : Real → M := fun r ↦ f 0 r
  let Y : (r : Real) → TangentSpace I (alpha r) :=
    fun r ↦ lVelocity (I := I) (fun u ↦ f u r) 0
  let beta : Real → M := fun u ↦ f u s
  let A : (u : Real) → TangentSpace I (beta u) :=
    fun u ↦ lVelocity (I := I) (f u) s
  let B : (u : Real) → TangentSpace I (beta u) := fun u ↦
    covDerivAlong (I := I) g (f u)
      (fun r ↦ lVelocity (I := I) (f u) r) s
  have hcentral : MDifferentiableAt 𝓘(Real, Real) I alpha s := by
    have hline : ContMDiffAt 𝓘(Real, Real)
        (𝓘(Real, Real).prod 𝓘(Real, Real)) 3
        (fun r : Real ↦ ((0 : Real), r)) s :=
      (contMDiff_const.prodMk contMDiff_id).contMDiffAt
    exact (hf.comp s hline).mdifferentiableAt (by norm_num)
  have hbeta : ContMDiffAt 𝓘(Real, Real) I 3 beta 0 := by
    have hline : ContMDiffAt 𝓘(Real, Real)
        (𝓘(Real, Real).prod 𝓘(Real, Real)) 3
        (fun u : Real ↦ (u, s)) 0 :=
      (contMDiff_id.prodMk contMDiff_const).contMDiffAt
    simpa only [beta, Function.comp_def] using hf.comp 0 hline
  have hbetaAt : MDifferentiableAt 𝓘(Real, Real) I beta 0 :=
    hbeta.mdifferentiableAt (by norm_num)
  have hVsnd := lRegularized_vsnd_at (I := I) f s hf
  have hVfst := lRegularized_vfst_at (I := I) f s hf
  have hYtotal : ContMDiffAt 𝓘(Real, Real) (I.prod 𝓘(Real, E)) 1
      (fun r : Real ↦
        (TotalSpace.mk' E (E := (TangentSpace I : M → Type _))
          (f 0 r) (varFst (I := I) f 0 r) : TangentBundle I M)) s := by
    have hline : ContMDiffAt 𝓘(Real, Real)
        (𝓘(Real, Real).prod 𝓘(Real, Real)) 2
        (fun r : Real ↦ ((0 : Real), r)) s :=
      (contMDiff_const.prodMk contMDiff_id).contMDiffAt
    simpa only [Function.comp_def] using
      (hVfst.comp s hline).of_le (by norm_num)
  have hYdiff : DifferentiableAt Real
      (chartRepAt (I := I) alpha Y s) s := by
    simpa only [alpha, Y, lVelocity, varFst] using
      lRegularized_chart_diff (I := I) alpha Y s hYtotal
  have hDYdiff : DifferentiableAt Real
      (chartRepAt (I := I) alpha
        (fun r ↦ covDerivAlong (I := I) g alpha Y r) s) s := by
    simpa only [alpha, Y, g, lVelocity, varFst] using
      cov_snd_diff_at (I := I) g f (varFst (I := I) f) 0 s hVfst
  unfold HasLRegularizedJacobiAt
  dsimp only
  refine ⟨hcentral, hYdiff, hDYdiff, ?_⟩
  intro W0
  rcases lRegularized_test_field (I := I) beta 0 hbeta.continuousAt W0 with
    ⟨W, hWzero, hWdiff⟩
  have hderiv := lRegularizedEuler_deriv (I := I) S T s f W hf hWdiff
  have hEulerZero :
      (fun u : Real ↦ lRegularizedEulerPair S T (f u) s (W u)) =ᶠ[𝓝 0]
        (fun _ ↦ 0) := by
    filter_upwards [hgeo] with u hu
    simp only [lRegularizedEulerPair]
    rw [hu, sub_self, map_zero]
  have hconst : HasDerivAt (fun _ : Real ↦ (0 : Real)) 0 0 :=
    hasDerivAt_const (x := 0) (c := 0)
  have hzero : HasDerivAt
      (fun u : Real ↦ lRegularizedEulerPair S T (f u) s (W u)) 0 0 :=
    hconst.congr_of_eventuallyEq hEulerZero
  have heq := hderiv.unique hzero
  have hgeo0 := hgeo.self_of_nhds
  have htail :
      lRegularizedEulerPair S T (f 0) s
          (covDerivAlong (I := I) (S.base.metric (T - s ^ 2))
            (fun u ↦ f u s) W 0) = 0 := by
    simp only [lRegularizedEulerPair]
    rw [hgeo0, sub_self, map_zero]
  rw [hWzero, htail, add_zero] at heq
  exact heq

omit [InnerProductSpace Real E] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem lRegularizedVar_jacobi
    (S : SolutionOn (I := I) (M := M) D) (T : Real)
    (f : Real → Real → M) (hf : IsSmoothVariation (I := I) f)
    (J : Set Real)
    (hgeo : ∀ u s, s ∈ J →
      covDerivAlong (I := I) (S.base.metric (T - s ^ 2)) (f u)
          (fun r ↦ lVelocity (I := I) (f u) r) s =
        lRegularizedAccel S T s (f u s) (lVelocity (I := I) (f u) s)) :
    IsLRegularizedJacobi S T (fun s ↦ f 0 s)
      (fun s ↦ lVelocity (I := I) (fun u ↦ f u s) 0) J := by
  intro s hs
  apply lRegularizedVar_jacobiAt (I := I) S T f s
  · exact (hf : ContMDiff _ _ _ _).contMDiffAt.of_le (by norm_num)
  · exact Filter.Eventually.of_forall (fun u ↦ hgeo u s hs)

omit [InnerProductSpace Real E] [NeZero (Module.finrank Real E)]
  [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
noncomputable def lRegularizedJacobiField
    (S : SolutionOn (I := I) (M := M) D) (T : Real) (x : M)
    (Z V : TangentSpace I x) (s : Real) :
    TangentSpace I (lRegularizedCurve S T x Z s) :=
  mfderiv 𝓘(Real, E) I
    (fun W : E ↦ lRegularizedCurve S T x W s) Z V

omit [InnerProductSpace Real E] [NeZero (Module.finrank Real E)]
  [SigmaCompactSpace M] in
@[simp] theorem lExpJacobi_eq
    (S : SolutionOn (I := I) (M := M) D) (T : Real) (x : M)
    (Z V : TangentSpace I x) (tau : Real) :
    mfderiv 𝓘(Real, E) I (fun W : E ↦ lExp S T x W tau) Z V =
      lRegularizedJacobiField S T x Z V (Real.sqrt tau) := by
  rfl

omit [InnerProductSpace Real E] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
private theorem lRegularized_curve_accel
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S) (T : Real) (x : M)
    (Z : TangentSpace I x) (s : Real)
    (hs : s ∈ lRegularizedDomain S T x Z) :
    covDerivAlong (I := I) (S.base.metric (T - s ^ 2))
        (lRegularizedCurve S T x Z)
        (fun r ↦ lVelocity (I := I) (lRegularizedCurve S T x Z) r) s =
      lRegularizedAccel S T s (lRegularizedCurve S T x Z s)
        (lVelocity (I := I) (lRegularizedCurve S T x Z) s) := by
  obtain ⟨K, hKopen, hKconn, h0K, hsK, hchosen⟩ :=
    lRegularizedChosen_spec S T x Z hs
  let gamma : Real → M := lRegularizedCurve S T x Z
  let alpha : Real → M := lRegularizedChosen S T x Z hs
  have heqOn : Set.EqOn gamma alpha K := by
    simpa only [gamma, alpha] using
      lRegularizedCurve_eqOn S hS T hKopen hKconn h0K hchosen
  have heq : gamma =ᶠ[𝓝 s] alpha := by
    filter_upwards [hKopen.mem_nhds hsK] with r hr
    exact heqOn hr
  have hvel : ∀ᶠ r in 𝓝 s,
      (lVelocity (I := I) gamma r : E) =
        (lVelocity (I := I) alpha r : E) := by
    filter_upwards [hKopen.mem_nhds hsK] with r hr
    have her : gamma =ᶠ[𝓝 r] alpha := by
      filter_upwards [hKopen.mem_nhds hr] with q hq
      exact heqOn hq
    exact congrArg (fun L : Real →L[Real] E ↦ L (1 : Real))
      (Filter.EventuallyEq.mfderiv_eq (I := 𝓘(Real, Real)) (I' := I) her)
  have hcov := DifferentialGeometry.Geometry.Riemannian.covDerivAlong_congr_curve
    (I := I)
    (S.base.metric (T - s ^ 2))
    (fun r ↦ lVelocity (I := I) gamma r)
    (fun r ↦ lVelocity (I := I) alpha r) heq hvel
  have hacc := (hchosen.2.2 s hsK).2.2.2
  change
    (covDerivAlong (I := I) (S.base.metric (T - s ^ 2)) gamma
        (fun r ↦ lVelocity (I := I) gamma r) s : E) =
      (lRegularizedAccel S T s (gamma s) (lVelocity (I := I) gamma s) : E)
  rw [hcov, heq.self_of_nhds, hvel.self_of_nhds]
  exact congrArg (fun v : TangentSpace I (alpha s) ↦ (v : E)) hacc

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
omit [InnerProductSpace Real E] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem lRegularizedJacobi_affine
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S) (T : Real) (x : M)
    (Z V : TangentSpace I x) (s : Real)
    (hs : s ∈ lRegularizedDomain S T x Z) :
    lVelocity (I := I)
        (fun u : Real ↦ lRegularizedCurve S T x (Z + u • V) s) 0 =
      lRegularizedJacobiField S T x Z V s := by
  let z : E := Z
  let v : E := V
  let line : Real → E := fun u ↦ z + u • v
  let phi : E → M := fun W ↦ lRegularizedCurve S T x W s
  have hfoot : line 0 = z := by
    simp only [line, zero_smul, add_zero]
  have hslice : ContMDiffAt 𝓘(Real, E) I ∞ phi z := by
    have hincl : ContMDiffAt 𝓘(Real, E)
        (𝓘(Real, E).prod 𝓘(Real, Real)) ∞
        (fun W : E ↦ (W, s)) z :=
      (contMDiff_id.prodMk contMDiff_const).contMDiffAt
    simpa only [phi, z, Function.comp_def] using
      (lRegularizedCurve_smooth (I := I) (M := M) S hS T x hs).comp z hincl
  have hphi : MDifferentiableAt 𝓘(Real, E) I phi z :=
    hslice.mdifferentiableAt (by simp)
  have hphi' : MDifferentiableAt 𝓘(Real, E) I phi (line 0) := by
    rw [hfoot]
    exact hphi
  have hline : MDifferentiableAt 𝓘(Real, Real) 𝓘(Real, E) line 0 := by
    have hlineCD : ContMDiff 𝓘(Real, Real) 𝓘(Real, E) ∞ line := by
      refine (contMDiff_const.add (contMDiff_id.smul contMDiff_const) :
          ContMDiff 𝓘(Real, Real) 𝓘(Real, E) ∞
            ((fun _ : Real ↦ z) + fun u : Real ↦ u • v)).congr ?_
      intro u
      simp only [line, Pi.add_apply]
    exact hlineCD.contMDiffAt.mdifferentiableAt (by simp)
  have hline_apply :
      mfderiv 𝓘(Real, Real) 𝓘(Real, E) line 0 (1 : Real) = v := by
    rw [mfderiv_eq_fderiv]
    have hfd : HasFDerivAt line
        (ContinuousLinearMap.smulRight (1 : Real →L[Real] Real) v) 0 := by
      have hadd : HasFDerivAt line
          ((0 : Real →L[Real] E) +
            (1 : Real →L[Real] Real).smulRight v) 0 := by
        change HasFDerivAt (fun u : Real ↦ z + u • v)
          ((0 : Real →L[Real] E) +
            (1 : Real →L[Real] Real).smulRight v) 0
        refine HasFDerivAt.add (hasFDerivAt_const (x := (0 : Real)) z) ?_
        refine (((1 : Real →L[Real] Real).smulRight v).hasFDerivAt
          (x := (0 : Real))).congr_of_eventuallyEq ?_
        filter_upwards with r
        simp only [ContinuousLinearMap.smulRight_apply, one_apply_eq_self]
      rw [zero_add] at hadd
      exact hadd
    rw [hfd.fderiv]
    change (ContinuousLinearMap.smulRight (1 : Real →L[Real] Real) v)
      (1 : Real) = v
    rw [ContinuousLinearMap.smulRight_apply,
      one_apply_eq_self, one_smul]
  have hcomp := mfderiv_comp_apply (f := line) (g := phi) (x := (0 : Real))
    hphi' hline (1 : Real)
  unfold lRegularizedJacobiField lVelocity
  change mfderiv 𝓘(Real, Real) I (phi ∘ line) 0 (1 : Real) =
    mfderiv 𝓘(Real, E) I phi z v
  rw [hcomp, hline_apply, hfoot]

omit [InnerProductSpace Real E] [NeZero (Module.finrank Real E)]
  [I.Boundaryless] [SigmaCompactSpace M] in
private theorem lRegularized_jacobi_congr
    (S : SolutionOn (I := I) (M := M) D) (T : Real)
    (alpha : Real → M)
    (Y Y' : ∀ r, TangentSpace I (alpha r)) (s : Real)
    (h : HasLRegularizedJacobiAt S T alpha Y s)
    (hY : Y =ᶠ[𝓝 s] Y')
    (hDY : (fun r ↦ covDerivAlong (I := I)
        (S.base.metric (T - s ^ 2)) alpha Y r) =ᶠ[𝓝 s]
      fun r ↦ covDerivAlong (I := I)
        (S.base.metric (T - s ^ 2)) alpha Y' r) :
    HasLRegularizedJacobiAt S T alpha Y' s := by
  unfold HasLRegularizedJacobiAt at h ⊢
  dsimp only at h ⊢
  rcases h with ⟨halpha, hYdiff, hDYdiff, heq⟩
  refine ⟨halpha, ?_, ?_, ?_⟩
  · exact hYdiff.congr_of_eventuallyEq
      (chartRepAt_eventuallyEq_of_eventuallyEq (I := I) alpha hY).symm
  · exact hDYdiff.congr_of_eventuallyEq
      (chartRepAt_eventuallyEq_of_eventuallyEq (I := I) alpha hDY).symm
  · intro W
    have hYzero := hY.self_of_nhds
    have hDYzero := hDY.self_of_nhds
    change covDerivAlong (I := I) (S.base.metric (T - s ^ 2)) alpha Y s =
      covDerivAlong (I := I) (S.base.metric (T - s ^ 2)) alpha Y' s
      at hDYzero
    have hD2 := covDerivAlong_congr_of_eventuallyEq (I := I)
      (S.base.metric (T - s ^ 2)) alpha hDY
    have hzero := heq W
    unfold lRegularizedJacobiPair at hzero ⊢
    dsimp only at hzero ⊢
    rw [← hD2, ← hDYzero, ← hYzero]
    exact hzero

omit [InnerProductSpace Real E] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem lRegularizedCurve_jacobi
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S) (T : Real) (x : M)
    (Z V : TangentSpace I x) (J : Set Real)
    (hJ : J ⊆ lRegularizedDomain S T x Z) :
    IsLRegularizedJacobi S T (lRegularizedCurve S T x Z)
      (lRegularizedJacobiField S T x Z V) J := by
  classical
  intro s hs
  have hsdom : s ∈ lRegularizedDomain S T x Z := hJ hs
  let z : E := Z
  let v : E := V
  let line : Real → E := fun u ↦ z + u • v
  let f : Real → Real → M := fun u r ↦ lRegularizedCurve S T x (line u) r
  have hline0 : line 0 = Z := by
    change Z + (0 : Real) • V = Z
    rw [zero_smul]
    exact add_zero Z
  have hparam : ContMDiffAt
      (𝓘(Real, Real).prod 𝓘(Real, Real))
      (𝓘(Real, E).prod 𝓘(Real, Real)) ∞
      (fun q : Real × Real ↦ (z + q.1 • v, q.2)) (0, s) := by
    exact ((contMDiff_const.add
      (contMDiff_fst.smul contMDiff_const)).prodMk
        contMDiff_snd).contMDiffAt
  have hfInf : ContMDiffAt
      (𝓘(Real, Real).prod 𝓘(Real, Real)) I ∞
      (fun q : Real × Real ↦ f q.1 q.2) (0, s) := by
    have hsmooth : ContMDiffAt
        (𝓘(Real, E).prod 𝓘(Real, Real)) I ∞
        (fun p : E × Real ↦ lRegularizedCurve S T x p.1 p.2) (z, s) := by
      simpa only [z] using
        lRegularizedCurve_smooth (I := I) (M := M) S hS T x hsdom
    have hsmooth' : ContMDiffAt
        (𝓘(Real, E).prod 𝓘(Real, Real)) I ∞
        (fun p : E × Real ↦ lRegularizedCurve S T x p.1 p.2)
        (z + (0 : Real) • v, s) := by
      simpa only [zero_smul, add_zero] using hsmooth
    have hcomp := hsmooth'.comp (0, s) hparam
    simpa only [f, line, z, zero_smul, add_zero, Function.comp_def] using hcomp
  have hf : ContMDiffAt
      (𝓘(Real, Real).prod 𝓘(Real, Real)) I 3
      (fun q : Real × Real ↦ f q.1 q.2) (0, s) :=
    hfInf.of_le (by
      change (↑(3 : ENat) : WithTop ENat) ≤ ↑(⊤ : ENat)
      exact WithTop.coe_le_coe.mpr le_top)
  have hlinePair : ContinuousAt (fun u : Real ↦ (line u, s)) 0 := by
    have hcd : ContMDiff 𝓘(Real, Real)
        (𝓘(Real, E).prod 𝓘(Real, Real)) ∞
        (fun u : Real ↦ (line u, s)) := by
      exact (contMDiff_const.add
        (contMDiff_id.smul contMDiff_const)).prodMk contMDiff_const
    exact hcd.continuous.continuousAt
  have hcenter : (line 0, s) ∈ lRegularizedJointDom S T x := by
    change s ∈ lRegularizedDomain S T x (line 0)
    rw [hline0]
    exact hsdom
  have hnear : ∀ᶠ u in 𝓝 (0 : Real),
      s ∈ lRegularizedDomain S T x (line u) := by
    have hpre := hlinePair.preimage_mem_nhds
      ((lRegularizedJointDom_open S hS T x).mem_nhds hcenter)
    filter_upwards [hpre] with u hu
    exact hu
  have hgeo : ∀ᶠ u in 𝓝 (0 : Real),
      covDerivAlong (I := I) (S.base.metric (T - s ^ 2)) (f u)
          (fun r ↦ lVelocity (I := I) (f u) r) s =
        lRegularizedAccel S T s (f u s) (lVelocity (I := I) (f u) s) := by
    filter_upwards [hnear] with u hu
    simpa only [f] using
      lRegularized_curve_accel (I := I) S hS T x (line u) s hu
  have hraw := lRegularizedVar_jacobiAt (I := I) S T f s hf hgeo
  let Ya : (r : Real) → TangentSpace I (lRegularizedCurve S T x Z r) :=
    fun r ↦ (lVelocity (I := I) (fun u : Real ↦ f u r) 0 : E)
  let Yj : (r : Real) → TangentSpace I (lRegularizedCurve S T x Z r) :=
    fun r ↦ lRegularizedJacobiField S T x Z V r
  have hraw' : HasLRegularizedJacobiAt S T (lRegularizedCurve S T x Z) Ya s := by
    have hfzero : (fun r : Real ↦ f 0 r) = lRegularizedCurve S T x Z := by
      funext r
      change lRegularizedCurve S T x (line 0) r = lRegularizedCurve S T x Z r
      rw [hline0]
    rw [hfzero] at hraw
    simpa only [Ya] using hraw
  have hdomOpen : IsOpen (lRegularizedDomain S T x Z) :=
    lRegularizedDomain_isOpen S T x Z
  have hEqOn : Set.EqOn Ya Yj (lRegularizedDomain S T x Z) := by
    intro r hr
    change (lVelocity (I := I) (fun u : Real ↦ f u r) 0 : E) =
      (lRegularizedJacobiField S T x Z V r : E)
    dsimp only [f, line, z, v]
    exact congrArg (fun q => (q : E))
      (lRegularizedJacobi_affine (I := I) S hS T x Z V r hr)
  have hY : Ya =ᶠ[𝓝 s] Yj := by
    filter_upwards [hdomOpen.mem_nhds hsdom] with r hr
    exact hEqOn hr
  have hDY : (fun r ↦ covDerivAlong (I := I)
      (S.base.metric (T - s ^ 2)) (lRegularizedCurve S T x Z) Ya r) =ᶠ[𝓝 s]
      fun r ↦ covDerivAlong (I := I)
        (S.base.metric (T - s ^ 2)) (lRegularizedCurve S T x Z) Yj r := by
    filter_upwards [hdomOpen.mem_nhds hsdom] with r hr
    apply covDerivAlong_congr_of_eventuallyEq (I := I)
    filter_upwards [hdomOpen.mem_nhds hr] with q hq
    exact hEqOn hq
  simpa only [Yj] using
    lRegularized_jacobi_congr (I := I) S T (lRegularizedCurve S T x Z) Ya Yj s
      hraw' hY hDY

omit [InnerProductSpace Real E] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem lRegularizedJacobi_d0
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S) (T : Real)
    (x : M) (Z V : TangentSpace I x) (hT : T ∈ D.regular) :
    covDerivAlong (I := I) (S.base.metric T) (lRegularizedCurve S T x Z)
        (lRegularizedJacobiField S T x Z V) 0 =
      (2 : Real) • V := by
  classical
  let z : E := Z
  let v : E := V
  let line : Real → E := fun u ↦ z + u • v
  let F : Real → Real → M := fun u r ↦ lRegularizedCurve S T x (line u) r
  let g := S.base.metric T
  have h0dom : (0 : Real) ∈ lRegularizedDomain S T x Z :=
    zero_mem_lRegularizedDomain S hS T x Z hT
  have hparam : ContMDiffAt
      (𝓘(Real, Real).prod 𝓘(Real, Real))
      (𝓘(Real, E).prod 𝓘(Real, Real)) ∞
      (fun q : Real × Real ↦ (z + q.1 • v, q.2)) (0, 0) := by
    exact ((contMDiff_const.add
      (contMDiff_fst.smul contMDiff_const)).prodMk
        contMDiff_snd).contMDiffAt
  have hFInf : ContMDiffAt
      (𝓘(Real, Real).prod 𝓘(Real, Real)) I ∞
      (fun q : Real × Real ↦ F q.1 q.2) (0, 0) := by
    have hsmooth : ContMDiffAt
        (𝓘(Real, E).prod 𝓘(Real, Real)) I ∞
        (fun p : E × Real ↦ lRegularizedCurve S T x p.1 p.2) (z, 0) := by
      simpa only [z] using
        lRegularizedCurve_smoothAt (I := I) (M := M) S hS T x Z hT
    have hsmooth' : ContMDiffAt
        (𝓘(Real, E).prod 𝓘(Real, Real)) I ∞
        (fun p : E × Real ↦ lRegularizedCurve S T x p.1 p.2)
        (z + (0 : Real) • v, (0 : Real)) := by
      simpa only [zero_smul, add_zero] using hsmooth
    have hcomp := hsmooth'.comp ((0 : Real), (0 : Real)) hparam
    simpa only [F, line, z, zero_smul, add_zero, Function.comp_def] using hcomp
  have hF2 : ContMDiffAt
      (𝓘(Real, Real).prod 𝓘(Real, Real)) I 2
      (fun q : Real × Real ↦ F q.1 q.2) (0, 0) :=
    hFInf.of_le (by
      change (↑(2 : ENat) : WithTop ENat) ≤ ↑(⊤ : ENat)
      exact WithTop.coe_le_coe.mpr le_top)
  have hFzero : ∀ u : Real, F u 0 = x := by
    intro u
    exact lRegularizedCurve_zero S T x (line u)
  have hlaunch : ∀ u : Real,
      (lVelocity (I := I) (F u) 0 : E) = (2 : Real) • line u := by
    intro u
    exact congrArg (fun q : TangentSpace I x ↦ (q : E))
      (lRegularizedCurve_velocity_zero (I := I) S hS T x (line u) hT)
  have hFzeroEv : (fun u : Real ↦ F u 0) =ᶠ[𝓝 (0 : Real)]
      fun _ : Real ↦ x :=
    Filter.Eventually.of_forall hFzero
  have hlaunchEv : ∀ᶠ u in 𝓝 (0 : Real),
      (lVelocity (I := I) (F u) 0 : E) = (2 : Real) • line u :=
    Filter.Eventually.of_forall hlaunch
  have hlineDeriv : HasDerivAt line v 0 := by
    simpa only [line, id_eq, one_smul] using
      ((hasDerivAt_id (0 : Real)).smul_const v).const_add z
  have hlaunchDeriv : HasDerivAt (fun u : Real ↦ (2 : Real) • line u)
      ((2 : Real) • v) 0 := by
    exact hlineDeriv.const_smul (2 : Real)
  have hLHS := DifferentialGeometry.Geometry.Riemannian.covDerivAlong_congr_curve
    (I := I) g
    (fun u ↦ lVelocity (I := I) (F u) 0)
    (fun u ↦ ((2 : Real) • line u : E)) hFzeroEv hlaunchEv
  have hdiff : DifferentiableAt Real
      (fun u : Real ↦ ((2 : Real) • line u : E)) 0 :=
    hlaunchDeriv.differentiableAt
  have hconst := DifferentialGeometry.Geometry.Riemannian.covDerivAlong_const
    (I := I) g x (fun u ↦ ((2 : Real) • line u : E)) 0 hdiff
  have hderiv : deriv (fun u : Real ↦ ((2 : Real) • line u : E)) 0 =
      (2 : Real) • v :=
    hlaunchDeriv.deriv
  have hcomm := lRegularized_var_comm (I := I) g F 0 hF2
  have hcommE :
      (covDerivAlong (I := I) g (fun u : Real ↦ F u 0)
          (fun u ↦ lVelocity (I := I) (F u) 0) 0 : E) =
        (covDerivAlong (I := I) g (fun r : Real ↦ F 0 r)
          (fun r ↦ lVelocity (I := I) (fun u ↦ F u r) 0) 0 : E) := by
    simpa only [g, zero_pow, sub_zero] using
      congrArg (fun q : TangentSpace I (F 0 0) ↦ (q : E)) hcomm
  have hfinal :
      (covDerivAlong (I := I) g (fun r : Real ↦ F 0 r)
          (fun r ↦ lVelocity (I := I) (fun u ↦ F u r) 0) 0 : E) =
        (2 : Real) • v :=
    hcommE.symm.trans (hLHS.trans (hconst.trans hderiv))
  have hcentralEv : (fun r : Real ↦ F 0 r) =ᶠ[𝓝 (0 : Real)]
      lRegularizedCurve S T x Z := by
    filter_upwards with r
    change lRegularizedCurve S T x (line 0) r = lRegularizedCurve S T x Z r
    rw [show line 0 = Z by
      change Z + (0 : Real) • V = Z
      rw [zero_smul]
      exact add_zero Z]
  have hfieldEv : ∀ᶠ r in 𝓝 (0 : Real),
      (lVelocity (I := I) (fun u ↦ F u r) 0 : E) =
        (lRegularizedJacobiField S T x Z V r : E) := by
    filter_upwards [(lRegularizedDomain_isOpen S T x Z).mem_nhds h0dom] with r hr
    exact congrArg
      (fun q : TangentSpace I (lRegularizedCurve S T x Z r) ↦ (q : E))
      (by
        exact lRegularizedJacobi_affine (I := I) S hS T x Z V r hr)
  have hRHS := DifferentialGeometry.Geometry.Riemannian.covDerivAlong_congr_curve
    (I := I) g
    (fun r ↦ lVelocity (I := I) (fun u ↦ F u r) 0)
    (lRegularizedJacobiField S T x Z V) hcentralEv hfieldEv
  change
    (covDerivAlong (I := I) g (lRegularizedCurve S T x Z)
      (lRegularizedJacobiField S T x Z V) 0 : E) = (2 : Real) • v
  exact hRHS.symm.trans hfinal

omit [InnerProductSpace Real E] [NeZero (Module.finrank Real E)]
  [SigmaCompactSpace M] in
@[simp] theorem lRegularizedJacobi_zero
    (S : SolutionOn (I := I) (M := M) D) (T : Real) (x : M)
    (Z V : TangentSpace I x) :
    lRegularizedJacobiField S T x Z V 0 = 0 := by
  have hconst : (fun W : E ↦ lRegularizedCurve S T x W 0) = fun _ ↦ x := by
    funext W
    exact lRegularizedCurve_zero S T x W
  unfold lRegularizedJacobiField
  rw [hconst]
  change mfderiv 𝓘(Real, E) I (fun _ : E ↦ x) (show E from Z)
    (show E from V) = 0
  rw [mfderiv_const]
  rfl

omit [InnerProductSpace Real E] [NeZero (Module.finrank Real E)]
  [I.Boundaryless] [SigmaCompactSpace M] in
@[simp] theorem lRegularizedJacobiPair_zero
    (S : SolutionOn (I := I) (M := M) D) (T : Real)
    (alpha : Real → M) (Y : ∀ s, TangentSpace I (alpha s))
    (W : TangentSpace I (alpha 0)) :
    lRegularizedJacobiPair S T alpha Y 0 W =
      (S.base.metric T).inner (alpha 0) W
          (covDerivAlong (I := I) (S.base.metric T) alpha
            (fun r => covDerivAlong (I := I) (S.base.metric T) alpha Y r) 0) +
        S.base.rm04 T (alpha 0) (vec4 (Y 0)
          (lVelocity (I := I) alpha 0) (lVelocity (I := I) alpha 0) W) := by
  simp [lRegularizedJacobiPair]

omit [InnerProductSpace Real E] [NeZero (Module.finrank Real E)]
  [I.Boundaryless] [SigmaCompactSpace M] in
theorem lRegularizedJacobi_eq_zero
    {S : SolutionOn (I := I) (M := M) D} {T s : Real}
    {alpha : Real → M} {Y : ∀ r, TangentSpace I (alpha r)}
    (hY : HasLRegularizedJacobiAt S T alpha Y s)
    (W : TangentSpace I (alpha s)) :
    lRegularizedJacobiPair S T alpha Y s W = 0 :=
  hY.2.2.2 W

omit [InnerProductSpace Real E] [NeZero (Module.finrank Real E)]
  [I.Boundaryless] [SigmaCompactSpace M] in
theorem lRegularizedJacobiPair_sub
    (S : SolutionOn (I := I) (M := M) D) (T : Real)
    (alpha : Real → M)
    (Y Y' : ∀ r, TangentSpace I (alpha r)) (s : Real)
    (W : TangentSpace I (alpha s))
    (hD : covDerivAlong (I := I) (S.base.metric (T - s ^ 2)) alpha
        (fun r ↦ Y r - Y' r) s =
      covDerivAlong (I := I) (S.base.metric (T - s ^ 2)) alpha Y s -
        covDerivAlong (I := I) (S.base.metric (T - s ^ 2)) alpha Y' s)
    (hD2 : covDerivAlong (I := I) (S.base.metric (T - s ^ 2)) alpha
        (fun r ↦ covDerivAlong (I := I)
          (S.base.metric (T - s ^ 2)) alpha (fun u ↦ Y u - Y' u) r) s =
      covDerivAlong (I := I) (S.base.metric (T - s ^ 2)) alpha
          (fun r ↦ covDerivAlong (I := I)
            (S.base.metric (T - s ^ 2)) alpha Y r) s -
        covDerivAlong (I := I) (S.base.metric (T - s ^ 2)) alpha
          (fun r ↦ covDerivAlong (I := I)
            (S.base.metric (T - s ^ 2)) alpha Y' r) s) :
    lRegularizedJacobiPair S T alpha (fun r ↦ Y r - Y' r) s W =
      lRegularizedJacobiPair S T alpha Y s W -
        lRegularizedJacobiPair S T alpha Y' s W := by
  let t := T - s ^ 2
  let g := S.base.metric t
  let A := lVelocity (I := I) alpha s
  let DY := covDerivAlong (I := I) g alpha Y s
  let DY' := covDerivAlong (I := I) g alpha Y' s
  have hcurv :
      S.base.rm04 t (alpha s) (vec4 (Y s - Y' s) A A W) =
        S.base.rm04 t (alpha s) (vec4 (Y s) A A W) -
          S.base.rm04 t (alpha s) (vec4 (Y' s) A A W) := by
    let m := vec4 (Y s) A A W
    have hmap := (S.base.rm04 t (alpha s)).map_update_sub
      m (0 : Fin 4) (Y s) (Y' s)
    have hleft : Function.update m (0 : Fin 4) (Y s - Y' s) =
        vec4 (Y s - Y' s) A A W := by
      funext i
      fin_cases i <;> simp [m, vec4]
    have hright : Function.update m (0 : Fin 4) (Y s) =
        vec4 (Y s) A A W := by
      funext i
      fin_cases i <;> simp [m, vec4]
    have hright' : Function.update m (0 : Fin 4) (Y' s) =
        vec4 (Y' s) A A W := by
      funext i
      fin_cases i <;> simp [m, vec4]
    rwa [hleft, hright, hright'] at hmap
  have hhess :
      hessianSec (I := I) (S.base.connection t)
          (metricCov_smooth (I := I) g) (S.scalar t)
          (scalarSmoothOfSolution (I := I) S t) (alpha s)
          (vec2 (Y s - Y' s) W) =
        hessianSec (I := I) (S.base.connection t)
            (metricCov_smooth (I := I) g) (S.scalar t)
            (scalarSmoothOfSolution (I := I) S t) (alpha s) (vec2 (Y s) W) -
          hessianSec (I := I) (S.base.connection t)
            (metricCov_smooth (I := I) g) (S.scalar t)
            (scalarSmoothOfSolution (I := I) S t) (alpha s) (vec2 (Y' s) W) := by
    let Hs := hessianSec (I := I) (S.base.connection t)
      (metricCov_smooth (I := I) g) (S.scalar t)
      (scalarSmoothOfSolution (I := I) S t) (alpha s)
    let m := vec2 (Y s) W
    have hmap := Hs.map_update_sub m (0 : Fin 2) (Y s) (Y' s)
    have hleft : Function.update m (0 : Fin 2) (Y s - Y' s) =
        vec2 (Y s - Y' s) W := by
      funext i
      fin_cases i <;> simp [m, vec2]
    have hright : Function.update m (0 : Fin 2) (Y s) = vec2 (Y s) W := by
      funext i
      fin_cases i <;> simp [m, vec2]
    have hright' : Function.update m (0 : Fin 2) (Y' s) = vec2 (Y' s) W := by
      funext i
      fin_cases i <;> simp [m, vec2]
    change Hs (vec2 (Y s - Y' s) W) =
      Hs (vec2 (Y s) W) - Hs (vec2 (Y' s) W)
    rwa [hleft, hright, hright'] at hmap
  have hnabla :
      totalNabla0SFun (𝕜 := Real) (I := I) 2 (S.base.connection t)
          (S.ricci t) (alpha s) (vec3 (Y s - Y' s) A W) =
        totalNabla0SFun (𝕜 := Real) (I := I) 2 (S.base.connection t)
            (S.ricci t) (alpha s) (vec3 (Y s) A W) -
          totalNabla0SFun (𝕜 := Real) (I := I) 2 (S.base.connection t)
            (S.ricci t) (alpha s) (vec3 (Y' s) A W) := by
    let N := totalNabla0SFun (𝕜 := Real) (I := I) 2
      (S.base.connection t) (S.ricci t) (alpha s)
    let m := vec3 (Y s) A W
    have hmap := N.map_update_sub m (0 : Fin 3) (Y s) (Y' s)
    have hleft : Function.update m (0 : Fin 3) (Y s - Y' s) =
        vec3 (Y s - Y' s) A W := by
      funext i
      fin_cases i <;> simp [m, vec3]
    have hright : Function.update m (0 : Fin 3) (Y s) = vec3 (Y s) A W := by
      funext i
      fin_cases i <;> simp [m, vec3]
    have hright' : Function.update m (0 : Fin 3) (Y' s) = vec3 (Y' s) A W := by
      funext i
      fin_cases i <;> simp [m, vec3]
    change N (vec3 (Y s - Y' s) A W) =
      N (vec3 (Y s) A W) - N (vec3 (Y' s) A W)
    rwa [hleft, hright, hright'] at hmap
  have hric :
      S.ricciAt t (alpha s) (vec2 (DY - DY') W) =
        S.ricciAt t (alpha s) (vec2 DY W) -
          S.ricciAt t (alpha s) (vec2 DY' W) := by
    let R := S.ricciAt t (alpha s)
    let m := vec2 DY W
    have hmap := R.map_update_sub m (0 : Fin 2) DY DY'
    have hleft : Function.update m (0 : Fin 2) (DY - DY') =
        vec2 (DY - DY') W := by
      funext i
      fin_cases i <;> simp [m, vec2]
    have hright : Function.update m (0 : Fin 2) DY = vec2 DY W := by
      funext i
      fin_cases i <;> simp [m, vec2]
    have hright' : Function.update m (0 : Fin 2) DY' = vec2 DY' W := by
      funext i
      fin_cases i <;> simp [m, vec2]
    change R (vec2 (DY - DY') W) = R (vec2 DY W) - R (vec2 DY' W)
    rwa [hleft, hright, hright'] at hmap
  simp only [lRegularizedJacobiPair]
  change
    g.inner (alpha s) W _ + S.base.rm04 t (alpha s) _ -
        2 * s ^ 2 * hessianSec (I := I) (S.base.connection t)
          (metricCov_smooth (I := I) g) (S.scalar t)
          (scalarSmoothOfSolution (I := I) S t) (alpha s) _ +
        4 * s * totalNabla0SFun (𝕜 := Real) (I := I) 2
          (S.base.connection t) (S.ricci t) (alpha s) _ +
        4 * s * S.ricciAt t (alpha s) _ = _
  rw [hD2, hD, (g.inner (alpha s) W).map_sub,
    hcurv, hhess, hnabla, hric]
  dsimp only [t, g, A, DY, DY']
  ring

omit [InnerProductSpace Real E] [NeZero (Module.finrank Real E)]
  [I.Boundaryless] [SigmaCompactSpace M] in
theorem IsLRegularizedJacobi.sub
    {S : SolutionOn (I := I) (M := M) D} {T : Real}
    {alpha : Real → M} {Y Y' : ∀ r, TangentSpace I (alpha r)}
    {J : Set Real} (hJ : IsOpen J)
    (hY : IsLRegularizedJacobi S T alpha Y J)
    (hY' : IsLRegularizedJacobi S T alpha Y' J) :
    IsLRegularizedJacobi S T alpha (fun r ↦ Y r - Y' r) J := by
  intro s hs
  have hYs := hY s hs
  have hY's := hY' s hs
  unfold HasLRegularizedJacobiAt at hYs hY's ⊢
  dsimp only at hYs hY's ⊢
  rcases hYs with ⟨halpha, hYdiff, hDYdiff, hYeq⟩
  rcases hY's with ⟨_, hY'diff, hDY'diff, hY'eq⟩
  let g := S.base.metric (T - s ^ 2)
  let DY : ∀ r, TangentSpace I (alpha r) :=
    fun r ↦ covDerivAlong (I := I) g alpha Y r
  let DY' : ∀ r, TangentSpace I (alpha r) :=
    fun r ↦ covDerivAlong (I := I) g alpha Y' r
  let Dsub : ∀ r, TangentSpace I (alpha r) :=
    fun r ↦ covDerivAlong (I := I) g alpha (fun u ↦ Y u - Y' u) r
  have hrepSub :
      chartRepAt (I := I) alpha (fun r ↦ Y r - Y' r) s =
        fun r ↦ chartRepAt (I := I) alpha Y s r -
          chartRepAt (I := I) alpha Y' s r := by
    rw [show (fun r ↦ Y r - Y' r) =
        fun r ↦ Y r + (-1 : Real) • Y' r by
      funext r
      module]
    rw [chartRepAt_add, chartRepAt_smul]
    funext r
    module
  have hsubDiff : DifferentiableAt Real
      (chartRepAt (I := I) alpha (fun r ↦ Y r - Y' r) s) s := by
    rw [hrepSub]
    exact hYdiff.sub hY'diff
  have hDev : Dsub =ᶠ[𝓝 s] fun r ↦ DY r - DY' r := by
    filter_upwards [hJ.mem_nhds hs] with r hr
    have hYr := (hY r hr).2.1
    have hY'r := (hY' r hr).2.1
    have hneg : DifferentiableAt Real
        (chartRepAt (I := I) alpha (fun u ↦ (-1 : Real) • Y' u) r) r := by
      rw [chartRepAt_smul]
      exact hY'r.const_smul (-1 : Real)
    change covDerivAlong (I := I) g alpha (fun u ↦ Y u - Y' u) r =
      covDerivAlong (I := I) g alpha Y r -
        covDerivAlong (I := I) g alpha Y' r
    rw [show (fun u ↦ Y u - Y' u) =
        fun u ↦ Y u + (-1 : Real) • Y' u by
      funext u
      module]
    rw [covDerivAlong_add (I := I) g alpha Y
      (fun u ↦ (-1 : Real) • Y' u) r hYr hneg,
      covDerivAlong_smul]
    module
  have hrepD :
      chartRepAt (I := I) alpha (fun r ↦ DY r - DY' r) s =
        fun r ↦ chartRepAt (I := I) alpha DY s r -
          chartRepAt (I := I) alpha DY' s r := by
    rw [show (fun r ↦ DY r - DY' r) =
        fun r ↦ DY r + (-1 : Real) • DY' r by
      funext r
      module]
    rw [chartRepAt_add, chartRepAt_smul]
    funext r
    module
  have hDtarget : DifferentiableAt Real
      (chartRepAt (I := I) alpha (fun r ↦ DY r - DY' r) s) s := by
    rw [hrepD]
    have hDY : DifferentiableAt Real (chartRepAt (I := I) alpha DY s) s := by
      simpa only [DY, g] using hDYdiff
    have hDY' : DifferentiableAt Real (chartRepAt (I := I) alpha DY' s) s := by
      simpa only [DY', g] using hDY'diff
    exact hDY.sub hDY'
  have hDsubDiff : DifferentiableAt Real
      (chartRepAt (I := I) alpha Dsub s) s := by
    exact hDtarget.congr_of_eventuallyEq
      (chartRepAt_eventuallyEq_of_eventuallyEq (I := I) alpha hDev)
  have hD : covDerivAlong (I := I) g alpha (fun r ↦ Y r - Y' r) s =
      covDerivAlong (I := I) g alpha Y s -
        covDerivAlong (I := I) g alpha Y' s := by
    exact hDev.eq_of_nhds
  have hD2lin : covDerivAlong (I := I) g alpha
        (fun r ↦ DY r - DY' r) s =
      covDerivAlong (I := I) g alpha DY s -
        covDerivAlong (I := I) g alpha DY' s := by
    have hDY : DifferentiableAt Real (chartRepAt (I := I) alpha DY s) s := by
      simpa only [DY, g] using hDYdiff
    have hDY' : DifferentiableAt Real (chartRepAt (I := I) alpha DY' s) s := by
      simpa only [DY', g] using hDY'diff
    have hneg : DifferentiableAt Real
        (chartRepAt (I := I) alpha (fun r ↦ (-1 : Real) • DY' r) s) s := by
      rw [chartRepAt_smul]
      exact hDY'.const_smul (-1 : Real)
    rw [show (fun r ↦ DY r - DY' r) =
        fun r ↦ DY r + (-1 : Real) • DY' r by
      funext r
      module]
    rw [covDerivAlong_add (I := I) g alpha DY
      (fun r ↦ (-1 : Real) • DY' r) s hDY hneg,
      covDerivAlong_smul]
    module
  have hD2 : covDerivAlong (I := I) g alpha Dsub s =
      covDerivAlong (I := I) g alpha DY s -
        covDerivAlong (I := I) g alpha DY' s :=
    (covDerivAlong_congr_of_eventuallyEq (I := I) g alpha hDev).trans hD2lin
  refine ⟨halpha, hsubDiff, ?_, ?_⟩
  · simpa only [Dsub, g] using hDsubDiff
  · intro W
    have hpair := lRegularizedJacobiPair_sub (I := I) S T alpha Y Y' s W
      (by simpa only [g] using hD) (by simpa only [Dsub, DY, DY', g] using hD2)
    rw [hpair, hYeq W, hY'eq W, sub_self]

omit [InnerProductSpace Real E] [NeZero (Module.finrank Real E)]
  [SigmaCompactSpace M] in
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem lRegularizedJacobiVelocity_diff
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S) (T : Real)
    (alpha : Real → M) (Y : ∀ r, TangentSpace I (alpha r))
    (s : Real) (ht : T - s ^ 2 ∈ D.regular)
    (halpha : ∀ᶠ r in nhds s,
      MDifferentiableAt (modelWithCornersSelf Real Real) I alpha r)
    (hY : DifferentiableAt Real
      (chartRepAt (I := I) alpha Y s) s)
    (hA : DifferentiableAt Real
      (chartRepAt (I := I) alpha
        (fun r ↦ lVelocity (I := I) alpha r) s) s)
    (hZ : DifferentiableAt Real
      (chartRepAt (I := I) alpha
        (fun r ↦ covDerivAlong (I := I)
          (S.base.metric (T - s ^ 2)) alpha Y r) s) s) :
    DifferentiableAt Real
      (chartRepAt (I := I) alpha
        (fun r ↦ covDerivAlong (I := I)
          (S.base.metric (T - r ^ 2)) alpha Y r) s) s := by
  let q := S.base.metric (T - s ^ 2)
  let A : ∀ r, TangentSpace I (alpha r) :=
    fun r ↦ lVelocity (I := I) alpha r
  let P : ∀ r, TangentSpace I (alpha r) := fun r ↦
    covDerivAlong (I := I) (S.base.metric (T - r ^ 2)) alpha Y r
  let Z : ∀ r, TangentSpace I (alpha r) := fun r ↦
    covDerivAlong (I := I) q alpha Y r
  let C : ∀ r, TangentSpace I (alpha r) := fun r ↦
    CovariantDerivative.difference
      (metricCov (I := I) (S.base.metric (T - r ^ 2)))
      (metricCov (I := I) q) (alpha r) (Y r) (A r)
  have hC : DifferentiableAt Real
      (chartRepAt (I := I) alpha C s) s := by
    simpa only [C, q, A] using
      connBack_vec_sq (I := I) S hS T alpha A Y s ht
        halpha.self_of_nhds (by simpa only [A] using hA)
        hY
  have hPZ : P =ᶠ[nhds s] fun r ↦ Z r + C r := by
    filter_upwards [halpha] with r halpha_r
    have hdiff := covAlong_diff (I := I)
      (S.base.metric (T - r ^ 2)) q alpha Y r halpha_r
    have hdiff' : P r - Z r = C r := by
      simpa only [P, Z, C, A, lVelocity] using hdiff
    exact (sub_eq_iff_eq_add.mp hdiff').trans (add_comm _ _)
  have hsum : DifferentiableAt Real
      (chartRepAt (I := I) alpha (fun r ↦ Z r + C r) s) s := by
    rw [chartRepAt_add]
    have hZ' : DifferentiableAt Real
        (chartRepAt (I := I) alpha Z s) s := by
      simpa only [Z, q] using hZ
    exact hZ'.add hC
  have hP : DifferentiableAt Real
      (chartRepAt (I := I) alpha P s) s :=
    hsum.congr_of_eventuallyEq
      (chartRepAt_eventuallyEq_of_eventuallyEq (I := I) alpha hPZ)
  simpa only [P] using hP

omit [InnerProductSpace Real E] [NeZero (Module.finrank Real E)]
  [SigmaCompactSpace M] in
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem lRegularizedJacobi_dyn_eq
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S) (T : Real)
    (alpha : Real → M) (Y : ∀ r, TangentSpace I (alpha r))
    (s : Real) (ht : T - s ^ 2 ∈ D.regular)
    (halpha : ∀ᶠ r in nhds s,
      MDifferentiableAt (modelWithCornersSelf Real Real) I alpha r)
    (hA : DifferentiableAt Real
      (chartRepAt (I := I) alpha
        (fun r ↦ lVelocity (I := I) alpha r) s) s)
    (hY : DifferentiableAt Real
      (chartRepAt (I := I) alpha Y s) s)
    (hZ : DifferentiableAt Real
      (chartRepAt (I := I) alpha
        (fun r ↦ covDerivAlong (I := I)
          (S.base.metric (T - s ^ 2)) alpha Y r) s) s)
    (W : TangentSpace I (alpha s)) :
    let q := S.base.metric (T - s ^ 2)
    let A := lVelocity (I := I) alpha s
    let P : ∀ r, TangentSpace I (alpha r) := fun r ↦
      covDerivAlong (I := I) (S.base.metric (T - r ^ 2)) alpha Y r
    let N := totalNabla0SFun (𝕜 := Real) (I := I) 2
      (S.base.connection (T - s ^ 2)) (S.ricci (T - s ^ 2)) (alpha s)
    q.inner (alpha s)
        (covDerivAlong (I := I) q alpha P s) W =
      lRegularizedJacobiPair S T alpha Y s W -
        S.base.rm04 (T - s ^ 2) (alpha s) (vec4 (Y s) A A W) +
        2 * s ^ 2 *
          hessianSec (I := I) (S.base.connection (T - s ^ 2))
            (metricCov_smooth (I := I) q) (S.scalar (T - s ^ 2))
            (scalarSmoothOfSolution (I := I) S (T - s ^ 2)) (alpha s)
            (vec2 (Y s) W) -
        4 * s * S.ricciAt (T - s ^ 2) (alpha s) (vec2 (P s) W) +
        2 * s * N (vec3 A (Y s) W) -
        2 * s * N (vec3 (Y s) A W) -
        2 * s * N (vec3 W A (Y s)) := by
  let q := S.base.metric (T - s ^ 2)
  let A : ∀ r, TangentSpace I (alpha r) :=
    fun r ↦ lVelocity (I := I) alpha r
  let P : ∀ r, TangentSpace I (alpha r) := fun r ↦
    covDerivAlong (I := I) (S.base.metric (T - r ^ 2)) alpha Y r
  let Z : ∀ r, TangentSpace I (alpha r) := fun r ↦
    covDerivAlong (I := I) q alpha Y r
  have halpha_s := halpha.self_of_nhds
  have hYdiff := hY
  have hZdiff : DifferentiableAt Real
      (chartRepAt (I := I) alpha Z s) s := by
    simpa only [Z, q] using hZ
  have hPdiff : DifferentiableAt Real
      (chartRepAt (I := I) alpha P s) s := by
    simpa only [P] using lRegularizedJacobiVelocity_diff (I := I) S hS T alpha Y s ht
      halpha hYdiff hA hZ
  have hPZ : P s = Z s := by
    rfl
  obtain ⟨Wb, hWs, hWdiff⟩ :=
    lRegularized_test_field (I := I) alpha s halpha_s.continuousAt W
  have hchart : DifferentiableAt Real
      (chartCurve (I := I) (alpha s) alpha) s := by
    change DifferentiableAt Real (extChartAt I (alpha s) ∘ alpha) s
    exact mdifferentiableAt_iff_differentiableAt.mp
      (mdifferentiableAt_iff_target.mp halpha_s).2
  have hmetricP :=
    metric_compat_hasDerivAt_inner_of_chartCurveDeriv
      (I := I) q alpha P Wb s halpha_s.continuousAt hchart hPdiff hWdiff
  have hmetricZ :=
    metric_compat_hasDerivAt_inner_of_chartCurveDeriv
      (I := I) q alpha Z Wb s halpha_s.continuousAt hchart hZdiff hWdiff
  let N := totalNabla0SFun (𝕜 := Real) (I := I) 2
    (S.base.connection (T - s ^ 2)) (S.ricci (T - s ^ 2)) (alpha s)
  let C : Real := (2 * s) *
    (N (vec3 (A s) (Y s) (Wb s)) +
      N (vec3 (Y s) (A s) (Wb s)) -
      N (vec3 (Wb s) (A s) (Y s)))
  have hconn : HasDerivAt
      (fun r : Real ↦ q.inner (alpha r)
        (CovariantDerivative.difference
          (metricCov (I := I) (S.base.metric (T - r ^ 2)))
          (metricCov (I := I) q) (alpha r) (Y r) (A r))
        (Wb r)) C s := by
    simpa only [q, C, N, A] using
      connBack_along_sq (I := I) S hS T alpha A Y Wb s ht halpha_s
        (by simpa only [A] using hA) hYdiff hWdiff
  have hscalar :
      (fun r : Real ↦ q.inner (alpha r)
        (CovariantDerivative.difference
          (metricCov (I := I) (S.base.metric (T - r ^ 2)))
          (metricCov (I := I) q) (alpha r) (Y r) (A r))
        (Wb r)) =ᶠ[nhds s]
      fun r : Real ↦
        q.inner (alpha r) (P r) (Wb r) -
          q.inner (alpha r) (Z r) (Wb r) := by
    filter_upwards [halpha] with r halpha_r
    have hdiff := covAlong_diff (I := I)
      (S.base.metric (T - r ^ 2)) q alpha Y r halpha_r
    have hdiff' : P r - Z r =
        CovariantDerivative.difference
          (metricCov (I := I) (S.base.metric (T - r ^ 2)))
          (metricCov (I := I) q) (alpha r) (Y r) (A r) := by
      simpa only [P, Z, A, lVelocity] using hdiff
    rw [← hdiff']
    rw [ContinuousLinearMap.map_sub, sub_apply]
  have hmetric := (hmetricP.sub hmetricZ).congr_of_eventuallyEq hscalar
  have huniq := hmetric.unique hconn
  have hD2 :
      q.inner (alpha s) (covDerivAlong (I := I) q alpha Z s) (Wb s) =
        q.inner (alpha s) (covDerivAlong (I := I) q alpha P s) (Wb s) - C := by
    rw [hPZ] at huniq
    linarith
  have hD2W :
      q.inner (alpha s) (covDerivAlong (I := I) q alpha Z s) W =
        q.inner (alpha s) (covDerivAlong (I := I) q alpha P s) W -
          (2 * s) *
            (N (vec3 (A s) (Y s) W) +
              N (vec3 (Y s) (A s) W) -
              N (vec3 W (A s) (Y s))) := by
    simpa only [hWs, C] using hD2
  unfold lRegularizedJacobiPair
  dsimp only
  rw [q.symm (alpha s) W
      (covDerivAlong (I := I) q alpha Z s)]
  rw [hD2W]
  rw [show covDerivAlong (I := I) (S.base.metric (T - s ^ 2)) alpha Y s =
      P s by rfl]
  dsimp only [q, A, P, N]
  ring

omit [InnerProductSpace Real E] [NeZero (Module.finrank Real E)]
  [SigmaCompactSpace M] in
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem lRegularizedJacobi_dyn
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S) (T : Real)
    (alpha : Real → M) (Y : ∀ r, TangentSpace I (alpha r))
    (s : Real) (ht : T - s ^ 2 ∈ D.regular)
    (halpha : ∀ᶠ r in nhds s,
      MDifferentiableAt (modelWithCornersSelf Real Real) I alpha r)
    (hA : DifferentiableAt Real
      (chartRepAt (I := I) alpha
        (fun r ↦ lVelocity (I := I) alpha r) s) s)
    (hY : HasLRegularizedJacobiAt S T alpha Y s)
    (W : TangentSpace I (alpha s)) :
    let q := S.base.metric (T - s ^ 2)
    let A := lVelocity (I := I) alpha s
    let P : ∀ r, TangentSpace I (alpha r) := fun r ↦
      covDerivAlong (I := I) (S.base.metric (T - r ^ 2)) alpha Y r
    let N := totalNabla0SFun (𝕜 := Real) (I := I) 2
      (S.base.connection (T - s ^ 2)) (S.ricci (T - s ^ 2)) (alpha s)
    q.inner (alpha s)
        (covDerivAlong (I := I) q alpha P s) W =
      -S.base.rm04 (T - s ^ 2) (alpha s) (vec4 (Y s) A A W) +
        2 * s ^ 2 *
          hessianSec (I := I) (S.base.connection (T - s ^ 2))
            (metricCov_smooth (I := I) q) (S.scalar (T - s ^ 2))
            (scalarSmoothOfSolution (I := I) S (T - s ^ 2)) (alpha s)
            (vec2 (Y s) W) -
        4 * s * S.ricciAt (T - s ^ 2) (alpha s) (vec2 (P s) W) +
        2 * s * N (vec3 A (Y s) W) -
        2 * s * N (vec3 (Y s) A W) -
        2 * s * N (vec3 W A (Y s)) := by
  have h := lRegularizedJacobi_dyn_eq (I := I) S hS T alpha Y s ht halpha hA
    hY.2.1 hY.2.2.1 W
  rw [hY.2.2.2 W] at h
  simpa only [zero_sub] using h

omit [InnerProductSpace Real E] [NeZero (Module.finrank Real E)]
  [SigmaCompactSpace M] in
theorem lRegularizedEnergy_deriv
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S) (T : Real)
    (alpha : Real → M) (Y : ∀ r, TangentSpace I (alpha r))
    (s : Real) (ht : T - s ^ 2 ∈ D.regular)
    (halpha : ∀ᶠ r in nhds s,
      MDifferentiableAt (modelWithCornersSelf Real Real) I alpha r)
    (hA : DifferentiableAt Real
      (chartRepAt (I := I) alpha
        (fun r ↦ lVelocity (I := I) alpha r) s) s)
    (hY : HasLRegularizedJacobiAt S T alpha Y s) :
    let q := S.base.metric (T - s ^ 2)
    let A := lVelocity (I := I) alpha s
    let P : ∀ r, TangentSpace I (alpha r) := fun r ↦
      covDerivAlong (I := I) (S.base.metric (T - r ^ 2)) alpha Y r
    let N := totalNabla0SFun (𝕜 := Real) (I := I) 2
      (S.base.connection (T - s ^ 2)) (S.ricci (T - s ^ 2)) (alpha s)
    HasDerivAt (lRegularizedEnergy S T alpha Y)
      (2 * q.inner (alpha s) (Y s) (P s) +
        4 * s * S.ricciAt (T - s ^ 2) (alpha s) (vec2 (Y s) (Y s)) -
        2 * S.base.rm04 (T - s ^ 2) (alpha s) (vec4 (Y s) A A (P s)) +
        4 * s ^ 2 *
          hessianSec (I := I) (S.base.connection (T - s ^ 2))
            (metricCov_smooth (I := I) q) (S.scalar (T - s ^ 2))
            (scalarSmoothOfSolution (I := I) S (T - s ^ 2)) (alpha s)
            (vec2 (Y s) (P s)) -
        4 * s * S.ricciAt (T - s ^ 2) (alpha s) (vec2 (P s) (P s)) +
        4 * s * N (vec3 A (Y s) (P s)) -
        4 * s * N (vec3 (Y s) A (P s)) -
        4 * s * N (vec3 (P s) A (Y s))) s := by
  let q := S.base.metric (T - s ^ 2)
  let A : ∀ r, TangentSpace I (alpha r) :=
    fun r ↦ lVelocity (I := I) alpha r
  let P : ∀ r, TangentSpace I (alpha r) := fun r ↦
    covDerivAlong (I := I) (S.base.metric (T - r ^ 2)) alpha Y r
  let N := totalNabla0SFun (𝕜 := Real) (I := I) 2
    (S.base.connection (T - s ^ 2)) (S.ricci (T - s ^ 2)) (alpha s)
  have halpha_s := halpha.self_of_nhds
  have hYdiff := hY.2.1
  have hPdiff : DifferentiableAt Real
      (chartRepAt (I := I) alpha P s) s := by
    simpa only [P] using lRegularizedJacobiVelocity_diff (I := I) S hS T alpha Y s ht
      halpha hYdiff hA hY.2.2.1
  have hYinner := lRegularizedInner_deriv (I := I) S hS T alpha Y Y s ht
    halpha_s hYdiff hYdiff
  have hPinner := lRegularizedInner_deriv (I := I) S hS T alpha P P s ht
    halpha_s hPdiff hPdiff
  have hdyn :
      q.inner (alpha s) (covDerivAlong (I := I) q alpha P s) (P s) =
        -S.base.rm04 (T - s ^ 2) (alpha s) (vec4 (Y s) (A s) (A s) (P s)) +
          2 * s ^ 2 *
            hessianSec (I := I) (S.base.connection (T - s ^ 2))
              (metricCov_smooth (I := I) q) (S.scalar (T - s ^ 2))
              (scalarSmoothOfSolution (I := I) S (T - s ^ 2)) (alpha s)
              (vec2 (Y s) (P s)) -
          4 * s * S.ricciAt (T - s ^ 2) (alpha s) (vec2 (P s) (P s)) +
          2 * s * N (vec3 (A s) (Y s) (P s)) -
          2 * s * N (vec3 (Y s) (A s) (P s)) -
          2 * s * N (vec3 (P s) (A s) (Y s)) := by
    simpa only [q, A, P, N] using
      lRegularizedJacobi_dyn (I := I) S hS T alpha Y s ht halpha hA hY (P s)
  have hsum := hYinner.add hPinner
  apply hsum.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun r ↦ rfl) |>.congr_deriv
  rw [show covDerivAlong (I := I) (S.base.metric (T - s ^ 2)) alpha Y s =
      P s by rfl]
  rw [q.symm (alpha s) (P s) (Y s)]
  rw [q.symm (alpha s) (P s) (covDerivAlong (I := I) q alpha P s)]
  rw [hdyn]
  dsimp only [q, A, P, N]
  ring

private noncomputable def lCovLast2
    {x : M} (B : Tensor0SSpace 2 I x)
    (X : TangentSpace I x) : Module.Dual Real (TangentSpace I x) :=
  cotangentToDual (I := I)
    (tensor0SCurry (I := I) (𝕜 := Real) (M := M) 1 x B X)

omit [InnerProductSpace Real E] [FiniteDimensional Real E]
  [NeZero (Module.finrank Real E)] [I.Boundaryless] [T2Space M]
  [SigmaCompactSpace M] in
private theorem lCovLast2_apply
    {x : M} (B : Tensor0SSpace 2 I x)
    (X W : TangentSpace I x) :
    lCovLast2 (I := I) B X W = B (vec2 X W) := by
  rw [lCovLast2, cotangentToDual_apply, tensor0S_curry_one_apply]
  rfl

private noncomputable def lCovLast3
    {x : M} (C : Tensor0SSpace 3 I x)
    (X Y : TangentSpace I x) : Module.Dual Real (TangentSpace I x) :=
  lCovLast2 (I := I)
    (tensor0SCurry (I := I) (𝕜 := Real) (M := M) 2 x C X) Y

omit [InnerProductSpace Real E] [FiniteDimensional Real E]
  [NeZero (Module.finrank Real E)] [I.Boundaryless] [T2Space M]
  [SigmaCompactSpace M] in
private theorem lCovLast3_apply
    {x : M} (C : Tensor0SSpace 3 I x)
    (X Y W : TangentSpace I x) :
    lCovLast3 (I := I) C X Y W = C (vec3 X Y W) := by
  rw [lCovLast3, lCovLast2_apply, tensor0S_curry_apply_cons]
  congr 1
  funext i
  fin_cases i <;> rfl

private noncomputable def lCovLast4
    {x : M} (R : Tensor0SSpace 4 I x)
    (X Y Z : TangentSpace I x) : Module.Dual Real (TangentSpace I x) :=
  lCovLast3 (I := I)
    (tensor0SCurry (I := I) (𝕜 := Real) (M := M) 3 x R X) Y Z

omit [InnerProductSpace Real E] [FiniteDimensional Real E]
  [NeZero (Module.finrank Real E)] [I.Boundaryless] [T2Space M]
  [SigmaCompactSpace M] in
private theorem lCovLast4_apply
    {x : M} (R : Tensor0SSpace 4 I x)
    (X Y Z W : TangentSpace I x) :
    lCovLast4 (I := I) R X Y Z W = R (vec4 X Y Z W) := by
  rw [lCovLast4, lCovLast3_apply, tensor0S_curry_apply_cons]
  congr 1
  funext i
  fin_cases i <;> rfl

private noncomputable def lCovFirst3
    {x : M} (N : Tensor0SSpace 3 I x)
    (A Y : TangentSpace I x) : Module.Dual Real (TangentSpace I x) :=
  lCovLast3 (I := I)
    (Tensor0SSpace.domDomCongr N
      (Equiv.swap (0 : Fin 3) (2 : Fin 3))) Y A

omit [InnerProductSpace Real E] [FiniteDimensional Real E]
  [NeZero (Module.finrank Real E)] [I.Boundaryless] [T2Space M]
  [SigmaCompactSpace M] in
private theorem lCovFirst3_apply
    {x : M} (N : Tensor0SSpace 3 I x)
    (A Y W : TangentSpace I x) :
    lCovFirst3 (I := I) N A Y W = N (vec3 W A Y) := by
  rw [lCovFirst3, lCovLast3_apply, Tensor0SSpace.domDomCongr_apply]
  change N (fun i ↦ vec3 Y A W ((Equiv.swap (0 : Fin 3) (2 : Fin 3)) i)) = _
  congr 1
  funext i
  fin_cases i <;> rfl

noncomputable def lRegularizedJacobiCov
    (S : SolutionOn (I := I) (M := M) D) (T s : Real) (x : M)
    (Y A P : TangentSpace I x) : Module.Dual Real (TangentSpace I x) :=
  let t := T - s ^ 2
  let q := S.base.metric t
  let Hs := hessianSec (I := I) (S.base.connection t)
    (metricCov_smooth (I := I) q) (S.scalar t)
    (scalarSmoothOfSolution (I := I) S t) x
  let N := totalNabla0SFun (𝕜 := Real) (I := I) 2
    (S.base.connection t) (S.ricci t) x
  (-lCovLast4 (I := I) (S.base.rm04 t x) Y A A +
    (2 * s ^ 2) • lCovLast2 (I := I) Hs Y -
    (4 * s) • lCovLast2 (I := I) (S.ricciAt t x) P +
    (2 * s) • lCovLast3 (I := I) N A Y -
    (2 * s) • lCovLast3 (I := I) N Y A -
    (2 * s) • lCovFirst3 (I := I) N A Y)

omit [InnerProductSpace Real E] [NeZero (Module.finrank Real E)]
  [I.Boundaryless] [SigmaCompactSpace M] in
@[simp] theorem lRegularizedJacobiCov_apply
    (S : SolutionOn (I := I) (M := M) D) (T s : Real) (x : M)
    (Y A P W : TangentSpace I x) :
    lRegularizedJacobiCov S T s x Y A P W =
      -S.base.rm04 (T - s ^ 2) x (vec4 Y A A W) +
        2 * s ^ 2 *
          hessianSec (I := I) (S.base.connection (T - s ^ 2))
            (metricCov_smooth (I := I) (S.base.metric (T - s ^ 2)))
            (S.scalar (T - s ^ 2))
            (scalarSmoothOfSolution (I := I) S (T - s ^ 2)) x (vec2 Y W) -
        4 * s * S.ricciAt (T - s ^ 2) x (vec2 P W) +
        2 * s * totalNabla0SFun (𝕜 := Real) (I := I) 2
          (S.base.connection (T - s ^ 2)) (S.ricci (T - s ^ 2)) x
          (vec3 A Y W) -
        2 * s * totalNabla0SFun (𝕜 := Real) (I := I) 2
          (S.base.connection (T - s ^ 2)) (S.ricci (T - s ^ 2)) x
          (vec3 Y A W) -
        2 * s * totalNabla0SFun (𝕜 := Real) (I := I) 2
          (S.base.connection (T - s ^ 2)) (S.ricci (T - s ^ 2)) x
          (vec3 W A Y) := by
  simp only [lRegularizedJacobiCov, lCovLast2_apply, lCovLast3_apply,
    lCovLast4_apply, lCovFirst3_apply, LinearMap.add_apply,
    LinearMap.sub_apply, LinearMap.neg_apply, LinearMap.smul_apply, smul_eq_mul]

noncomputable def lRegularizedJacobiForce
    (S : SolutionOn (I := I) (M := M) D) (T s : Real) (x : M)
    (Y A P : TangentSpace I x) : TangentSpace I x :=
  metricSharp (I := I) (S.base.metric (T - s ^ 2)) x
    (lRegularizedJacobiCov S T s x Y A P)

private noncomputable def lFix2LM
    {x : M} (X : TangentSpace I x) :
    Tensor0SSpace 2 I x →ₗ[Real] Module.Dual Real (TangentSpace I x) :=
  { toFun := fun B ↦ lCovLast2 (I := I) B X
    map_add' := by
      intro B C
      ext W
      simp only [lCovLast2_apply, Tensor0SSpace.add_apply, LinearMap.add_apply]
    map_smul' := by
      intro c B
      ext W
      simp only [lCovLast2_apply, Tensor0SSpace.smul_apply,
        LinearMap.smul_apply, smul_eq_mul]
      simp }

private noncomputable def lFix3LM
    {x : M} (X Y : TangentSpace I x) :
    Tensor0SSpace 3 I x →ₗ[Real] Module.Dual Real (TangentSpace I x) :=
  { toFun := fun C ↦ lCovLast3 (I := I) C X Y
    map_add' := by
      intro B C
      ext W
      simp only [lCovLast3_apply, Tensor0SSpace.add_apply, LinearMap.add_apply]
    map_smul' := by
      intro c B
      ext W
      simp only [lCovLast3_apply, Tensor0SSpace.smul_apply,
        LinearMap.smul_apply, smul_eq_mul]
      simp }

private noncomputable def lRegularizedJacobiCovLM
    (S : SolutionOn (I := I) (M := M) D) (T s : Real) (x : M)
    (A : TangentSpace I x) :
    (TangentSpace I x × TangentSpace I x) →ₗ[Real]
      Module.Dual Real (TangentSpace I x) :=
  let t := T - s ^ 2
  let Hs := hessianSec (I := I) (S.base.connection t)
    (metricCov_smooth (I := I) (S.base.metric t)) (S.scalar t)
    (scalarSmoothOfSolution (I := I) S t) x
  let N := totalNabla0SFun (𝕜 := Real) (I := I) 2
    (S.base.connection t) (S.ricci t) x
  let toDual := cotangentToDualLinear (I := I) (x := x)
  let curvY := (lFix3LM (I := I) A A).comp
    ((tensor0SCurry (I := I) (𝕜 := Real) (M := M) 3 x
      (S.base.rm04 t x)).toLinearMap)
  let hessY := toDual.comp
    ((tensor0SCurry (I := I) (𝕜 := Real) (M := M) 1 x Hs).toLinearMap)
  let ricP := toDual.comp
    ((tensor0SCurry (I := I) (𝕜 := Real) (M := M) 1 x
      (S.ricciAt t x)).toLinearMap)
  let nabAY := toDual.comp
    ((tensor0SCurry (I := I) (𝕜 := Real) (M := M) 1 x
      ((tensor0SCurry (I := I) (𝕜 := Real) (M := M) 2 x N) A)).toLinearMap)
  let nabYA := (lFix2LM (I := I) A).comp
    ((tensor0SCurry (I := I) (𝕜 := Real) (M := M) 2 x N).toLinearMap)
  let nabWA := (lFix2LM (I := I) A).comp
    ((tensor0SCurry (I := I) (𝕜 := Real) (M := M) 2 x
      (Tensor0SSpace.domDomCongr N
        (Equiv.swap (0 : Fin 3) (2 : Fin 3)))).toLinearMap)
  ((-curvY + (2 * s ^ 2) • hessY + (2 * s) • nabAY -
      (2 * s) • nabYA - (2 * s) • nabWA).comp
      (LinearMap.fst Real (TangentSpace I x) (TangentSpace I x))) +
    (-(4 * s) • ricP).comp
      (LinearMap.snd Real (TangentSpace I x) (TangentSpace I x))

omit [InnerProductSpace Real E] [NeZero (Module.finrank Real E)]
  [I.Boundaryless] [SigmaCompactSpace M] in
private theorem lRegularizedJacobiCovLM_apply
    (S : SolutionOn (I := I) (M := M) D) (T s : Real) (x : M)
    (A Y P : TangentSpace I x) :
    lRegularizedJacobiCovLM (I := I) S T s x A (Y, P) =
      lRegularizedJacobiCov S T s x Y A P := by
  ext W
  simp [lRegularizedJacobiCovLM, lRegularizedJacobiCov, lFix2LM, lFix3LM,
    lCovLast2, lCovLast3, lCovLast4, lCovFirst3,
    LinearMap.add_apply, LinearMap.sub_apply, LinearMap.neg_apply,
    LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.fst_apply,
    LinearMap.snd_apply, smul_eq_mul]
  ring

noncomputable def lRegularizedForceTan
    (S : SolutionOn (I := I) (M := M) D) (T s : Real) (x : M)
    (A : TangentSpace I x) :
    (TangentSpace I x × TangentSpace I x) →L[Real] TangentSpace I x :=
  LinearMap.toContinuousLinearMap
    ((metricFlatMap (I := I) (S.base.metric (T - s ^ 2)) x).symm.toLinearMap.comp
      (lRegularizedJacobiCovLM (I := I) S T s x A))

omit [InnerProductSpace Real E] [NeZero (Module.finrank Real E)]
  [I.Boundaryless] [SigmaCompactSpace M] in
@[simp] theorem lRegularizedForceTan_apply
    (S : SolutionOn (I := I) (M := M) D) (T s : Real) (x : M)
    (A Y P : TangentSpace I x) :
    lRegularizedForceTan S T s x A (Y, P) = lRegularizedJacobiForce S T s x Y A P := by
  change metricSharp (I := I) (S.base.metric (T - s ^ 2)) x
      (lRegularizedJacobiCovLM (I := I) S T s x A (Y, P)) = _
  rw [lRegularizedJacobiCovLM_apply]
  rfl

noncomputable def lRegularizedForceChart
    (S : SolutionOn (I := I) (M := M) D) (T s : Real) (x0 x : M)
    (A : TangentSpace I x) : (E × E) →L[Real] E :=
  (trivToE (I := I) x0 x).comp
    ((lRegularizedForceTan S T s x A).comp
      ((trivFromE (I := I) x0 x).prodMap (trivFromE (I := I) x0 x)))

omit [InnerProductSpace Real E] [NeZero (Module.finrank Real E)]
  [I.Boundaryless] [SigmaCompactSpace M] in
@[simp] theorem lRegularizedForceChart_apply
    (S : SolutionOn (I := I) (M := M) D) (T s : Real) (x0 x : M)
    (A : TangentSpace I x) (Y P : E) :
    lRegularizedForceChart S T s x0 x A (Y, P) =
      trivToE (I := I) x0 x
        (lRegularizedJacobiForce S T s x (trivFromE (I := I) x0 x Y) A
          (trivFromE (I := I) x0 x P)) := by
  change trivToE (I := I) x0 x
      (lRegularizedForceTan S T s x A
        (trivFromE (I := I) x0 x Y, trivFromE (I := I) x0 x P)) = _
  rw [lRegularizedForceTan_apply]

noncomputable def lRegularizedJacobiCLM
    (S : SolutionOn (I := I) (M := M) D) (T s : Real) (x0 x : M)
    (A : TangentSpace I x) (a u : E) : (E × E) →L[Real] (E × E) :=
  let G := Geometry.Riemannian.AlongCurve.chartChristoffelContractionRightCLM
    (I := I) (S.base.metric (T - s ^ 2)) x0 a u
  ((ContinuousLinearMap.snd Real E E -
      G.comp (ContinuousLinearMap.fst Real E E)).prod
    (lRegularizedForceChart S T s x0 x A -
      G.comp (ContinuousLinearMap.snd Real E E)))

omit [InnerProductSpace Real E] [NeZero (Module.finrank Real E)]
  [I.Boundaryless] [SigmaCompactSpace M] in
@[simp] theorem lRegularizedJacobiCLM_apply
    (S : SolutionOn (I := I) (M := M) D) (T s : Real) (x0 x : M)
    (A : TangentSpace I x) (a u : E) (Z : E × E) :
    lRegularizedJacobiCLM S T s x0 x A a u Z =
      (Z.2 - Geometry.Riemannian.Geodesic.chartChristoffelContraction
          (I := I) (S.base.metric (T - s ^ 2)) x0 a Z.1 u,
        lRegularizedForceChart S T s x0 x A Z -
          Geometry.Riemannian.Geodesic.chartChristoffelContraction
            (I := I) (S.base.metric (T - s ^ 2)) x0 a Z.2 u) := by
  rfl

omit [InnerProductSpace Real E] [NeZero (Module.finrank Real E)]
  [SigmaCompactSpace M] in
theorem lRegularizedJacobi_dyn_vec
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S) (T : Real)
    (alpha : Real → M) (Y : ∀ r, TangentSpace I (alpha r))
    (s : Real) (ht : T - s ^ 2 ∈ D.regular)
    (halpha : ∀ᶠ r in nhds s,
      MDifferentiableAt (modelWithCornersSelf Real Real) I alpha r)
    (hA : DifferentiableAt Real
      (chartRepAt (I := I) alpha
        (fun r ↦ lVelocity (I := I) alpha r) s) s)
    (hY : HasLRegularizedJacobiAt S T alpha Y s) :
    let q := S.base.metric (T - s ^ 2)
    let A := lVelocity (I := I) alpha s
    let P : ∀ r, TangentSpace I (alpha r) := fun r ↦
      covDerivAlong (I := I) (S.base.metric (T - r ^ 2)) alpha Y r
    covDerivAlong (I := I) q alpha P s =
      lRegularizedJacobiForce S T s (alpha s) (Y s) A (P s) := by
  let q := S.base.metric (T - s ^ 2)
  let A := lVelocity (I := I) alpha s
  let P : ∀ r, TangentSpace I (alpha r) := fun r ↦
    covDerivAlong (I := I) (S.base.metric (T - r ^ 2)) alpha Y r
  apply metricFlatLinear_injective (I := I) q (alpha s)
  ext W
  rw [metricFlatLinear_apply, metricFlatLinear_apply]
  rw [lRegularizedJacobiForce, inner_metricSharp, lRegularizedJacobiCov_apply]
  simpa only [q, A, P] using
    lRegularizedJacobi_dyn (I := I) S hS T alpha Y s ht halpha hA hY W

omit [InnerProductSpace Real E] in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
theorem lRegularizedJacobi_state
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S) (T : Real) (x0 : M)
    (alpha : Real → M) (Y : ∀ r, TangentSpace I (alpha r))
    (s : Real) (ht : T - s ^ 2 ∈ D.regular)
    (hsrc : alpha s ∈ (chartAt H x0).source)
    (halpha : ∀ᶠ r in nhds s,
      MDifferentiableAt (modelWithCornersSelf Real Real) I alpha r)
    (hA : DifferentiableAt Real
      (chartRepAt (I := I) alpha
        (fun r ↦ lVelocity (I := I) alpha r) s) s)
    (hY : HasLRegularizedJacobiAt S T alpha Y s) :
    let q := S.base.metric (T - s ^ 2)
    let A : ∀ r, TangentSpace I (alpha r) := fun r ↦
      lVelocity (I := I) alpha r
    let P : ∀ r, TangentSpace I (alpha r) := fun r ↦
      covDerivAlong (I := I) (S.base.metric (T - r ^ 2)) alpha Y r
    let y := chartRepAtBase (I := I) x0 alpha Y
    let a := chartRepAtBase (I := I) x0 alpha A
    let p := chartRepAtBase (I := I) x0 alpha P
    HasDerivAt (fun r ↦ (y r, p r))
      (p s - Geometry.Riemannian.Geodesic.chartChristoffelContraction (I := I) q x0
          (a s) (y s) (chartCurve (I := I) x0 alpha s),
        trivToE (I := I) x0 (alpha s)
            (lRegularizedJacobiForce S T s (alpha s) (Y s) (A s) (P s)) -
          Geometry.Riemannian.Geodesic.chartChristoffelContraction (I := I) q x0
            (a s) (p s) (chartCurve (I := I) x0 alpha s)) s := by
  let q := S.base.metric (T - s ^ 2)
  let A : ∀ r, TangentSpace I (alpha r) := fun r ↦
    lVelocity (I := I) alpha r
  let P : ∀ r, TangentSpace I (alpha r) := fun r ↦
    covDerivAlong (I := I) (S.base.metric (T - r ^ 2)) alpha Y r
  let y := chartRepAtBase (I := I) x0 alpha Y
  let a := chartRepAtBase (I := I) x0 alpha A
  let p := chartRepAtBase (I := I) x0 alpha P
  have halpha_s := halpha.self_of_nhds
  have hPdiff : DifferentiableAt Real
      (chartRepAt (I := I) alpha P s) s := by
    simpa only [P] using lRegularizedJacobiVelocity_diff (I := I) S hS T alpha Y s ht
      halpha hY.2.1 hA hY.2.2.1
  have hydiff : DifferentiableAt Real y s := by
    simpa only [y] using chartRep_base_diff (I := I) alpha Y s x0
      halpha_s hsrc hY.2.1
  have hpdiff : DifferentiableAt Real p s := by
    simpa only [p] using chartRep_base_diff (I := I) alpha P s x0
      halpha_s hsrc hPdiff
  have hqcoord : deriv (chartCurve (I := I) x0 alpha) s = a s := by
    have hcoord :=
      DifferentialGeometry.Geometry.Riemannian.MFDerivAlongCurve.chartCoord_mfderiv_along_curve_eq_fderiv_of_mdifferentiableAt
        (I := I) (M := M) halpha_s x0 hsrc
    rw [fderiv_apply_one_eq_deriv] at hcoord
    change deriv ((extChartAt I x0) ∘ alpha) s = a s
    simpa only [a, A, chartRepAtBase_apply, lVelocity] using hcoord.symm
  have hbase :
      alpha s ∈ (trivializationAt E (TangentSpace I) x0).baseSet := by
    rw [TangentBundle.trivializationAt_baseSet]
    exact hsrc
  have hYcov : chartCovDerivAlong (I := I) q x0 alpha y s = p s := by
    have hinv := covDeriv_chartAt (I := I) q alpha Y s x0
      halpha_s hsrc hY.2.1
    have hcoord := congrArg
      (fun V : TangentSpace I (alpha s) ↦ trivToE (I := I) x0 (alpha s) V) hinv
    change trivToE (I := I) x0 (alpha s)
        (trivFromE (I := I) x0 (alpha s)
          (chartCovDerivAlong (I := I) q x0 alpha y s)) =
      trivToE (I := I) x0 (alpha s)
        (covDerivAlong (I := I) q alpha Y s) at hcoord
    rw [trivToE_trivFromE (I := I) x0 hbase] at hcoord
    change chartCovDerivAlong (I := I) q x0 alpha y s = p s at hcoord
    exact hcoord
  have hDP : covDerivAlong (I := I) q alpha P s =
      lRegularizedJacobiForce S T s (alpha s) (Y s) (A s) (P s) := by
    simpa only [q, A, P] using
      lRegularizedJacobi_dyn_vec (I := I) S hS T alpha Y s ht halpha hA hY
  have hPcov : chartCovDerivAlong (I := I) q x0 alpha p s =
      trivToE (I := I) x0 (alpha s)
        (lRegularizedJacobiForce S T s (alpha s) (Y s) (A s) (P s)) := by
    have hinv := covDeriv_chartAt (I := I) q alpha P s x0
      halpha_s hsrc hPdiff
    have hcoord := congrArg
      (fun V : TangentSpace I (alpha s) ↦ trivToE (I := I) x0 (alpha s) V) hinv
    change trivToE (I := I) x0 (alpha s)
        (trivFromE (I := I) x0 (alpha s)
          (chartCovDerivAlong (I := I) q x0 alpha p s)) =
      trivToE (I := I) x0 (alpha s)
        (covDerivAlong (I := I) q alpha P s) at hcoord
    rw [trivToE_trivFromE (I := I) x0 hbase, hDP] at hcoord
    exact hcoord
  have hyderiv : deriv y s =
      p s - Geometry.Riemannian.Geodesic.chartChristoffelContraction (I := I) q x0
        (a s) (y s) (chartCurve (I := I) x0 alpha s) := by
    rw [chartCovDerivAlong_def, hqcoord] at hYcov
    rw [← hYcov]
    abel
  have hpderiv : deriv p s =
      trivToE (I := I) x0 (alpha s)
          (lRegularizedJacobiForce S T s (alpha s) (Y s) (A s) (P s)) -
        Geometry.Riemannian.Geodesic.chartChristoffelContraction (I := I) q x0
          (a s) (p s) (chartCurve (I := I) x0 alpha s) := by
    rw [chartCovDerivAlong_def, hqcoord] at hPcov
    rw [← hPcov]
    abel
  exact (hydiff.hasDerivAt.congr_deriv hyderiv).prodMk
    (hpdiff.hasDerivAt.congr_deriv hpderiv)

omit [InnerProductSpace Real E] in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
theorem lRegularizedJacobi_state_clm
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S) (T : Real) (x0 : M)
    (alpha : Real → M) (Y : ∀ r, TangentSpace I (alpha r))
    (s : Real) (ht : T - s ^ 2 ∈ D.regular)
    (hsrc : alpha s ∈ (chartAt H x0).source)
    (halpha : ∀ᶠ r in nhds s,
      MDifferentiableAt (modelWithCornersSelf Real Real) I alpha r)
    (hA : DifferentiableAt Real
      (chartRepAt (I := I) alpha
        (fun r ↦ lVelocity (I := I) alpha r) s) s)
    (hY : HasLRegularizedJacobiAt S T alpha Y s) :
    let A : ∀ r, TangentSpace I (alpha r) := fun r ↦
      lVelocity (I := I) alpha r
    let P : ∀ r, TangentSpace I (alpha r) := fun r ↦
      covDerivAlong (I := I) (S.base.metric (T - r ^ 2)) alpha Y r
    let y := chartRepAtBase (I := I) x0 alpha Y
    let a := chartRepAtBase (I := I) x0 alpha A
    let p := chartRepAtBase (I := I) x0 alpha P
    let z := fun r ↦ (y r, p r)
    HasDerivAt z
      (lRegularizedJacobiCLM S T s x0 (alpha s) (A s) (a s)
        (chartCurve (I := I) x0 alpha s) (z s)) s := by
  let q := S.base.metric (T - s ^ 2)
  let A : ∀ r, TangentSpace I (alpha r) := fun r ↦
    lVelocity (I := I) alpha r
  let P : ∀ r, TangentSpace I (alpha r) := fun r ↦
    covDerivAlong (I := I) (S.base.metric (T - r ^ 2)) alpha Y r
  let y := chartRepAtBase (I := I) x0 alpha Y
  let a := chartRepAtBase (I := I) x0 alpha A
  let p := chartRepAtBase (I := I) x0 alpha P
  let z := fun r ↦ (y r, p r)
  have hbase :
      alpha s ∈ (trivializationAt E (TangentSpace I) x0).baseSet := by
    rw [TangentBundle.trivializationAt_baseSet]
    exact hsrc
  have hstate : HasDerivAt z
      (p s - Geometry.Riemannian.Geodesic.chartChristoffelContraction
          (I := I) q x0 (a s) (y s) (chartCurve (I := I) x0 alpha s),
        trivToE (I := I) x0 (alpha s)
            (lRegularizedJacobiForce S T s (alpha s) (Y s) (A s) (P s)) -
          Geometry.Riemannian.Geodesic.chartChristoffelContraction
            (I := I) q x0 (a s) (p s)
              (chartCurve (I := I) x0 alpha s)) s := by
    simpa only [q, A, P, y, a, p, z] using
      lRegularizedJacobi_state (I := I) S hS T x0 alpha Y s ht hsrc halpha hA hY
  have hcoeff :
      lRegularizedJacobiCLM S T s x0 (alpha s) (A s) (a s)
          (chartCurve (I := I) x0 alpha s) (z s) =
        (p s - Geometry.Riemannian.Geodesic.chartChristoffelContraction
            (I := I) q x0 (a s) (y s) (chartCurve (I := I) x0 alpha s),
          trivToE (I := I) x0 (alpha s)
              (lRegularizedJacobiForce S T s (alpha s) (Y s) (A s) (P s)) -
            Geometry.Riemannian.Geodesic.chartChristoffelContraction
              (I := I) q x0 (a s) (p s)
                (chartCurve (I := I) x0 alpha s)) := by
    rw [lRegularizedJacobiCLM_apply, lRegularizedForceChart_apply]
    simp only [q, z, y, p, chartRepAtBase_apply]
    rw [trivFromE_trivToE (I := I) x0 hbase,
      trivFromE_trivToE (I := I) x0 hbase]
  exact hstate.congr_deriv hcoeff.symm

end normedSpaceCompatibility

end DifferentialGeometry.PDE.RicciFlow.Perelman
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Jacobi/Regularized.lean ======
