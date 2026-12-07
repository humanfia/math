-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Parabolic/CurvatureOperatorEvolution.lean, DifferentialGeometry/Geometry/Connection/Hessian/Map.lean, DifferentialGeometry/Geometry/Connection/Laplacian/CovariantTensor.lean, DifferentialGeometry/Geometry/Connection/MetricCompatibility/ExteriorEndomorphism.lean, DifferentialGeometry/Geometry/Connection/Laplacian/ExteriorEndomorphism.lean, DifferentialGeometry/Geometry/Connection/Laplacian/PullbackTensor.lean, DifferentialGeometry/Geometry/Connection/LeviCivita/Pullback.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Estimates/Uhlenbeck/MetricGauge.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Estimates/Uhlenbeck/CurvatureDerivative.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Estimates/Uhlenbeck/PulledCurvatureEvolution.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Estimates/Uhlenbeck/CurvatureOperatorEvolution.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Analysis.Parabolic.ExteriorSelfAdjointEvolution
import Submission.DG.Geometry.Curvature.DimensionThree.ExteriorReaction
import Submission.DG.Geometry.Curvature.CurvatureOperator.ExteriorSmooth
import Submission.DG.Geometry.Connection.Laplacian.VectorBundle
import Submission.DG.Geometry.Connection.TensorNabla.TotalHessian
import Submission.DG.Geometry.Operator.MetricTraceOrthonormalFrame
import Submission.DG.Geometry.Operator.CovariantTensor
import Submission.DG.Geometry.Connection.MetricCompatibility.ExteriorPower
import Submission.DG.Geometry.Connection.NormalSection
import Submission.DG.Geometry.Connection.Laplacian.Map
import Submission.DG.Geometry.Connection.TensorNabla.Alternating
import Submission.DG.Geometry.Connection.TensorNabla.Pullback
import Submission.DG.Geometry.Connection.MetricCompatibility.Multilinear
import Submission.DG.Geometry.Connection.LeviCivita.Defs
import Submission.DG.Bundle.Hom.Regularity
import Submission.DG.Geometry.Metric.Family.Uhlenbeck
import Submission.DG.Geometry.Metric.Family.Regularity.Pair
import Submission.DG.Geometry.Flow.RicciFlow.Solution.Basic
import Submission.DG.Geometry.Curvature.CurvatureOperator.Identities.Ricci
import Submission.DG.Geometry.Curvature.Metric.LeviCivita
import Submission.DG.Analysis.Calculus.Multilinear
import Submission.DG.Geometry.Flow.RicciFlow.Evolution.Curvature.Tensor
import Submission.DG.Geometry.Curvature.Algebraic.TensorMetric

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Parabolic/CurvatureOperatorEvolution.lean ======
section


set_option autoImplicit false

noncomputable section

open Bundle
open DifferentialGeometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Curvature.DimensionThree
open scoped Bundle Manifold ContDiff

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  [IsContMDiffRiemannianBundle I ∞ F V]

theorem IsMetricCompatible.hasDerivWithinAt_traceNormalizedCurvatureSelfAdjoint
    {cov : CovariantDerivative I F V} [ContMDiffCovariantDerivative cov ∞]
    (hc : cov.IsMetricCompatible) (g : SmoothRiemannianMetric I M)
    (T : ℝ → ∀ y, Bundle.continuousMultilinearMap ℝ 4 F V y)
    (hT : ∀ s y, IsAlgCurvForm (fun a b c d => T s y ![a, b, c, d]))
    (t : ℝ)
    (hTsmooth : ContMDiff I (I.prod 𝓘(ℝ, ContinuousMultilinearMap ℝ (fun _ : Fin 4 => F) ℝ)) ∞
      (fun y => TotalSpace.mk' (ContinuousMultilinearMap ℝ (fun _ : Fin 4 => F) ℝ) y (T t y)))
    (x : M) (J : Set ℝ) :
    letI : ∀ y, FiniteDimensional ℝ (V y) := fun y => VectorBundle.finiteDimensional ℝ F V y
    letI := Bundle.ExteriorPower.totalSpaceTopology F V 2
    letI := Bundle.ExteriorPower.fiberBundle F V 2
    letI := Bundle.ExteriorPower.vector_bundle F V 2
    letI := Bundle.ExteriorPower.contMDiffVectorBundle (IB := I) (n := ∞) F V 2
    letI := Bundle.ExteriorPower.isContMDiffRiemannianBundle (IB := I) (n := ∞) F V 2
    let P := selfAdjointSubbundle (I := I) (F := ⋀[ℝ]^2 F)
      (V := fun y => ⋀[ℝ]^2 (V y)) (n := ∞)
    letI := P.totalSpaceTopology
    letI := P.fiberBundle
    let A := fun s y => exteriorPower.traceNormalizedCurvatureEndomorphism (T s y) (hT s y)
    let R : ℝ → ∀ y, P.fiber y := fun s y =>
      exteriorPower.traceNormalizedCurvatureSelfAdjoint (T s y) (hT s y)
    let Q : P.fiber x := curvatureOperatorReactionSelfAdjoint3 (R t x)
    HasDerivWithinAt (fun s => A s x)
      (rawBundleEndomorphismConnLap g (cov.exteriorPower 2) (A t) x +
        (curvatureOperatorReactionEndomorphism3 (A t x).toLinearMap).toContinuousLinearMap) J t →
    HasDerivWithinAt (fun s => R s x)
      (rawBundleConnLap (F := Fin P.rank → ℝ) (V := fun y => P.fiber y) g
        ((cov.exteriorPower 2).selfAdjoint (F := ⋀[ℝ]^2 F)
          (V := fun y => ⋀[ℝ]^2 (V y)) (hc.exteriorPower 2)) (R t) x + Q) J t := by
  dsimp only
  let : ∀ y, FiniteDimensional ℝ (V y) := fun y => VectorBundle.finiteDimensional ℝ F V y
  let := Bundle.ExteriorPower.totalSpaceTopology F V 2
  let := Bundle.ExteriorPower.fiberBundle F V 2
  let := Bundle.ExteriorPower.vector_bundle F V 2
  let := Bundle.ExteriorPower.contMDiffVectorBundle (IB := I) (n := ∞) F V 2
  let := Bundle.ExteriorPower.isContMDiffRiemannianBundle (IB := I) (n := ∞) F V 2
  let P := selfAdjointSubbundle (I := I) (F := ⋀[ℝ]^2 F)
    (V := fun y => ⋀[ℝ]^2 (V y)) (n := ∞)
  let := P.totalSpaceTopology
  let := P.fiberBundle
  intro h
  let A := Bundle.ExteriorPower.traceNormalizedCurvatureSelfAdjointSection F V (T t) (hT t) hTsmooth
  exact hc.hasDerivWithinAt_exteriorPower_selfAdjoint (F := F) (V := V)
    g 2 (fun s y => exteriorPower.traceNormalizedCurvatureSelfAdjoint (T s y) (hT s y)) t
    A.contMDiff x (curvatureOperatorReactionSelfAdjoint3 (exteriorPower.traceNormalizedCurvatureSelfAdjoint
      (T t x) (hT t x))) J h

end CovariantDerivative
end
end
-- ====== end DifferentialGeometry/Analysis/Parabolic/CurvatureOperatorEvolution.lean ======

-- ====== begin DifferentialGeometry/Geometry/Connection/Hessian/Map.lean ======
section


set_option autoImplicit false

noncomputable section

open Bundle DifferentialGeometry
open DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff

namespace CovariantDerivative

theorem hessian_map
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
    [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
    [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
    [∀ x, ContinuousSMul ℝ (V x)]
    [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
    {W : M → Type*} [TopologicalSpace (TotalSpace G W)]
    [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)]
    [∀ x, TopologicalSpace (W x)] [∀ x, IsTopologicalAddGroup (W x)]
    [∀ x, ContinuousSMul ℝ (W x)]
    [FiberBundle G W] [VectorBundle ℝ G W] [ContMDiffVectorBundle ∞ G W I]
    (D : CovariantDerivative I F V) (hD : ContMDiffCovariantDerivative D ∞)
    (C : CovariantDerivative I G W) (hC : ContMDiffCovariantDerivative C ∞)
    (φ : ∀ x, V x →ₗ[ℝ] W x)
    (hmap : ∀ (S : ∀ x, V x),
      ContMDiff I (I.prod 𝓘(ℝ, F)) 1 (fun x => TotalSpace.mk' F x (S x)) →
      ∀ (x : M) (X : TangentSpace I x),
        C (fun y => φ y (S y)) x X = φ x (D S x X))
    (base : CovariantDerivative I E (TangentSpace I : M → Type _))
    (R : ∀ x, V x)
    (hR : ContMDiff I (I.prod 𝓘(ℝ, F)) 2 (fun x => TotalSpace.mk' F x (R x)))
    (hT : ContMDiff I (I.prod 𝓘(ℝ, G)) 2 (fun x => TotalSpace.mk' G x (φ x (R x))))
    (x : M) (X Y : TangentSpace I x) :
    C.hessian base (fun y => φ y (R y)) x X Y = φ x (D.hessian base R x X Y) := by
  obtain ⟨Z, hZ⟩ := ContMDiffSection.exists_eq_at
    (I := I) (F := E) (V := TangentSpace I) (n := (⊤ : ℕ∞)) x Y
  have hDZ : ContMDiff I (I.prod 𝓘(ℝ, F)) 1
      (fun y => TotalSpace.mk' F y (D R y (Z y))) := by
    intro y
    exact (hD.contMDiffAt (m := 1) (hR y) (by norm_num)).clm_bundle_apply
      (Z.contMDiff.contMDiffAt.of_le (by simp))
  rw [← hZ, hessian_apply_of_contMDiffAt C hC base (hT x) Z.mdifferentiableAt,
    hessian_apply_of_contMDiffAt D hD base (hR x) Z.mdifferentiableAt]
  have hfirst : (fun y => C (fun z => φ z (R z)) y (Z y)) =
      (fun y => φ y (D R y (Z y))) := by
    funext y
    exact hmap R (hR.of_le (by norm_num)) y (Z y)
  rw [hfirst, hmap _ hDZ, hmap R (hR.of_le (by norm_num)), map_sub]

end CovariantDerivative
end
end
-- ====== end DifferentialGeometry/Geometry/Connection/Hessian/Map.lean ======

-- ====== begin DifferentialGeometry/Geometry/Connection/Laplacian/CovariantTensor.lean ======
section


noncomputable section

namespace DifferentialGeometry.Geometry.Connection

open Bundle
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners Real E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]

theorem rawBundleConnLap_multilinear_eq_roughLap0STensor
    (g : SmoothRiemannianMetric I M) {s : ℕ}
    (A : Tensor0SField (𝕜 := Real) (I := I) (M := M) (n := ∞) s)
    (hreg : TotalNabla0SRegular s (LeviCivita g) A) (x : M) :
    rawBundleConnLap g ((LeviCivita g).multilinear s) (fun y => A y) x =
      roughLap0STensor g (totalNabla0SFun (s + 1) (LeviCivita g)
        (totalNabla0S s (LeviCivita g) A hreg) x) := by
  let B := totalNabla0S s (LeviCivita g) A hreg
  have hDB := funext (totalNabla0S_curryLeft_eq_multilinear s (LeviCivita g) A hreg)
  have hD : MDifferentiableAt I
      (I.prod 𝓘(ℝ, E →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin s => E) ℝ))
      (fun y => TotalSpace.mk'
        (E →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin s => E) ℝ) y
        ((LeviCivita g).multilinear s (fun z => A z) y)) x := by
    change MDifferentiableAt I _ (fun y => TotalSpace.mk' _ y
      ((fun z => (LeviCivita g).multilinear s (fun w => A w) z) y)) x
    rw [← hDB]
    exact B.mdifferentiableAt.multilinear_bundle_curry_left
  unfold rawBundleConnLap
  apply tensor0SSpace_ext s x
  intro tail
  simp only [roughLap0STensor_apply,
    metricTraceFirstTwo0SAt_eq_sum_smoothOrthoFrame]
  erw [Tensor0SSpace.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  let _ : NeZero (Module.finrank ℝ E) :=
    ⟨Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le i.val) i.isLt)⟩
  have hH := CovariantDerivative.hessian_apply ((LeviCivita g).multilinear s)
    (LeviCivita g) hD ((smoothOrthoFrame_smooth g x i).mdifferentiableAt (by simp))
    (smoothOrthoFrame g x i x)
  have hTotal := totalNabla0SFun_totalNabla0S_apply_eq_hessian s (LeviCivita g) A hreg x
    (smoothOrthoFrame g x i x) (smoothOrthoFrame g x i x) tail
  exact (congrArg (fun T => T tail) hH).symm.trans hTotal.symm

end DifferentialGeometry.Geometry.Connection

namespace DifferentialGeometry.PDE.RicciFlow

open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners Real E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]

theorem rawBundleConnLap_multilinear_eq_roughLap0SField
    (g : SmoothRiemannianMetric I M) {s : ℕ}
    (A : Tensor0SField (𝕜 := Real) (I := I) (M := M) (n := ∞) s) (x : M) :
    rawBundleConnLap g ((LeviCivita g).multilinear s) (fun y => A y) x =
      roughLap0SField g A x := by
  exact rawBundleConnLap_multilinear_eq_roughLap0STensor g A
    (totalNabla0S_regularity s (metricCov g) (metricCov_smooth g) A) x

end DifferentialGeometry.PDE.RicciFlow
end
end
-- ====== end DifferentialGeometry/Geometry/Connection/Laplacian/CovariantTensor.lean ======

-- ====== begin DifferentialGeometry/Geometry/Connection/MetricCompatibility/ExteriorEndomorphism.lean ======
section


set_option autoImplicit false

noncomputable section

open Bundle
open DifferentialGeometry.HomConnectionGen DifferentialGeometry.Geometry.Connection
open scoped Bundle Manifold ContDiff RealInnerProductSpace BigOperators

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  [IsContMDiffRiemannianBundle I 1 F V]

theorem IsMetricCompatible.multilinear_endomorphismTensor
    {cov : CovariantDerivative I F V} (hcov : cov.IsMetricCompatible) (k : ℕ) :
    letI : ∀ x, FiniteDimensional ℝ (V x) := fun x => VectorBundle.finiteDimensional ℝ F V x
    letI := Bundle.ExteriorPower.totalSpaceTopology F V k
    letI := Bundle.ExteriorPower.fiberBundle F V k
    letI := Bundle.ExteriorPower.vector_bundle F V k
    letI := Bundle.ExteriorPower.contMDiffVectorBundle (IB := I) (n := ∞) F V k
    let c := cov.exteriorPower k
    let D := homBundleCovariantDerivativeGen I M (⋀[ℝ]^k F) (fun x => ⋀[ℝ]^k (V x))
      (⋀[ℝ]^k F) (fun x => ⋀[ℝ]^k (V x)) c c
    ∀ (R : ∀ x, (⋀[ℝ]^k (V x)) →L[ℝ] ⋀[ℝ]^k (V x)),
    ContMDiff I (I.prod 𝓘(ℝ, (⋀[ℝ]^k F) →L[ℝ] ⋀[ℝ]^k F)) 1
      (fun x => TotalSpace.mk' ((⋀[ℝ]^k F) →L[ℝ] ⋀[ℝ]^k F) x (R x)) →
    ∀ (x : M) (X : TangentSpace I x),
      cov.multilinear (k + k) (fun y => _root_.exteriorPower.endomorphismTensor k (R y)) x X =
        _root_.exteriorPower.endomorphismTensor k (D R x X) := by
  dsimp only
  let : ∀ x, FiniteDimensional ℝ (V x) := fun x => VectorBundle.finiteDimensional ℝ F V x
  let := Bundle.ExteriorPower.totalSpaceTopology F V k
  let := Bundle.ExteriorPower.fiberBundle F V k
  let := Bundle.ExteriorPower.vector_bundle F V k
  let := Bundle.ExteriorPower.contMDiffVectorBundle (IB := I) (n := ∞) F V k
  let := Bundle.ExteriorPower.isContMDiffRiemannianBundle (IB := I) (n := 1) F V k
  let c := cov.exteriorPower k
  let D := homBundleCovariantDerivativeGen I M (⋀[ℝ]^k F) (fun x => ⋀[ℝ]^k (V x))
    (⋀[ℝ]^k F) (fun x => ⋀[ℝ]^k (V x)) c c
  intro R hR x X
  have hT := Bundle.ExteriorPower.contMDiff_endomorphismTensor (IB := I) (n := 1) F V k R hR
  apply ContinuousMultilinearMap.ext
  intro v
  choose W hW hDW using fun i : Fin (k + k) =>
    exists_section_with_value_and_covariantDerivative_zero cov x (v i)
  obtain ⟨Z, hZ⟩ := ContMDiffSection.exists_eq_at
    (I := I) (F := E) (V := TangentSpace I) (n := (⊤ : ℕ∞)) x X
  let L (y : M) := _root_.exteriorPower.ιMulti ℝ k (fun i => W (Fin.castAdd k i) y)
  let N (y : M) := _root_.exteriorPower.ιMulti ℝ k (fun i => W (Fin.natAdd k i) y)
  have hL := Bundle.ExteriorPower.mdifferentiableAt_ιMulti (IB := I) (x := x) F V k
    (fun i y => W (Fin.castAdd k i) y) (fun i => (W (Fin.castAdd k i)).mdifferentiableAt)
  have hN := Bundle.ExteriorPower.mdifferentiableAt_ιMulti (IB := I) (x := x) F V k
    (fun i y => W (Fin.natAdd k i) y) (fun i => (W (Fin.natAdd k i)).mdifferentiableAt)
  have hDL : c L x X = 0 := by
    rw [exteriorPower_ιMulti cov k _ (fun i => (W (Fin.castAdd k i)).mdifferentiableAt)]
    simp only [hDW, zero_apply, AlternatingMap.map_update_zero, Finset.sum_const_zero]
  have hDN : c N x X = 0 := by
    rw [exteriorPower_ιMulti cov k _ (fun i => (W (Fin.natAdd k i)).mdifferentiableAt)]
    simp only [hDW, zero_apply, AlternatingMap.map_update_zero, Finset.sum_const_zero]
  have hD := homBundleCovariantDerivativeGen_apply_of_mdifferentiableAt I M
    (⋀[ℝ]^k F) (fun x => ⋀[ℝ]^k (V x))
    (⋀[ℝ]^k F) (fun x => ⋀[ℝ]^k (V x)) c c R
    ((hR x).mdifferentiableAt one_ne_zero) Z.mdifferentiableAt hL
  rw [hZ] at hD
  change D R x X (L x) = c (fun y => R y (L y)) x X - R x (c L x X) at hD
  rw [hDL, map_zero, sub_zero] at hD
  have hInner := (hcov.exteriorPower k).mvfderiv_inner_eq (fun y => Z y)
    (((hR x).mdifferentiableAt one_ne_zero).clm_bundle_apply hL) hN
  change mvfderiv I (fun y => ⟪R y (L y), N y⟫) x (Z x) =
    ⟪c (fun y => R y (L y)) x (Z x), N x⟫ + ⟪R x (L x), c N x (Z x)⟫ at hInner
  rw [hZ, hDN, inner_zero_right, add_zero, ← hD] at hInner
  have hslots : (fun i => W i x) = v := funext hW
  rw [← hslots, multilinear_apply cov (k + k) (fun i y => W i y)
    ((hT x).mdifferentiableAt one_ne_zero) (fun i => (W i).mdifferentiableAt)]
  simp only [hDW, zero_apply, ContinuousMultilinearMap.map_coord_zero _ _
      (Function.update_self _ _ _),
    Finset.sum_const_zero, sub_zero]
  have hfun : (fun y => _root_.exteriorPower.endomorphismTensor k (R y)
      (fun i => W i y)) = (fun y => ⟪R y (L y), N y⟫) := by
    funext y
    exact _root_.exteriorPower.endomorphismTensor_apply k (R y) (fun i => W i y)
  rw [hfun, hInner, _root_.exteriorPower.endomorphismTensor_apply]
  rfl

end CovariantDerivative
end
end
-- ====== end DifferentialGeometry/Geometry/Connection/MetricCompatibility/ExteriorEndomorphism.lean ======

-- ====== begin DifferentialGeometry/Geometry/Connection/Laplacian/ExteriorEndomorphism.lean ======
section


set_option autoImplicit false

noncomputable section

open Bundle
open DifferentialGeometry.HomConnectionGen DifferentialGeometry.Geometry.Connection
open scoped Bundle Manifold ContDiff RealInnerProductSpace BigOperators

namespace CovariantDerivative


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  [IsContMDiffRiemannianBundle I 2 F V]

theorem IsMetricCompatible.multilinear_hessian_endomorphismTensor
    {cov : CovariantDerivative I F V} [ContMDiffCovariantDerivative cov ∞]
    (hcov : cov.IsMetricCompatible) (k : ℕ)
    (base : CovariantDerivative I E (TangentSpace I : M → Type _)) :
    letI : ∀ x, FiniteDimensional ℝ (V x) := fun x => VectorBundle.finiteDimensional ℝ F V x
    letI := Bundle.ExteriorPower.totalSpaceTopology F V k
    letI := Bundle.ExteriorPower.fiberBundle F V k
    letI := Bundle.ExteriorPower.vector_bundle F V k
    letI := Bundle.ExteriorPower.contMDiffVectorBundle (IB := I) (n := ∞) F V k
    let c := cov.exteriorPower k
    let D := homBundleCovariantDerivativeGen I M (⋀[ℝ]^k F) (fun x => ⋀[ℝ]^k (V x))
      (⋀[ℝ]^k F) (fun x => ⋀[ℝ]^k (V x)) c c
    ∀ (R : ∀ x, (⋀[ℝ]^k (V x)) →L[ℝ] ⋀[ℝ]^k (V x)),
    ContMDiff I (I.prod 𝓘(ℝ, (⋀[ℝ]^k F) →L[ℝ] ⋀[ℝ]^k F)) 2
      (fun x => TotalSpace.mk' ((⋀[ℝ]^k F) →L[ℝ] ⋀[ℝ]^k F) x (R x)) →
    ∀ (x : M) (X Y : TangentSpace I x),
      (cov.multilinear (k + k)).hessian base
          (fun y => _root_.exteriorPower.endomorphismTensor k (R y)) x X Y =
        _root_.exteriorPower.endomorphismTensor k (D.hessian base R x X Y) := by
  dsimp only
  let : ∀ x, FiniteDimensional ℝ (V x) := fun x => VectorBundle.finiteDimensional ℝ F V x
  let := Bundle.ExteriorPower.totalSpaceTopology F V k
  let := Bundle.ExteriorPower.fiberBundle F V k
  let := Bundle.ExteriorPower.vector_bundle F V k
  let := Bundle.ExteriorPower.contMDiffVectorBundle (IB := I) (n := ∞) F V k
  let c := cov.exteriorPower k
  let hc : ContMDiffCovariantDerivative c ∞ := cov.exteriorPower_contMDiff k
  let D := homBundleCovariantDerivativeGen I M (⋀[ℝ]^k F) (fun x => ⋀[ℝ]^k (V x))
    (⋀[ℝ]^k F) (fun x => ⋀[ℝ]^k (V x)) c c
  let hD : ContMDiffCovariantDerivative D ∞ := inferInstance
  intro R hR x X Y
  exact hessian_map
    (F := (⋀[ℝ]^k F) →L[ℝ] ⋀[ℝ]^k F)
    (V := fun y => (⋀[ℝ]^k (V y)) →L[ℝ] ⋀[ℝ]^k (V y))
    (G := ContinuousMultilinearMap ℝ (fun _ : Fin (k + k) => F) ℝ)
    (W := Bundle.continuousMultilinearMap ℝ (k + k) F V)
    D hD (cov.multilinear (k + k)) (multilinear_contMDiff cov (k + k))
    (fun _ => _root_.exteriorPower.endomorphismTensorLinear k)
    (fun S hS y Z => hcov.multilinear_endomorphismTensor k S hS y Z) base R hR
    (Bundle.ExteriorPower.contMDiff_endomorphismTensor (IB := I) (n := 2) F V k R hR) x X Y

end CovariantDerivative

open Bundle
open DifferentialGeometry
open DifferentialGeometry.HomConnectionGen DifferentialGeometry.Geometry.Connection
open scoped Bundle Manifold ContDiff RealInnerProductSpace BigOperators

namespace CovariantDerivative


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  [IsContMDiffRiemannianBundle I 1 F V]

theorem IsMetricCompatible.rawBundleConnLap_multilinear_endomorphismTensor
    {cov : CovariantDerivative I F V} [ContMDiffCovariantDerivative cov ∞]
    (hcov : cov.IsMetricCompatible) (k : ℕ) (g : SmoothRiemannianMetric I M) :
    letI : ∀ x, FiniteDimensional ℝ (V x) := fun x => VectorBundle.finiteDimensional ℝ F V x
    letI := Bundle.ExteriorPower.totalSpaceTopology F V k
    letI := Bundle.ExteriorPower.fiberBundle F V k
    letI := Bundle.ExteriorPower.vector_bundle F V k
    letI := Bundle.ExteriorPower.contMDiffVectorBundle (IB := I) (n := ∞) F V k
    let c := cov.exteriorPower k
    let D := homBundleCovariantDerivativeGen I M (⋀[ℝ]^k F) (fun x => ⋀[ℝ]^k (V x))
      (⋀[ℝ]^k F) (fun x => ⋀[ℝ]^k (V x)) c c
    ∀ (R : ∀ x, (⋀[ℝ]^k (V x)) →L[ℝ] ⋀[ℝ]^k (V x)),
    ContMDiff I (I.prod 𝓘(ℝ, (⋀[ℝ]^k F) →L[ℝ] ⋀[ℝ]^k F)) 2
      (fun x => TotalSpace.mk' ((⋀[ℝ]^k F) →L[ℝ] ⋀[ℝ]^k F) x (R x)) →
    ∀ (x : M),
      rawBundleConnLap g (cov.multilinear (k + k))
          (fun y => _root_.exteriorPower.endomorphismTensor k (R y)) x =
        _root_.exteriorPower.endomorphismTensor k (rawBundleConnLap g D R x) := by
  dsimp only
  let : ∀ x, FiniteDimensional ℝ (V x) := fun x => VectorBundle.finiteDimensional ℝ F V x
  let := Bundle.ExteriorPower.totalSpaceTopology F V k
  let := Bundle.ExteriorPower.fiberBundle F V k
  let := Bundle.ExteriorPower.vector_bundle F V k
  let := Bundle.ExteriorPower.contMDiffVectorBundle (IB := I) (n := ∞) F V k
  let c := cov.exteriorPower k
  let hc : ContMDiffCovariantDerivative c ∞ := cov.exteriorPower_contMDiff k
  let D := homBundleCovariantDerivativeGen I M (⋀[ℝ]^k F) (fun x => ⋀[ℝ]^k (V x))
    (⋀[ℝ]^k F) (fun x => ⋀[ℝ]^k (V x)) c c
  let hD : ContMDiffCovariantDerivative D ∞ := inferInstance
  intro R hR x
  exact rawBundleConnLap_map
    (F := (⋀[ℝ]^k F) →L[ℝ] ⋀[ℝ]^k F)
    (V := fun y => (⋀[ℝ]^k (V y)) →L[ℝ] ⋀[ℝ]^k (V y))
    (G := ContinuousMultilinearMap ℝ (fun _ : Fin (k + k) => F) ℝ)
    (W := Bundle.continuousMultilinearMap ℝ (k + k) F V)
    D hD (cov.multilinear (k + k))
    (fun _ => _root_.exteriorPower.endomorphismTensorLinear k)
    (fun S hS y Z => hcov.multilinear_endomorphismTensor k S hS y Z) g R hR x

end CovariantDerivative
end
end
-- ====== end DifferentialGeometry/Geometry/Connection/Laplacian/ExteriorEndomorphism.lean ======

-- ====== begin DifferentialGeometry/Geometry/Connection/Laplacian/PullbackTensor.lean ======
section


noncomputable section

open Bundle CovariantDerivative
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Connection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]
  {F₁ F₂ : Type*}
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁]
  [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [FiniteDimensional ℝ F₂]
  {V₁ : M → Type*} [TopologicalSpace (TotalSpace F₁ V₁)]
  [∀ x, NormedAddCommGroup (V₁ x)] [∀ x, NormedSpace ℝ (V₁ x)]
  [FiberBundle F₁ V₁] [VectorBundle ℝ F₁ V₁] [ContMDiffVectorBundle ∞ F₁ V₁ I]
  {V₂ : M → Type*} [TopologicalSpace (TotalSpace F₂ V₂)]
  [∀ x, NormedAddCommGroup (V₂ x)] [∀ x, NormedSpace ℝ (V₂ x)]
  [FiberBundle F₂ V₂] [VectorBundle ℝ F₂ V₂] [ContMDiffVectorBundle ∞ F₂ V₂ I]

theorem rawBundleConnLap_multilinear_pullbackFiberwiseLinearEquiv
    (φ : ∀ x, V₁ x ≃L[ℝ] V₂ x)
    (hφ : ContMDiff I (I.prod 𝓘(ℝ, F₁ →L[ℝ] F₂)) 1
      (fun x => (⟨x, (φ x).toContinuousLinearMap⟩ : TotalSpace (F₁ →L[ℝ] F₂)
        (fun x => V₁ x →L[ℝ] V₂ x))))
    (g : SmoothRiemannianMetric I M)
    (cov : CovariantDerivative I F₂ V₂) [ContMDiffCovariantDerivative cov ∞] (k : ℕ)
    {T : ∀ x, Bundle.continuousMultilinearMap ℝ k F₂ V₂ x} {x : M}
    (hT : ContMDiffAt I
      (I.prod 𝓘(ℝ, ContinuousMultilinearMap ℝ (fun _ : Fin k => F₂) ℝ)) 2
      (fun y => (⟨y, T y⟩ : TotalSpace
        (ContinuousMultilinearMap ℝ (fun _ : Fin k => F₂) ℝ)
        (Bundle.continuousMultilinearMap ℝ k F₂ V₂))) x) :
    rawBundleConnLap g
      (multilinear
        (pullbackFiberwiseLinearEquiv (fun y => (φ y).toLinearEquiv) hφ.clm_bundle_map cov) k)
      (fun y => (T y).compContinuousLinearMap (fun _ => (φ y).toContinuousLinearMap)) x =
      (rawBundleConnLap g (multilinear cov k) T x).compContinuousLinearMap
        (fun _ => (φ x).toContinuousLinearMap) := by
  let L := Bundle.continuousMultilinearMap.compContinuousLinearMapL
    (F₁ := F₁) (F₂ := F₂) x (fun _ : Fin k => (φ x).toContinuousLinearMap)
  change _ = L (rawBundleConnLap g (multilinear cov k) T x)
  simp only [rawBundleConnLap_def, map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  let _ : NeZero (Module.finrank ℝ E) :=
    ⟨Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le i.val) i.isLt)⟩
  exact multilinear_secondCovDeriv_pullbackFiberwiseLinearEquiv φ hφ cov (LeviCivita g) k hT
    ((smoothOrthoFrame_smooth g x i).mdifferentiableAt (by simp)) (smoothOrthoFrame g x i x)

theorem rawBundleConnLap_alternating_pullbackFiberwiseLinearEquiv
    (φ : ∀ x, V₁ x ≃L[ℝ] V₂ x)
    (hφ : ContMDiff I (I.prod 𝓘(ℝ, F₁ →L[ℝ] F₂)) 1
      (fun x => (⟨x, (φ x).toContinuousLinearMap⟩ : TotalSpace (F₁ →L[ℝ] F₂)
        (fun x => V₁ x →L[ℝ] V₂ x))))
    (g : SmoothRiemannianMetric I M)
    (cov : CovariantDerivative I F₂ V₂) [ContMDiffCovariantDerivative cov ∞] (k : ℕ)
    {T : ∀ x, V₂ x [⋀^Fin k]→L[ℝ] ℝ} {x : M}
    (hT : ContMDiffAt I
      (I.prod 𝓘(ℝ, F₂ [⋀^Fin k]→L[ℝ] ℝ)) 2
      (fun y => (⟨y, T y⟩ : TotalSpace
        (F₂ [⋀^Fin k]→L[ℝ] ℝ)
        (Bundle.continuousAlternatingMap ℝ (Fin k) F₂ V₂ ℝ (Bundle.Trivial M ℝ)))) x) :
    rawBundleConnLap g
      (alternating
        (pullbackFiberwiseLinearEquiv (fun y => (φ y).toLinearEquiv) hφ.clm_bundle_map cov) k)
      (fun y => (T y).compContinuousLinearMap (φ y).toContinuousLinearMap) x =
      (rawBundleConnLap g (alternating cov k) T x).compContinuousLinearMap
        (φ x).toContinuousLinearMap := by
  let L := ContinuousAlternatingMap.compContinuousLinearMapCLM
    (F := ℝ) (ι := Fin k) (φ x).toContinuousLinearMap
  change _ = L (rawBundleConnLap g (alternating cov k) T x)
  simp only [rawBundleConnLap_def, map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  let _ : NeZero (Module.finrank ℝ E) :=
    ⟨Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le i.val) i.isLt)⟩
  exact alternating_secondCovDeriv_pullbackFiberwiseLinearEquiv φ hφ cov (LeviCivita g) k hT
    ((smoothOrthoFrame_smooth g x i).mdifferentiableAt (by simp)) (smoothOrthoFrame g x i x)

end DifferentialGeometry.Geometry.Connection
end
end
-- ====== end DifferentialGeometry/Geometry/Connection/Laplacian/PullbackTensor.lean ======

-- ====== begin DifferentialGeometry/Geometry/Connection/LeviCivita/Pullback.lean ======
section


set_option autoImplicit false

noncomputable section

open Bundle CovariantDerivative
open DifferentialGeometry DifferentialGeometry.Geometry.Connection
open scoped Bundle Manifold ContDiff RealInnerProductSpace

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [BoundarylessManifold I M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  [IsContMDiffRiemannianBundle I 1 F V]

theorem isMetricCompatible_pullback_leviCivita
    (g : SmoothRiemannianMetric I M)
    (ι : ∀ x, V x ≃L[ℝ] TangentSpace I x)
    (hι : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] E)) 1
      (fun x => TotalSpace.mk' (F →L[ℝ] E) x (ι x).toContinuousLinearMap))
    (hmetric : ∀ x v w, g.inner x (ι x v) (ι x w) = ⟪v, w⟫) :
    (pullbackFiberwiseLinearEquiv (fun y => (ι y).toLinearEquiv) hι.clm_bundle_map
      (LeviCivita g)).IsMetricCompatible := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let targetNorm : ∀ x : M, NormedAddCommGroup (TangentSpace I x) := fun x =>
    Bundle.instNormedAddCommGroupOfRiemannianBundleOfIsTopologicalAddGroupOfContinuousConstSMulReal x
  let : ∀ x : M, SeminormedAddCommGroup (TangentSpace I x) :=
    fun x => (targetNorm x).toSeminormedAddCommGroup
  let : ∀ x : M, InnerProductSpace ℝ (TangentSpace I x) := fun x => Bundle.instInnerProductSpaceReal x
  let : IsContMDiffRiemannianBundle I 1 E (TangentSpace I : M → Type _) :=
    ⟨g.inner, g.contMDiff.of_le (by simp), fun _ _ _ => rfl⟩
  have hc : @CovariantDerivative.IsMetricCompatible E _ _ H _ I M _ _ E _ _
      (TangentSpace I : M → Type _) _ targetNorm _ _ (LeviCivita g) _ _ _ _ := by
    apply (isMetricCompatible_iff _).mpr
    intro x X σ τ _ hσ hτ
    exact (LeviCivita_isMetricCompatible g).apply hσ hτ (X x)
  exact hc.pullbackFiberwiseLinearEquiv (fun x => (ι x).toLinearEquiv) hι.clm_bundle_map hmetric

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, NormedSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V]
  {W : M → Type*} [TopologicalSpace (TotalSpace G W)]
  [∀ x, NormedAddCommGroup (W x)] [∀ x, NormedSpace ℝ (W x)]
  [FiberBundle G W] [VectorBundle ℝ G W]

theorem pullback_leviCivita_conjugate
    (g : DifferentialGeometry.SmoothRiemannianMetric I M)
    (ι : ∀ x, V x ≃L[ℝ] TangentSpace I x)
    (κ : ∀ x, W x ≃L[ℝ] TangentSpace I x)
    (U : ∀ x, W x ≃L[ℝ] V x)
    (hι : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] E)) 1
      (fun x => TotalSpace.mk' (F →L[ℝ] E) x (ι x).toContinuousLinearMap))
    (hκ : ContMDiff I (I.prod 𝓘(ℝ, G →L[ℝ] E)) 1
      (fun x => TotalSpace.mk' (G →L[ℝ] E) x (κ x).toContinuousLinearMap))
    (hU : ContMDiff I (I.prod 𝓘(ℝ, G →L[ℝ] F)) 1
      (fun x => TotalSpace.mk' (G →L[ℝ] F) x (U x).toContinuousLinearMap))
    (heq : ∀ x, κ x = (U x).trans (ι x)) :
    pullbackFiberwiseLinearEquiv (fun y => (κ y).toLinearEquiv) hκ.clm_bundle_map (LeviCivita g) =
      pullbackFiberwiseLinearEquiv (fun y => (U y).toLinearEquiv) hU.clm_bundle_map
        (pullbackFiberwiseLinearEquiv (fun y => (ι y).toLinearEquiv) hι.clm_bundle_map
          (LeviCivita g)) := by
  have hk : κ = fun y => (U y).trans (ι y) := funext heq
  subst κ
  exact pullbackFiberwiseLinearEquiv_trans (fun y => (U y).toLinearEquiv) hU.clm_bundle_map
    (fun y => (ι y).toLinearEquiv) hι.clm_bundle_map (LeviCivita g)


end

end CovariantDerivative
end
end
-- ====== end DifferentialGeometry/Geometry/Connection/LeviCivita/Pullback.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Estimates/Uhlenbeck/MetricGauge.lean ======
section


noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow

open Bundle Set
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]

theorem metricGaugeVelocityWithin_eq_ricciSharp_of_hasDerivWithinAt
    [BoundarylessManifold I M] (g : ℝ → SmoothRiemannianMetric I M)
    {J : Set ℝ} {t : ℝ} (hJ : UniqueDiffWithinAt ℝ J t) (x : M)
    (hg : ContMDiffWithinAt (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) 1
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun y => TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)))
      (J ×ˢ (univ : Set M)) (t, x))
    (hflow : ∀ v w : TangentSpace I x, HasDerivWithinAt (fun s => (g s).inner x v w)
      (-2 * ricciTensor (I := I) (g t) x v w) J t) :
    metricGaugeVelocityWithin g J t x = ricciSharp (I := I) (g t) x := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let : NormedAddCommGroup (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :=
    inferInstanceAs (NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ))
  let : NormedSpace ℝ (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :=
    inferInstanceAs (NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ))
  have hgtime := ContMDiffWithinAt.fiberwise_time_contDiffWithinAt
    (I := I) (F := E →L[ℝ] E →L[ℝ] ℝ)
    (V := fun y => TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
    (f := fun s y => (g s).inner y) (u := univ) (s := J) hg (mem_univ x)
  have hgderiv := (hgtime.differentiableWithinAt (by simp)).hasDerivWithinAt
  ext v
  apply (DifferentialGeometry.Geometry.Operator.metricFlatMap (I := I) (g t) x).injective
  ext w
  change (g t).inner x (metricGaugeVelocityWithin g J t x v) w =
    (g t).inner x (ricciSharp (I := I) (g t) x v) w
  rw [inner_metricGaugeVelocityWithin, inner_ricciSharp]
  have heval := (hgderiv.clm_apply (hasDerivWithinAt_const t J v)).clm_apply
    (hasDerivWithinAt_const t J w)
  simp only [map_zero, add_zero] at heval
  have heq := (heval.derivWithin hJ).symm.trans ((hflow v w).derivWithin hJ)
  rw [heq]
  ring

theorem metricGaugeVelocityWithin_eq_ricciSharp [BoundarylessManifold I M]
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S) {J : Set ℝ} {t : ℝ}
    (ht : t ∈ D.regular) (hJ : UniqueDiffWithinAt ℝ J t) (x : M) :
    metricGaugeVelocityWithin S.family.metric J t x =
      ricciSharp (I := I) (S.family.metric t) x := by
  apply metricGaugeVelocityWithin_eq_ricciSharp_of_hasDerivWithinAt S.family.metric hJ x
    (((hS.smoothMetric.metricCLMSmoothAt
      (x := x) (D.regular_isOpen.mem_nhds ht)).contMDiffWithinAt).of_le (by simp))
  intro v w
  simpa only [SolutionOn.ricciAt, SolutionFamily.ricciAt,
    metricRicciAt_apply_eq_ricciTensor, SolutionOn.family_metric] using
    (metricDerivAt S hS ⟨t, ht⟩ x v w).hasDerivWithinAt (s := J)

theorem metricGaugeVelocity_eq_ricciSharp [BoundarylessManifold I M]
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S) {t : ℝ} (ht : t ∈ D.regular) (x : M) :
    metricGaugeVelocity S.family.metric t x =
      ricciSharp (I := I) (S.family.metric t) x := by
  have h := metricGaugeVelocityWithin_eq_ricciSharp S hS ht
    (uniqueDiffWithinAt_univ (𝕜 := ℝ) (x := t)) x
  rw [metricGaugeVelocityWithin_eq_metricGaugeVelocity _ (by simp) _] at h
  exact h

theorem exists_uhlenbeck_isometry_on_interval_of_hasDerivWithinAt [I.Boundaryless]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {V : M → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, NormedSpace ℝ (V x)]
    [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
    {J : Set ℝ} {t₀ : ℝ} (hJ : J.OrdConnected) (ht₀ : t₀ ∈ J)
    (g : ℝ → SmoothRiemannianMetric I M)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
      (J ×ˢ (univ : Set M)))
    (hflow : ∀ t ∈ J, ∀ x (v w : TangentSpace I x),
      HasDerivWithinAt (fun s => (g s).inner x v w)
        (-2 * ricciTensor (I := I) (g t) x v w) J t)
    (h : RiemannianMetric V) (ι₀ : ∀ x, V x ≃L[ℝ] TangentSpace I x)
    (hι₀ : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] E)) ∞
      (fun x => (⟨x, (ι₀ x).toContinuousLinearMap⟩ : TotalSpace (F →L[ℝ] E)
        (fun x => V x →L[ℝ] TangentSpace I x))))
    (h₀ : ∀ x v w, (g t₀).inner x (ι₀ x v) (ι₀ x w) = h.inner x v w) :
    ∃ ι : ℝ → ∀ x, V x ≃L[ℝ] TangentSpace I x,
      (∀ x, ι t₀ x = ι₀ x) ∧
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, F →L[ℝ] E)) ∞
        (fun p : ℝ × M => (⟨p.2, (ι p.1 p.2).toContinuousLinearMap⟩ :
          TotalSpace (F →L[ℝ] E) (fun x => V x →L[ℝ] TangentSpace I x)))
        (J ×ˢ (univ : Set M)) ∧
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] F)) ∞
        (fun p : ℝ × M => (⟨p.2, (ι p.1 p.2).symm.toContinuousLinearMap⟩ :
          TotalSpace (E →L[ℝ] F) (fun x => TangentSpace I x →L[ℝ] V x)))
        (J ×ˢ (univ : Set M)) ∧
      (∀ x v, ∀ t ∈ J, HasDerivWithinAt (fun s => ι s x v)
        (ricciSharp (I := I) (g t) x (ι t x v)) J t) ∧
      ∀ t ∈ J, ∀ x v w, (g t).inner x (ι t x v) (ι t x w) = h.inner x v w := by
  obtain ⟨ι, hinit, hsmooth, hinvsmooth, hderiv, hmetric⟩ :=
    exists_metric_freezing_isometry_on_interval hJ ht₀ g hg h ι₀ hι₀ h₀
  refine ⟨ι, hinit, hsmooth, hinvsmooth, ?_, hmetric⟩
  intro x v t ht
  rcases J.subsingleton_or_nontrivial with hs | hn
  · exact HasFDerivWithinAt.of_subsingleton hs
  have hdiff := uniqueDiffOn_convex hJ.convex
    (hJ.convex.nontrivial_iff_nonempty_interior.mp hn)
  have hvelocity := metricGaugeVelocityWithin_eq_ricciSharp_of_hasDerivWithinAt g (hdiff t ht) x
    ((hg (t, x) ⟨ht, mem_univ x⟩).of_le (by simp)) (hflow t ht x)
  simpa only [hvelocity] using hderiv x v t ht

theorem exists_uhlenbeck_isometry_on_interval [I.Boundaryless]
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {V : M → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, NormedSpace ℝ (V x)]
    [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
    {J : Set ℝ} {t₀ : ℝ} (hJ : J.OrdConnected) (ht₀ : t₀ ∈ J)
    (hJD : J ⊆ D.regular)
    (h : RiemannianMetric V) (ι₀ : ∀ x, V x ≃L[ℝ] TangentSpace I x)
    (hι₀ : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] E)) ∞
      (fun x => (⟨x, (ι₀ x).toContinuousLinearMap⟩ : TotalSpace (F →L[ℝ] E)
        (fun x => V x →L[ℝ] TangentSpace I x))))
    (h₀ : ∀ x v w, (S.family.metric t₀).inner x (ι₀ x v) (ι₀ x w) = h.inner x v w) :
    ∃ ι : ℝ → ∀ x, V x ≃L[ℝ] TangentSpace I x,
      (∀ x, ι t₀ x = ι₀ x) ∧
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, F →L[ℝ] E)) ∞
        (fun p : ℝ × M => (⟨p.2, (ι p.1 p.2).toContinuousLinearMap⟩ :
          TotalSpace (F →L[ℝ] E) (fun x => V x →L[ℝ] TangentSpace I x)))
        (J ×ˢ (univ : Set M)) ∧
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] F)) ∞
        (fun p : ℝ × M => (⟨p.2, (ι p.1 p.2).symm.toContinuousLinearMap⟩ :
          TotalSpace (E →L[ℝ] F) (fun x => TangentSpace I x →L[ℝ] V x)))
        (J ×ˢ (univ : Set M)) ∧
      (∀ x v, ∀ t ∈ J, HasDerivWithinAt (fun s => ι s x v)
        (ricciSharp (I := I) (S.family.metric t) x (ι t x v)) J t) ∧
      ∀ t ∈ J, ∀ x v w,
        (S.family.metric t).inner x (ι t x v) (ι t x w) = h.inner x v w := by
  have hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (S.family.metric p.1).inner p.2⟩ :
        TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
          (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
      (J ×ˢ (univ : Set M)) := fun p hp =>
    (hS.smoothMetric.metricCLMSmoothAt
      (D.regular_isOpen.mem_nhds (hJD hp.1))).contMDiffWithinAt
  apply exists_uhlenbeck_isometry_on_interval_of_hasDerivWithinAt hJ ht₀ S.family.metric hg
    (h := h) (ι₀ := ι₀) (hι₀ := hι₀) (h₀ := h₀)
  intro t ht x v w
  simpa only [SolutionOn.ricciAt, SolutionFamily.ricciAt,
    metricRicciAt_apply_eq_ricciTensor, SolutionOn.family_metric] using
    (metricDerivAt S hS ⟨t, hJD ht⟩ x v w).hasDerivWithinAt (s := J)

end DifferentialGeometry.PDE.RicciFlow
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Estimates/Uhlenbeck/MetricGauge.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Estimates/Uhlenbeck/CurvatureDerivative.lean ======
section


noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow

open Bundle
open DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]

theorem riemann_pullback_hasDerivWithinAt
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn S) (t : D.RegularTime) (x : M)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (ι : ℝ → F ≃L[ℝ] TangentSpace I x) {J : Set ℝ}
    (hι : ∀ v, HasDerivWithinAt (fun s => ι s v)
      (ricciSharp (I := I) (S.family.metric t) x (ι t v)) J t)
    (v : Fin 4 → F) :
    HasDerivWithinAt (fun s => S.base.rm04 s x (fun q => ι s (v q)))
      ((deriv (fun s => S.base.rm04 s x) t) (fun q => ι t (v q)) +
        ∑ q : Fin 4, S.base.rm04 t x
          (fun p => ι t (Function.update v q
            ((ι t).symm (ricciSharp (I := I) (S.family.metric t) x (ι t (v q)))) p))) J t := by
  let e := tensor0SSpaceFiberContinuousLinearEquiv (I := I) 4 x
  have hRm := (riemann_differentiableAt_of_solution S hS t x).hasDerivAt.hasDerivWithinAt
    (s := J)
  have hCml := e.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt (t : ℝ) hRm
  have h := hCml.continuousMultilinearMap_apply (fun q : Fin 4 => hι (v q))
  refine h.congr_deriv ?_
  refine congrArg _ ?_
  apply Finset.sum_congr rfl
  intro q _
  change S.base.rm04 (t : ℝ) x _ = S.base.rm04 (t : ℝ) x _
  congr 1
  funext p
  by_cases hp : p = q
  · subst p
    simp
  · simp [hp]

theorem riemann_pullback_four_slots_hasDerivWithinAt
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn S) (t : D.RegularTime) (x : M)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (ι : ℝ → F ≃L[ℝ] TangentSpace I x) {J : Set ℝ}
    (hι : ∀ v, HasDerivWithinAt (fun s => ι s v)
      (ricciSharp (I := I) (S.family.metric t) x (ι t v)) J t)
    (a b c d : F) :
    HasDerivWithinAt
      (fun s => S.base.rm04 s x (vec4 (ι s a) (ι s b) (ι s c) (ι s d)))
      ((deriv (fun s => S.base.rm04 s x) t)
          (vec4 (ι t a) (ι t b) (ι t c) (ι t d)) +
        S.base.rm04 t x (vec4
          (ricciSharp (I := I) (S.family.metric t) x (ι t a)) (ι t b) (ι t c) (ι t d)) +
        S.base.rm04 t x (vec4 (ι t a)
          (ricciSharp (I := I) (S.family.metric t) x (ι t b)) (ι t c) (ι t d)) +
        S.base.rm04 t x (vec4 (ι t a) (ι t b)
          (ricciSharp (I := I) (S.family.metric t) x (ι t c)) (ι t d)) +
        S.base.rm04 t x (vec4 (ι t a) (ι t b) (ι t c)
          (ricciSharp (I := I) (S.family.metric t) x (ι t d)))) J t := by
  have h := riemann_pullback_hasDerivWithinAt S hS t x ι hι ![a, b, c, d]
  have hslots (s : ℝ) : (fun q => ι s (![a, b, c, d] q)) =
      vec4 (ι s a) (ι s b) (ι s c) (ι s d) := by
    funext q
    fin_cases q <;> rfl
  have hupdate (q : Fin 4) :
      (fun p => ι t (Function.update ![a, b, c, d] q
        ((ι t).symm (ricciSharp (I := I) (S.family.metric t) x
          (ι t (![a, b, c, d] q)))) p)) =
      Function.update (vec4 (ι t a) (ι t b) (ι t c) (ι t d)) q
        (ricciSharp (I := I) (S.family.metric t) x (ι t (![a, b, c, d] q))) := by
    funext p
    by_cases hp : p = q
    · subst p
      simp
    · simp only [Function.update_of_ne hp]
      exact congrFun (hslots t) p
  simp only [hslots, hupdate, Fin.sum_univ_four] at h
  have h0 (u : TangentSpace I x) :
      Function.update (vec4 (ι t a) (ι t b) (ι t c) (ι t d)) (0 : Fin 4) u =
      vec4 u (ι t b) (ι t c) (ι t d) := by
    funext q
    fin_cases q <;> rfl
  have h1 (u : TangentSpace I x) :
      Function.update (vec4 (ι t a) (ι t b) (ι t c) (ι t d)) (1 : Fin 4) u =
      vec4 (ι t a) u (ι t c) (ι t d) := by
    funext q
    fin_cases q <;> rfl
  have h2 (u : TangentSpace I x) :
      Function.update (vec4 (ι t a) (ι t b) (ι t c) (ι t d)) (2 : Fin 4) u =
      vec4 (ι t a) (ι t b) u (ι t d) := by
    funext q
    fin_cases q <;> rfl
  have h3 (u : TangentSpace I x) :
      Function.update (vec4 (ι t a) (ι t b) (ι t c) (ι t d)) (3 : Fin 4) u =
      vec4 (ι t a) (ι t b) (ι t c) u := by
    funext q
    fin_cases q <;> rfl
  rw [h0, h1, h2, h3] at h
  have hv0 : (![a, b, c, d] : Fin 4 → F) 0 = a := by rfl
  have hv1 : (![a, b, c, d] : Fin 4 → F) 1 = b := by rfl
  have hv2 : (![a, b, c, d] : Fin 4 → F) 2 = c := by rfl
  have hv3 : (![a, b, c, d] : Fin 4 → F) 3 = d := by rfl
  simpa only [hv0, hv1, hv2, hv3, add_assoc] using h

theorem riemann_pullback_components_hasDerivWithinAt
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn S) (t : D.RegularTime) (x : M)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (ι : ℝ → F ≃L[ℝ] TangentSpace I x) {J : Set ℝ}
    (hι : ∀ v, HasDerivWithinAt (fun s => ι s v)
      (ricciSharp (I := I) (S.family.metric t) x (ι t v)) J t)
    (h : F →L[ℝ] F →L[ℝ] ℝ)
    (hmetric : ∀ v w, (S.family.metric t).inner x (ι t v) (ι t w) = h v w)
    (b : Module.Basis Idx ℝ F) (hInv : Idx → Idx → ℝ)
    (hinv : ∀ i j,
      (∑ k, hInv i k * h (b k) (b j)) = (if i = j then 1 else 0) ∧
      (∑ k, h (b i) (b k) * hInv k j) = (if i = j then 1 else 0))
    (m : Fin 4 → Idx) :
    HasDerivWithinAt (fun s => S.base.rm04 s x (fun q => ι s (b (m q))))
      ((deriv (fun s => S.base.rm04 s x) t) (fun q => ι t (b (m q))) +
        ∑ q : Fin 4, ∑ e,
          (∑ f, hInv e f * ricciTensor (I := I) (S.family.metric t) x
            (ι t (b (m q))) (ι t (b f))) *
          S.base.rm04 t x (fun p => ι t (b (Function.update m q e p)))) J t := by
  have htensor := riemann_pullback_hasDerivWithinAt S hS t x ι hι (fun q => b (m q))
  refine htensor.congr_deriv ?_
  congr 1
  apply Finset.sum_congr rfl
  intro q _
  rw [ricciSharp_conjugate_apply_eq_sum (S.family.metric t) x (ι t) h hmetric b hInv hinv]
  let R : ContinuousMultilinearMap ℝ (fun _ : Fin 4 => F) ℝ :=
    (tensor0SSpaceFiberContinuousLinearEquiv (I := I) 4 x (S.base.rm04 t x)).compContinuousLinearMap
      (fun _ => (ι t).toContinuousLinearMap)
  change R (Function.update (fun q => b (m q)) q _) = _
  have hsum := R.toMultilinearMap.map_update_sum Finset.univ q
    (fun e => (∑ f, hInv e f * ricciTensor (I := I) (S.family.metric t) x
      (ι t (b (m q))) (ι t (b f))) • b e) (fun q => b (m q))
  refine hsum.trans ?_
  apply Finset.sum_congr rfl
  intro e _
  rw [R.toMultilinearMap.map_update_smul, smul_eq_mul]
  have harg : Function.update (fun q => b (m q)) q (b e) =
      fun p => b (Function.update m q e p) := by
    funext p
    by_cases hp : p = q
    · subst p
      simp
    · simp [hp]
  rw [harg]
  rfl

end DifferentialGeometry.PDE.RicciFlow
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Estimates/Uhlenbeck/CurvatureDerivative.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Estimates/Uhlenbeck/PulledCurvatureEvolution.lean ======
section


noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow

open Bundle
open DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]

theorem riemann_pullback_hasDerivWithinAt_of_evolution
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (t : ℝ) (x : M)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (ι : ℝ → F ≃L[ℝ] TangentSpace I x) {J : Set ℝ}
    (hRm : HasDerivWithinAt (fun s => S.base.rm04 s x)
      (roughLap0SField (S.family.metric t) (S.base.rm04 t) x -
        (2 : ℝ) • curvatureQuadraticCombination (S.family.metric t) (S.base.rm04 t) x -
        ricciDrift04 (S.family.metric t) x) J t)
    (hι : ∀ v, HasDerivWithinAt (fun s => ι s v)
      (ricciSharp (I := I) (S.family.metric t) x (ι t v)) J t)
    (v : Fin 4 → F) :
    HasDerivWithinAt (fun s => S.base.rm04 s x (fun q => ι s (v q)))
      (roughLap0SField (S.family.metric t) (S.base.rm04 t) x (fun q => ι t (v q)) -
        2 * curvatureQuadraticCombination (S.family.metric t) (S.base.rm04 t) x
          (fun q => ι t (v q))) J t := by
  let e := tensor0SSpaceFiberContinuousLinearEquiv (I := I) 4 x
  have hCml := e.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt t hRm
  have hd := hCml.continuousMultilinearMap_apply (fun q : Fin 4 => hι (v q))
  let w := fun q => ι t (v q)
  let R := ricciSharp (I := I) (S.family.metric t) x
  have hw : vec4 (w 0) (w 1) (w 2) (w 3) = w := by
    funext q
    fin_cases q <;> rfl
  have hu0 : Function.update w (0 : Fin 4) (R (w 0)) =
      vec4 (R (w 0)) (w 1) (w 2) (w 3) := by
    funext q
    fin_cases q <;> rfl
  have hu1 : Function.update w (1 : Fin 4) (R (w 1)) =
      vec4 (w 0) (R (w 1)) (w 2) (w 3) := by
    funext q
    fin_cases q <;> rfl
  have hu2 : Function.update w (2 : Fin 4) (R (w 2)) =
      vec4 (w 0) (w 1) (R (w 2)) (w 3) := by
    funext q
    fin_cases q <;> rfl
  have hu3 : Function.update w (3 : Fin 4) (R (w 3)) =
      vec4 (w 0) (w 1) (w 2) (R (w 3)) := by
    funext q
    fin_cases q <;> rfl
  have hsum : (∑ q : Fin 4, S.base.rm04 t x (Function.update w q (R (w q)))) =
      ricciDrift04 (S.family.metric t) x w := by
    rw [Fin.sum_univ_four, hu0, hu1, hu2, hu3]
    rw [← hw, ricciDrift04_apply]
    rfl
  apply hd.congr_deriv
  change ((roughLap0SField (S.family.metric t) (S.base.rm04 t) x -
      (2 : ℝ) • curvatureQuadraticCombination (S.family.metric t) (S.base.rm04 t) x -
      ricciDrift04 (S.family.metric t) x) w +
      ∑ q : Fin 4, S.base.rm04 t x (Function.update w q (R (w q)))) = _
  rw [hsum]
  simp only [Tensor0SSpace.sub_apply, Tensor0SSpace.smul_apply, smul_eq_mul]
  ring

theorem riemann_pullback_hasDerivWithinAt_of_ricci_ode
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn S) (t : D.RegularTime) (x : M)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (ι : ℝ → F ≃L[ℝ] TangentSpace I x) {J : Set ℝ}
    (hι : ∀ v, HasDerivWithinAt (fun s => ι s v)
      (ricciSharp (I := I) (S.family.metric t) x (ι t v)) J t)
    (v : Fin 4 → F) :
    HasDerivWithinAt (fun s => S.base.rm04 s x (fun q => ι s (v q)))
      (roughLap0SField (S.family.metric t) (S.base.rm04 t) x (fun q => ι t (v q)) -
        2 * curvatureQuadraticCombination (S.family.metric t) (S.base.rm04 t) x
          (fun q => ι t (v q))) J t :=
  riemann_pullback_hasDerivWithinAt_of_evolution S t x ι
    (riemann_tensor_hasDerivAt_of_solution S hS t x).hasDerivWithinAt hι v

theorem riemann_pullback_components_hasDerivWithinAt_of_ricci_ode
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn S) (t : D.RegularTime) (x : M)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (ι : ℝ → F ≃L[ℝ] TangentSpace I x) {J : Set ℝ}
    (hι : ∀ v, HasDerivWithinAt (fun s => ι s v)
      (ricciSharp (I := I) (S.family.metric t) x (ι t v)) J t)
    (h : F →L[ℝ] F →L[ℝ] ℝ)
    (hmetric : ∀ v w, (S.family.metric t).inner x (ι t v) (ι t w) = h v w)
    (b : Module.Basis Idx ℝ F) (hInv : Idx → Idx → ℝ)
    (hinv : ∀ i j,
      (∑ k, hInv i k * h (b k) (b j)) = (if i = j then 1 else 0) ∧
      (∑ k, h (b i) (b k) * hInv k j) = (if i = j then 1 else 0))
    (m : Fin 4 → Idx) :
    HasDerivWithinAt (fun s => S.base.rm04 s x (fun q => ι s (b (m q))))
      (roughLap0SField (S.family.metric t) (S.base.rm04 t) x
          (fun q => ι t (b (m q))) +
        2 * ((-bComp hInv (fun a b' c d => S.base.rm04 t x
              (vec4 (ι t (b a)) (ι t (b b')) (ι t (b c)) (ι t (b d))))
              (m 0) (m 1) (m 2) (m 3)) -
          (-bComp hInv (fun a b' c d => S.base.rm04 t x
              (vec4 (ι t (b a)) (ι t (b b')) (ι t (b c)) (ι t (b d))))
              (m 0) (m 1) (m 3) (m 2)) +
          (-bComp hInv (fun a b' c d => S.base.rm04 t x
              (vec4 (ι t (b a)) (ι t (b b')) (ι t (b c)) (ι t (b d))))
              (m 0) (m 2) (m 1) (m 3)) -
          (-bComp hInv (fun a b' c d => S.base.rm04 t x
              (vec4 (ι t (b a)) (ι t (b b')) (ι t (b c)) (ι t (b d))))
              (m 0) (m 3) (m 1) (m 2)))) J t := by
  have hderiv := riemann_pullback_hasDerivWithinAt_of_ricci_ode S hS t x ι hι
    (fun q => b (m q))
  rw [curvatureQuadraticCombination_apply_isometry_basis (S.family.metric t) x
    (ι t) h hmetric b hInv hinv] at hderiv
  exact hderiv.congr_deriv (by ring)

theorem riemann_pullback_tensor_hasDerivWithinAt_of_evolution
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (t : ℝ) (x : M)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (ι : ℝ → F ≃L[ℝ] TangentSpace I x) {J : Set ℝ}
    (hRm : HasDerivWithinAt (fun s => S.base.rm04 s x)
      (roughLap0SField (S.family.metric t) (S.base.rm04 t) x -
        (2 : ℝ) • curvatureQuadraticCombination (S.family.metric t) (S.base.rm04 t) x -
        ricciDrift04 (S.family.metric t) x) J t)
    (hι : ∀ v, HasDerivWithinAt (fun s => ι s v)
      (ricciSharp (I := I) (S.family.metric t) x (ι t v)) J t) :
    HasDerivWithinAt
      (fun s => (tensor0SSpaceFiberContinuousLinearEquiv (I := I) 4 x (S.base.rm04 s x)).compContinuousLinearMap
        (fun _ => (ι s).toContinuousLinearMap))
      ((tensor0SSpaceFiberContinuousLinearEquiv (I := I) 4 x
        (roughLap0SField (S.family.metric t) (S.base.rm04 t) x -
          (2 : ℝ) • curvatureQuadraticCombination (S.family.metric t) (S.base.rm04 t) x)).compContinuousLinearMap
        (fun _ => (ι t).toContinuousLinearMap)) J t := by
  let b := (coordBasisAt (I := I) x).map (ι t).symm.toLinearEquiv
  apply ContinuousMultilinearMap.hasDerivWithinAt_of_basis_eval b
  intro m
  have hd := riemann_pullback_hasDerivWithinAt_of_evolution S t x ι hRm hι
    (fun q => b (m q))
  simpa only [ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousLinearEquiv.coe_coe, tensor0SSpaceFiberContinuousLinearEquiv_apply_apply,
    Tensor0SSpace.sub_apply, Tensor0SSpace.smul_apply, smul_eq_mul] using hd

theorem riemann_pullback_tensor_hasDerivWithinAt_of_ricci_ode
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn S) (t : D.RegularTime) (x : M)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (ι : ℝ → F ≃L[ℝ] TangentSpace I x) {J : Set ℝ}
    (hι : ∀ v, HasDerivWithinAt (fun s => ι s v)
      (ricciSharp (I := I) (S.family.metric t) x (ι t v)) J t) :
    HasDerivWithinAt
      (fun s => (tensor0SSpaceFiberContinuousLinearEquiv (I := I) 4 x (S.base.rm04 s x)).compContinuousLinearMap
        (fun _ => (ι s).toContinuousLinearMap))
      ((tensor0SSpaceFiberContinuousLinearEquiv (I := I) 4 x
        (roughLap0SField (S.family.metric t) (S.base.rm04 t) x -
          (2 : ℝ) • curvatureQuadraticCombination (S.family.metric t) (S.base.rm04 t) x)).compContinuousLinearMap
        (fun _ => (ι t).toContinuousLinearMap)) J t :=
  riemann_pullback_tensor_hasDerivWithinAt_of_evolution S t x ι
    (riemann_tensor_hasDerivAt_of_solution S hS t x).hasDerivWithinAt hι

end DifferentialGeometry.PDE.RicciFlow

namespace DifferentialGeometry.PDE.RicciFlow

open Bundle
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
variable {V : M → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, NormedSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I]

private theorem rawBundleConnLap_pullback_riemann
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (t : ℝ)
    (ι : ∀ x, V x ≃L[ℝ] TangentSpace I x)
    (hι : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] E)) 1
      (fun x => TotalSpace.mk' (F →L[ℝ] E) x (ι x).toContinuousLinearMap))
    (x : M) :
    rawBundleConnLap (S.family.metric t)
      (CovariantDerivative.multilinear
        (CovariantDerivative.pullbackFiberwiseLinearEquiv
          (fun y => (ι y).toLinearEquiv) hι.clm_bundle_map (LeviCivita (S.family.metric t))) 4)
      (fun y => (S.base.rm04 t y).compContinuousLinearMap
        (fun _ => (ι y).toContinuousLinearMap)) x =
      (rawBundleConnLap (S.family.metric t)
        (CovariantDerivative.multilinear (LeviCivita (S.family.metric t)) 4)
        (fun y => S.base.rm04 t y) x).compContinuousLinearMap
          (fun _ => (ι x).toContinuousLinearMap) := by
  apply rawBundleConnLap_multilinear_pullbackFiberwiseLinearEquiv
    ι hι (S.family.metric t) (LeviCivita (S.family.metric t)) 4
  exact ((S.base.rm04 t).contMDiff x).of_le
    (show (2 : ℕ∞ω) ≤ ∞ from WithTop.coe_le_coe.mpr le_top)

theorem riemann_pullback_tensor_hasDerivWithinAt_laplacian_of_evolution
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (t : ℝ)
    (ι : ℝ → ∀ x, V x ≃L[ℝ] TangentSpace I x) {J : Set ℝ}
    (hι : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] E)) 1
      (fun x => TotalSpace.mk' (F →L[ℝ] E) x (ι t x).toContinuousLinearMap))
    (x : M)
    (hRm : HasDerivWithinAt (fun s => S.base.rm04 s x)
      (roughLap0SField (S.family.metric t) (S.base.rm04 t) x -
        (2 : ℝ) • curvatureQuadraticCombination (S.family.metric t) (S.base.rm04 t) x -
        ricciDrift04 (S.family.metric t) x) J t)
    (hode : ∀ v, HasDerivWithinAt (fun s => ι s x v)
      (ricciSharp (I := I) (S.family.metric t) x (ι t x v)) J t) :
    HasDerivWithinAt
      (fun s => (S.base.rm04 s x).compContinuousLinearMap
        (fun _ => (ι s x).toContinuousLinearMap))
      (rawBundleConnLap (S.family.metric t)
        (CovariantDerivative.multilinear
          (CovariantDerivative.pullbackFiberwiseLinearEquiv
            (fun y => (ι t y).toLinearEquiv) hι.clm_bundle_map
            (LeviCivita (S.family.metric t))) 4)
        (fun y => (S.base.rm04 t y).compContinuousLinearMap
          (fun _ => (ι t y).toContinuousLinearMap)) x -
        (2 : ℝ) • (curvatureQuadraticCombination (S.family.metric t)
          (S.base.rm04 t) x).compContinuousLinearMap
            (fun _ => (ι t x).toContinuousLinearMap)) J t := by
  have hd := riemann_pullback_tensor_hasDerivWithinAt_of_evolution S t x
    (fun s => ι s x) hRm hode
  apply hd.congr_deriv
  rw [rawBundleConnLap_pullback_riemann S t (ι t) hι x,
    rawBundleConnLap_multilinear_eq_roughLap0SField]
  rfl

theorem riemann_pullback_tensor_hasDerivWithinAt_laplacian_of_ricci_ode
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn S) (t : D.RegularTime)
    (ι : ℝ → ∀ x, V x ≃L[ℝ] TangentSpace I x) {J : Set ℝ}
    (hι : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] E)) 1
      (fun x => TotalSpace.mk' (F →L[ℝ] E) x (ι t x).toContinuousLinearMap))
    (x : M) (hode : ∀ v, HasDerivWithinAt (fun s => ι s x v)
      (ricciSharp (I := I) (S.family.metric t) x (ι t x v)) J t) :
    HasDerivWithinAt
      (fun s => (S.base.rm04 s x).compContinuousLinearMap
        (fun _ => (ι s x).toContinuousLinearMap))
      (rawBundleConnLap (S.family.metric t)
        (CovariantDerivative.multilinear
          (CovariantDerivative.pullbackFiberwiseLinearEquiv
            (fun y => (ι t y).toLinearEquiv) hι.clm_bundle_map
            (LeviCivita (S.family.metric t))) 4)
        (fun y => (S.base.rm04 t y).compContinuousLinearMap
          (fun _ => (ι t y).toContinuousLinearMap)) x -
        (2 : ℝ) • (curvatureQuadraticCombination (S.family.metric t)
          (S.base.rm04 t) x).compContinuousLinearMap
            (fun _ => (ι t x).toContinuousLinearMap)) J t :=
  riemann_pullback_tensor_hasDerivWithinAt_laplacian_of_evolution S t ι hι x
    (riemann_tensor_hasDerivAt_of_solution S hS t x).hasDerivWithinAt hode

theorem riemann_pullback_components_hasDerivWithinAt_laplacian_of_ricci_ode
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn S) (t : D.RegularTime)
    (ι : ℝ → ∀ x, V x ≃L[ℝ] TangentSpace I x) {J : Set ℝ}
    (hι : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] E)) 1
      (fun x => TotalSpace.mk' (F →L[ℝ] E) x (ι t x).toContinuousLinearMap))
    (x : M) (hode : ∀ v, HasDerivWithinAt (fun s => ι s x v)
      (ricciSharp (I := I) (S.family.metric t) x (ι t x v)) J t)
    (h : V x →L[ℝ] V x →L[ℝ] ℝ)
    (hmetric : ∀ v w, (S.family.metric t).inner x (ι t x v) (ι t x w) = h v w)
    {d : ℕ} (b : Module.Basis (Fin d) ℝ (V x)) (hInv : Fin d → Fin d → ℝ)
    (hinv : ∀ i j,
      (∑ k, hInv i k * h (b k) (b j)) = (if i = j then 1 else 0) ∧
      (∑ k, h (b i) (b k) * hInv k j) = (if i = j then 1 else 0))
    (m : Fin 4 → Fin d) :
    let R := fun a b' c d' => S.base.rm04 t x
      (vec4 (ι t x (b a)) (ι t x (b b')) (ι t x (b c)) (ι t x (b d')))
    HasDerivWithinAt (fun s => S.base.rm04 s x (fun q => ι s x (b (m q))))
      ((rawBundleConnLap (S.family.metric t)
          (CovariantDerivative.multilinear
            (CovariantDerivative.pullbackFiberwiseLinearEquiv
              (fun y => (ι t y).toLinearEquiv) hι.clm_bundle_map
              (LeviCivita (S.family.metric t))) 4)
          (fun y => (S.base.rm04 t y).compContinuousLinearMap
            (fun _ => (ι t y).toContinuousLinearMap)) x) (fun q => b (m q)) +
        2 * ((-bComp hInv R (m 0) (m 1) (m 2) (m 3)) -
          (-bComp hInv R (m 0) (m 1) (m 3) (m 2)) +
          (-bComp hInv R (m 0) (m 2) (m 1) (m 3)) -
          (-bComp hInv R (m 0) (m 3) (m 1) (m 2)))) J t := by
  have hd := riemann_pullback_components_hasDerivWithinAt_of_ricci_ode S hS t x
    (fun s => ι s x) hode h hmetric b hInv hinv m
  apply hd.congr_deriv
  rw [rawBundleConnLap_pullback_riemann S t (ι t) hι x,
    rawBundleConnLap_multilinear_eq_roughLap0SField]
  rfl

theorem exists_uhlenbeck_isometry_with_pulled_curvature_evolution
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn S)
    {J : Set ℝ} {t₀ : ℝ} (hJ : J.OrdConnected) (ht₀ : t₀ ∈ J)
    (hJD : J ⊆ D.regular)
    (h : RiemannianMetric V) (ι₀ : ∀ x, V x ≃L[ℝ] TangentSpace I x)
    (hι₀ : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] E)) ∞
      (fun x => (⟨x, (ι₀ x).toContinuousLinearMap⟩ : TotalSpace (F →L[ℝ] E)
        (fun x => V x →L[ℝ] TangentSpace I x))))
    (h₀ : ∀ x v w, (S.family.metric t₀).inner x (ι₀ x v) (ι₀ x w) = h.inner x v w) :
    ∃ ι : ℝ → ∀ x, V x ≃L[ℝ] TangentSpace I x,
      (∀ x, ι t₀ x = ι₀ x) ∧
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, F →L[ℝ] E)) ∞
        (fun p : ℝ × M => (⟨p.2, (ι p.1 p.2).toContinuousLinearMap⟩ :
          TotalSpace (F →L[ℝ] E) (fun x => V x →L[ℝ] TangentSpace I x)))
        (J ×ˢ (Set.univ : Set M)) ∧
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] F)) ∞
        (fun p : ℝ × M => (⟨p.2, (ι p.1 p.2).symm.toContinuousLinearMap⟩ :
          TotalSpace (E →L[ℝ] F) (fun x => TangentSpace I x →L[ℝ] V x)))
        (J ×ˢ (Set.univ : Set M)) ∧
      (∀ x v, ∀ t ∈ J, HasDerivWithinAt (fun s => ι s x v)
        (ricciSharp (I := I) (S.family.metric t) x (ι t x v)) J t) ∧
      (∀ t ∈ J, ∀ x v w,
        (S.family.metric t).inner x (ι t x v) (ι t x w) = h.inner x v w) ∧
      ∀ t ∈ J, ∃ hιt : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] E)) 1
        (fun x => TotalSpace.mk' (F →L[ℝ] E) x (ι t x).toContinuousLinearMap),
        ∀ x,
          HasDerivWithinAt
            (fun s => (S.base.rm04 s x).compContinuousLinearMap
              (fun _ => (ι s x).toContinuousLinearMap))
            (rawBundleConnLap (S.family.metric t)
              (CovariantDerivative.multilinear
                (CovariantDerivative.pullbackFiberwiseLinearEquiv
                  (fun y => (ι t y).toLinearEquiv) hιt.clm_bundle_map
                  (LeviCivita (S.family.metric t))) 4)
              (fun y => (S.base.rm04 t y).compContinuousLinearMap
                (fun _ => (ι t y).toContinuousLinearMap)) x -
              (2 : ℝ) • (curvatureQuadraticCombination (S.family.metric t)
                (S.base.rm04 t) x).compContinuousLinearMap
                  (fun _ => (ι t x).toContinuousLinearMap)) J t ∧
          ∀ (d : ℕ) (b : Module.Basis (Fin d) ℝ (V x)),
            let hInv := basisInvMetric (S.family.metric t₀) x
              (b.map (ι₀ x).toLinearEquiv)
            (∀ i j,
              (∑ k, hInv i k * h.inner x (b k) (b j)) = (if i = j then 1 else 0) ∧
              (∑ k, h.inner x (b i) (b k) * hInv k j) = (if i = j then 1 else 0)) ∧
            ∀ m : Fin 4 → Fin d,
              let R := fun a b' c d' => S.base.rm04 t x
                (vec4 (ι t x (b a)) (ι t x (b b')) (ι t x (b c)) (ι t x (b d')))
              HasDerivWithinAt
                (fun s => S.base.rm04 s x (fun q => ι s x (b (m q))))
                ((rawBundleConnLap (S.family.metric t)
                    (CovariantDerivative.multilinear
                      (CovariantDerivative.pullbackFiberwiseLinearEquiv
                        (fun y => (ι t y).toLinearEquiv) hιt.clm_bundle_map
                        (LeviCivita (S.family.metric t))) 4)
                    (fun y => (S.base.rm04 t y).compContinuousLinearMap
                      (fun _ => (ι t y).toContinuousLinearMap)) x) (fun q => b (m q)) +
                  2 * ((-bComp hInv R (m 0) (m 1) (m 2) (m 3)) -
                    (-bComp hInv R (m 0) (m 1) (m 3) (m 2)) +
                    (-bComp hInv R (m 0) (m 2) (m 1) (m 3)) -
                    (-bComp hInv R (m 0) (m 3) (m 1) (m 2)))) J t := by
  obtain ⟨ι, hinit, hsmooth, hinverse, hderiv, hmetric⟩ :=
    exists_uhlenbeck_isometry_on_interval S hS hJ ht₀ hJD h ι₀ hι₀ h₀
  refine ⟨ι, hinit, hsmooth, hinverse, hderiv, hmetric, ?_⟩
  intro t ht
  have hpair : ContMDiff I (𝓘(ℝ, ℝ).prod I) ∞ (fun x : M => (t, x)) :=
    contMDiff_const.prodMk contMDiff_id
  have hιt := (hsmooth.comp_contMDiff hpair (fun x => ⟨ht, Set.mem_univ x⟩)).of_le
    (show (1 : ℕ∞ω) ≤ ∞ from WithTop.coe_le_coe.mpr le_top)
  refine ⟨hιt, ?_⟩
  intro x
  refine ⟨riemann_pullback_tensor_hasDerivWithinAt_laplacian_of_ricci_ode S hS
    ⟨t, hJD ht⟩ ι hιt x (fun v => hderiv x v t ht), ?_⟩
  intro d b
  let hInv := basisInvMetric (S.family.metric t₀) x (b.map (ι₀ x).toLinearEquiv)
  have hinv : ∀ i j,
      (∑ k, hInv i k * h.inner x (b k) (b j)) = (if i = j then 1 else 0) ∧
      (∑ k, h.inner x (b i) (b k) * hInv k j) = (if i = j then 1 else 0) := by
    intro i j
    have hz := basisInvMetric_isInverse (I := I) (S.family.metric t₀) x
      (b.map (ι₀ x).toLinearEquiv) i j
    change (∑ k, hInv i k * (S.family.metric t₀).inner x
        (ι₀ x (b k)) (ι₀ x (b j))) = _ ∧
      (∑ k, (S.family.metric t₀).inner x (ι₀ x (b i)) (ι₀ x (b k)) * hInv k j) = _ at hz
    simpa only [h₀] using hz
  refine ⟨hinv, ?_⟩
  intro m
  exact riemann_pullback_components_hasDerivWithinAt_laplacian_of_ricci_ode S hS
    ⟨t, hJD ht⟩ ι hιt x (fun v => hderiv x v t ht)
    (h.inner x) (hmetric t ht x) b hInv hinv m

end DifferentialGeometry.PDE.RicciFlow
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Estimates/Uhlenbeck/PulledCurvatureEvolution.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Estimates/Uhlenbeck/CurvatureOperatorEvolution.lean ======
section


set_option autoImplicit false

noncomputable section

open Bundle
open DifferentialGeometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Curvature.DimensionThree
open DifferentialGeometry.Tensor0SBundle
open scoped Bundle Manifold ContDiff RealInnerProductSpace

namespace DifferentialGeometry.PDE.RicciFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

private theorem riemann_pullback_isAlgCurvForm
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (t : ℝ) (x : M)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (ι : F ≃L[ℝ] TangentSpace I x) :
    IsAlgCurvForm (fun a b c d =>
      (S.base.rm04 t x).compContinuousLinearMap (fun _ => ι.toContinuousLinearMap) ![a, b, c, d]) := by
  have hT := mem_algebraicCurvatureTensorSubmodule.mp
    (metricRm04At_mem_algebraicCurvatureTensorSubmodule (I := I) (S.base.metric t) x)
  change IsAlgCurvForm (fun a b c d => S.base.rm04 t x ![a, b, c, d]) at hT
  exact hT.compContinuousLinearMap ι.toContinuousLinearMap

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  [IsContMDiffRiemannianBundle I ∞ F V]

omit [ContMDiffVectorBundle ∞ F V I] [IsContMDiffRiemannianBundle I ∞ F V] in
private theorem riemann_pullback_contMDiff
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (t : ℝ)
    (ι : ∀ x, V x ≃L[ℝ] TangentSpace I x)
    (hι : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] E)) ∞
      (fun x => TotalSpace.mk' (F →L[ℝ] E) x (ι x).toContinuousLinearMap)) :
    ContMDiff I (I.prod 𝓘(ℝ, ContinuousMultilinearMap ℝ (fun _ : Fin 4 => F) ℝ)) ∞
      (fun x => TotalSpace.mk'
        (ContinuousMultilinearMap ℝ (fun _ : Fin 4 => F) ℝ)
        (E := Bundle.continuousMultilinearMap ℝ 4 F V) x
        ((S.base.rm04 t x).compContinuousLinearMap (fun _ => (ι x).toContinuousLinearMap))) := by
  exact (S.base.rm04 t).contMDiff.multilinear_bundle_comp (fun _ => hι)

end DifferentialGeometry.PDE.RicciFlow

namespace DifferentialGeometry.PDE.RicciFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  [IsContMDiffRiemannianBundle I ∞ F V]

theorem traceNormalizedCurvatureEndomorphism_pullback_hasDerivWithinAt_of_evolution
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (t : ℝ)
    (ι : ℝ → ∀ x, V x ≃L[ℝ] TangentSpace I x) {J : Set ℝ}
    (hι : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] E)) ∞
      (fun x => TotalSpace.mk' (F →L[ℝ] E) x (ι t x).toContinuousLinearMap))
    (hmetric : ∀ x v w, (S.family.metric t).inner x (ι t x v) (ι t x w) = ⟪v, w⟫)
    (x : M) (hdim : Module.finrank ℝ (V x) = 3)
    (hRm : HasDerivWithinAt (fun s => S.base.rm04 s x)
      (roughLap0SField (S.family.metric t) (S.base.rm04 t) x -
        (2 : ℝ) • curvatureQuadraticCombination (S.family.metric t) (S.base.rm04 t) x -
        ricciDrift04 (S.family.metric t) x) J t)
    (hode : ∀ v, HasDerivWithinAt (fun s => ι s x v)
      (ricciSharp (I := I) (S.family.metric t) x (ι t x v)) J t) :
    letI : ∀ y, FiniteDimensional ℝ (V y) := fun y => VectorBundle.finiteDimensional ℝ F V y
    letI := Bundle.ExteriorPower.totalSpaceTopology F V 2
    letI := Bundle.ExteriorPower.fiberBundle F V 2
    letI := Bundle.ExteriorPower.vector_bundle F V 2
    letI := Bundle.ExteriorPower.contMDiffVectorBundle (IB := I) (n := ∞) F V 2
    let hι₁ := hι.of_le (show (1 : ℕ∞ω) ≤ ∞ from by simp)
    let cov := CovariantDerivative.pullbackFiberwiseLinearEquiv
      (fun y => (ι t y).toLinearEquiv) hι₁.clm_bundle_map (LeviCivita (S.family.metric t))
    let R := fun s y => exteriorPower.traceNormalizedCurvatureEndomorphism
      ((S.base.rm04 s y).compContinuousLinearMap (fun _ => (ι s y).toContinuousLinearMap))
      (riemann_pullback_isAlgCurvForm S s y (ι s y))
    HasDerivWithinAt (fun s => R s x)
      (rawBundleEndomorphismConnLap (S.family.metric t) (cov.exteriorPower 2) (R t) x +
        (curvatureOperatorReactionEndomorphism3 (R t x).toLinearMap).toContinuousLinearMap) J t := by
  dsimp only
  let : ∀ y, FiniteDimensional ℝ (V y) := fun y => VectorBundle.finiteDimensional ℝ F V y
  let := Bundle.ExteriorPower.totalSpaceTopology F V 2
  let := Bundle.ExteriorPower.fiberBundle F V 2
  let := Bundle.ExteriorPower.vector_bundle F V 2
  let := Bundle.ExteriorPower.contMDiffVectorBundle (IB := I) (n := ∞) F V 2
  let hι₁ := hι.of_le (show (1 : ℕ∞ω) ≤ ∞ from by simp)
  let cov := CovariantDerivative.pullbackFiberwiseLinearEquiv
    (fun y => (ι t y).toLinearEquiv) hι₁.clm_bundle_map (LeviCivita (S.family.metric t))
  let T := fun s y => (S.base.rm04 s y).compContinuousLinearMap
    (fun _ => (ι s y).toContinuousLinearMap)
  let hT := fun s y => riemann_pullback_isAlgCurvForm S s y (ι s y)
  let R := fun s y => exteriorPower.traceNormalizedCurvatureEndomorphism (T s y) (hT s y)
  have hTsmooth := riemann_pullback_contMDiff S t (ι t) hι
  have hRsmooth := Bundle.ExteriorPower.contMDiff_traceNormalizedCurvatureEndomorphism F V
    2 (WithTop.coe_le_coe.mpr le_top) (T t) (hT t)
      (hTsmooth.of_le (WithTop.coe_le_coe.mpr le_top))
  let : CompleteSpace F := FiniteDimensional.complete ℝ F
  have hιinv : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] F)) ∞
      (fun y => TotalSpace.mk' (E →L[ℝ] F) y (ι t y).symm.toContinuousLinearMap) := by
    simpa only [ContinuousLinearMap.inverse_equiv] using
      hι.clm_bundle_inverse (fun _ => ContinuousLinearMap.isInvertible_equiv)
  let hcov : CovariantDerivative.ContMDiffCovariantDerivative cov ∞ :=
    CovariantDerivative.ContMDiffCovariantDerivative.pullbackFiberwiseLinearEquiv
      (fun y => (ι t y).toLinearEquiv) hι.clm_bundle_map hιinv.clm_bundle_map
      (LeviCivita (S.family.metric t))
  have hcompat : cov.IsMetricCompatible :=
    CovariantDerivative.isMetricCompatible_pullback_leviCivita
      (S.family.metric t) (ι t) hι₁ hmetric
  let L := (exteriorPower.endomorphismTensorLinear (E := V x) 2).toContinuousLinearMap
  apply L.hasDerivWithinAt_of_injective (exteriorPower.endomorphismTensor_injective 2)
  have hd := riemann_pullback_tensor_hasDerivWithinAt_laplacian_of_evolution
    S t ι hι₁ x hRm hode
  have hrep : (fun y => exteriorPower.endomorphismTensor 2 (R t y)) =
      (fun y => (-2 : ℝ) • T t y) := by
    funext y
    exact exteriorPower.endomorphismTensor_traceNormalizedCurvatureEndomorphism (T t y) (hT t y)
  have hlap := hcompat.rawBundleConnLap_multilinear_endomorphismTensor 2
    (S.family.metric t) (R t) hRsmooth x
  rw [hrep, rawBundleConnLap_const_smul (S.family.metric t) (cov.multilinear 4)
    inferInstance (T t) (hTsmooth.of_le (WithTop.coe_le_coe.mpr le_top)) (-2) x] at hlap
  have hreaction := endomorphismTensor_curvatureOperatorReactionEndomorphism3_pullback
    (S.family.metric t) x (ι t x) (hmetric x) hdim (S.base.rm04 t)
    (by
      convert hT t x using 1
      ext a c d e
      change S.base.rm04 t x ![ι t x a, ι t x c, ι t x d, ι t x e] =
        S.base.rm04 t x (fun q => ι t x (![a, c, d, e] q))
      congr 1
      ext q
      fin_cases q <;> rfl)
  convert hd.const_smul (-2 : ℝ) using 1
  · funext s
    exact exteriorPower.endomorphismTensor_traceNormalizedCurvatureEndomorphism (T s x) (hT s x)
  · rw [map_add]
    change exteriorPower.endomorphismTensor 2
        (rawBundleEndomorphismConnLap (S.family.metric t) (cov.exteriorPower 2) (R t) x) +
        exteriorPower.endomorphismTensor 2
          (curvatureOperatorReactionEndomorphism3 (R t x).toLinearMap).toContinuousLinearMap = _
    erw [rawBundleEndomorphismConnLap_def, ← hlap, hreaction]
    module

theorem traceNormalizedCurvatureEndomorphism_pullback_hasDerivWithinAt_of_ricci_ode
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn S) (t : D.RegularTime)
    (ι : ℝ → ∀ x, V x ≃L[ℝ] TangentSpace I x) {J : Set ℝ}
    (hι : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] E)) ∞
      (fun x => TotalSpace.mk' (F →L[ℝ] E) x (ι t x).toContinuousLinearMap))
    (hmetric : ∀ x v w, (S.family.metric t).inner x (ι t x v) (ι t x w) = ⟪v, w⟫)
    (x : M) (hdim : Module.finrank ℝ (V x) = 3)
    (hode : ∀ v, HasDerivWithinAt (fun s => ι s x v)
      (ricciSharp (I := I) (S.family.metric t) x (ι t x v)) J t) :
    letI : ∀ y, FiniteDimensional ℝ (V y) := fun y => VectorBundle.finiteDimensional ℝ F V y
    letI := Bundle.ExteriorPower.totalSpaceTopology F V 2
    letI := Bundle.ExteriorPower.fiberBundle F V 2
    letI := Bundle.ExteriorPower.vector_bundle F V 2
    letI := Bundle.ExteriorPower.contMDiffVectorBundle (IB := I) (n := ∞) F V 2
    let hι₁ := hι.of_le (show (1 : ℕ∞ω) ≤ ∞ from by simp)
    let cov := CovariantDerivative.pullbackFiberwiseLinearEquiv
      (fun y => (ι t y).toLinearEquiv) hι₁.clm_bundle_map (LeviCivita (S.family.metric t))
    let R := fun s y => exteriorPower.traceNormalizedCurvatureEndomorphism
      ((S.base.rm04 s y).compContinuousLinearMap (fun _ => (ι s y).toContinuousLinearMap))
      (riemann_pullback_isAlgCurvForm S s y (ι s y))
    HasDerivWithinAt (fun s => R s x)
      (rawBundleEndomorphismConnLap (S.family.metric t) (cov.exteriorPower 2) (R t) x +
        (curvatureOperatorReactionEndomorphism3 (R t x).toLinearMap).toContinuousLinearMap) J t :=
  traceNormalizedCurvatureEndomorphism_pullback_hasDerivWithinAt_of_evolution S t ι hι hmetric x hdim
    (riemann_tensor_hasDerivAt_of_solution S hS t x).hasDerivWithinAt hode

end DifferentialGeometry.PDE.RicciFlow

namespace DifferentialGeometry.PDE.RicciFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  [IsContMDiffRiemannianBundle I ∞ F V]

theorem exists_uhlenbeck_isometry_with_traceNormalizedCurvatureEndomorphism_evolution
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn S) (hdim : Module.finrank ℝ F = 3)
    {J : Set ℝ} {t₀ : ℝ} (hJ : J.OrdConnected) (ht₀ : t₀ ∈ J)
    (hJD : J ⊆ D.regular) (ι₀ : ∀ x, V x ≃L[ℝ] TangentSpace I x)
    (hι₀ : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] E)) ∞
      (fun x => TotalSpace.mk' (F →L[ℝ] E) x (ι₀ x).toContinuousLinearMap))
    (h₀ : ∀ x v w, (S.family.metric t₀).inner x (ι₀ x v) (ι₀ x w) = ⟪v, w⟫) :
    ∃ ι : ℝ → ∀ x, V x ≃L[ℝ] TangentSpace I x,
      (∀ x, ι t₀ x = ι₀ x) ∧
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, F →L[ℝ] E)) ∞
        (fun p : ℝ × M => TotalSpace.mk' (F →L[ℝ] E) p.2
          (E := fun x => V x →L[ℝ] TangentSpace I x)
          (ι p.1 p.2).toContinuousLinearMap) (J ×ˢ (Set.univ : Set M)) ∧
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] F)) ∞
        (fun p : ℝ × M => TotalSpace.mk' (E →L[ℝ] F) p.2
          (E := fun x => TangentSpace I x →L[ℝ] V x)
          (ι p.1 p.2).symm.toContinuousLinearMap) (J ×ˢ (Set.univ : Set M)) ∧
      (∀ x v, ∀ t ∈ J, HasDerivWithinAt (fun s => ι s x v)
        (ricciSharp (I := I) (S.family.metric t) x (ι t x v)) J t) ∧
      (∀ t ∈ J, ∀ x v w,
        (S.family.metric t).inner x (ι t x v) (ι t x w) = ⟪v, w⟫) ∧
      ∀ t ∈ J, ∃ hιt : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] E)) ∞
          (fun x => TotalSpace.mk' (F →L[ℝ] E) x (ι t x).toContinuousLinearMap),
        letI : ∀ y, FiniteDimensional ℝ (V y) :=
          fun y => VectorBundle.finiteDimensional ℝ F V y
        letI := Bundle.ExteriorPower.totalSpaceTopology F V 2
        letI := Bundle.ExteriorPower.fiberBundle F V 2
        letI := Bundle.ExteriorPower.vector_bundle F V 2
        letI := Bundle.ExteriorPower.contMDiffVectorBundle (IB := I) (n := ∞) F V 2
        let hι₁ := hιt.of_le (show (1 : ℕ∞ω) ≤ ∞ from by simp)
        let cov := CovariantDerivative.pullbackFiberwiseLinearEquiv
          (fun y => (ι t y).toLinearEquiv) hι₁.clm_bundle_map (LeviCivita (S.family.metric t))
        let R := fun s y => exteriorPower.traceNormalizedCurvatureEndomorphism
          ((S.base.rm04 s y).compContinuousLinearMap (fun _ => (ι s y).toContinuousLinearMap))
          (riemann_pullback_isAlgCurvForm S s y (ι s y))
        ∀ x, HasDerivWithinAt (fun s => R s x)
          (rawBundleEndomorphismConnLap (S.family.metric t) (cov.exteriorPower 2) (R t) x +
            (curvatureOperatorReactionEndomorphism3 (R t x).toLinearMap).toContinuousLinearMap)
          J t := by
  obtain ⟨ι, hinit, hsmooth, hinverse, hderiv, hmetric⟩ :=
    exists_uhlenbeck_isometry_on_interval (F := F) (V := V) S hS hJ ht₀ hJD
      (RiemannianMetric.ofInnerProductSpace V) ι₀ hι₀ h₀
  refine ⟨ι, hinit, hsmooth, hinverse, hderiv, hmetric, ?_⟩
  intro t ht
  have hpair : ContMDiff I (𝓘(ℝ, ℝ).prod I) ∞ (fun x : M => (t, x)) :=
    contMDiff_const.prodMk contMDiff_id
  have hιt := hsmooth.comp_contMDiff hpair (fun x => ⟨ht, Set.mem_univ x⟩)
  refine ⟨hιt, ?_⟩
  dsimp only
  intro x
  exact traceNormalizedCurvatureEndomorphism_pullback_hasDerivWithinAt_of_ricci_ode
    (F := F) (V := V) S hS ⟨t, hJD ht⟩ ι hιt (hmetric t ht) x
    ((VectorBundle.finrank_eq ℝ F V x).trans hdim) (fun v => hderiv x v t ht)

theorem traceNormalizedCurvatureSelfAdjoint_pullback_hasDerivWithinAt_of_evolution
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (t : ℝ)
    (ι : ℝ → ∀ x, V x ≃L[ℝ] TangentSpace I x) {J : Set ℝ}
    (hι : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] E)) ∞
      (fun x => TotalSpace.mk' (F →L[ℝ] E) x (ι t x).toContinuousLinearMap))
    (hmetric : ∀ x v w, (S.family.metric t).inner x (ι t x v) (ι t x w) = ⟪v, w⟫)
    (x : M) (hdim : Module.finrank ℝ (V x) = 3)
    (hRm : HasDerivWithinAt (fun s => S.base.rm04 s x)
      (roughLap0SField (S.family.metric t) (S.base.rm04 t) x -
        (2 : ℝ) • curvatureQuadraticCombination (S.family.metric t) (S.base.rm04 t) x -
        ricciDrift04 (S.family.metric t) x) J t)
    (hode : ∀ v, HasDerivWithinAt (fun s => ι s x v)
      (ricciSharp (I := I) (S.family.metric t) x (ι t x v)) J t) :
    letI : ∀ y, FiniteDimensional ℝ (V y) := fun y => VectorBundle.finiteDimensional ℝ F V y
    letI := Bundle.ExteriorPower.totalSpaceTopology F V 2
    letI := Bundle.ExteriorPower.fiberBundle F V 2
    letI := Bundle.ExteriorPower.vector_bundle F V 2
    letI := Bundle.ExteriorPower.contMDiffVectorBundle (IB := I) (n := ∞) F V 2
    letI := Bundle.ExteriorPower.isContMDiffRiemannianBundle (IB := I) (n := ∞) F V 2
    let P := selfAdjointSubbundle (I := I) (F := ⋀[ℝ]^2 F)
      (V := fun y => ⋀[ℝ]^2 (V y)) (n := ∞)
    letI := P.totalSpaceTopology
    letI := P.fiberBundle
    let hι₁ := hι.of_le (show (1 : ℕ∞ω) ≤ ∞ from by simp)
    let cov := CovariantDerivative.pullbackFiberwiseLinearEquiv
      (fun y => (ι t y).toLinearEquiv) hι₁.clm_bundle_map (LeviCivita (S.family.metric t))
    let hc := CovariantDerivative.isMetricCompatible_pullback_leviCivita
      (S.family.metric t) (ι t) hι₁ hmetric
    let T := fun s y => (S.base.rm04 s y).compContinuousLinearMap
      (fun _ => (ι s y).toContinuousLinearMap)
    let hT := fun s y => riemann_pullback_isAlgCurvForm S s y (ι s y)
    let R : ℝ → ∀ y, P.fiber y := fun s y =>
      exteriorPower.traceNormalizedCurvatureSelfAdjoint (T s y) (hT s y)
    let Q : P.fiber x := curvatureOperatorReactionSelfAdjoint3 (R t x)
    HasDerivWithinAt (fun s => R s x)
      (rawBundleConnLap (F := Fin P.rank → ℝ) (V := fun y => P.fiber y)
        (S.family.metric t)
        ((cov.exteriorPower 2).selfAdjoint
          (F := ⋀[ℝ]^2 F) (V := fun y => ⋀[ℝ]^2 (V y))
          (hc.exteriorPower 2)) (R t) x + Q) J t := by
  dsimp only
  let : ∀ y, FiniteDimensional ℝ (V y) := fun y => VectorBundle.finiteDimensional ℝ F V y
  let := Bundle.ExteriorPower.totalSpaceTopology F V 2
  let := Bundle.ExteriorPower.fiberBundle F V 2
  let := Bundle.ExteriorPower.vector_bundle F V 2
  let := Bundle.ExteriorPower.contMDiffVectorBundle (IB := I) (n := ∞) F V 2
  let := Bundle.ExteriorPower.isContMDiffRiemannianBundle (IB := I) (n := ∞) F V 2
  let P := selfAdjointSubbundle (I := I) (F := ⋀[ℝ]^2 F)
    (V := fun y => ⋀[ℝ]^2 (V y)) (n := ∞)
  let := P.totalSpaceTopology
  let := P.fiberBundle
  let hι₁ := hι.of_le (show (1 : ℕ∞ω) ≤ ∞ from by simp)
  let cov := CovariantDerivative.pullbackFiberwiseLinearEquiv
    (fun y => (ι t y).toLinearEquiv) hι₁.clm_bundle_map (LeviCivita (S.family.metric t))
  have hc : cov.IsMetricCompatible :=
    CovariantDerivative.isMetricCompatible_pullback_leviCivita
      (S.family.metric t) (ι t) hι₁ hmetric
  let : CompleteSpace F := FiniteDimensional.complete ℝ F
  have hιinv : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] F)) ∞
      (fun y => TotalSpace.mk' (E →L[ℝ] F) y (ι t y).symm.toContinuousLinearMap) := by
    simpa only [ContinuousLinearMap.inverse_equiv] using
      hι.clm_bundle_inverse (fun _ => ContinuousLinearMap.isInvertible_equiv)
  let : CovariantDerivative.ContMDiffCovariantDerivative cov ∞ :=
    CovariantDerivative.ContMDiffCovariantDerivative.pullbackFiberwiseLinearEquiv
      (fun y => (ι t y).toLinearEquiv) hι.clm_bundle_map hιinv.clm_bundle_map
      (LeviCivita (S.family.metric t))
  let T := fun s y => (S.base.rm04 s y).compContinuousLinearMap
    (fun _ => (ι s y).toContinuousLinearMap)
  let hT := fun s y => riemann_pullback_isAlgCurvForm S s y (ι s y)
  have h := traceNormalizedCurvatureEndomorphism_pullback_hasDerivWithinAt_of_evolution
    (F := F) (V := V) S t ι hι hmetric x hdim hRm hode
  exact hc.hasDerivWithinAt_traceNormalizedCurvatureSelfAdjoint (F := F) (V := V)
    (S.family.metric t) T hT t (riemann_pullback_contMDiff S t (ι t) hι) x J h

theorem traceNormalizedCurvatureSelfAdjoint_pullback_hasDerivWithinAt_of_ricci_ode
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn S) (t : D.RegularTime)
    (ι : ℝ → ∀ x, V x ≃L[ℝ] TangentSpace I x) {J : Set ℝ}
    (hι : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] E)) ∞
      (fun x => TotalSpace.mk' (F →L[ℝ] E) x (ι t x).toContinuousLinearMap))
    (hmetric : ∀ x v w, (S.family.metric t).inner x (ι t x v) (ι t x w) = ⟪v, w⟫)
    (x : M) (hdim : Module.finrank ℝ (V x) = 3)
    (hode : ∀ v, HasDerivWithinAt (fun s => ι s x v)
      (ricciSharp (I := I) (S.family.metric t) x (ι t x v)) J t) :
    letI : ∀ y, FiniteDimensional ℝ (V y) := fun y => VectorBundle.finiteDimensional ℝ F V y
    letI := Bundle.ExteriorPower.totalSpaceTopology F V 2
    letI := Bundle.ExteriorPower.fiberBundle F V 2
    letI := Bundle.ExteriorPower.vector_bundle F V 2
    letI := Bundle.ExteriorPower.contMDiffVectorBundle (IB := I) (n := ∞) F V 2
    letI := Bundle.ExteriorPower.isContMDiffRiemannianBundle (IB := I) (n := ∞) F V 2
    let P := selfAdjointSubbundle (I := I) (F := ⋀[ℝ]^2 F)
      (V := fun y => ⋀[ℝ]^2 (V y)) (n := ∞)
    letI := P.totalSpaceTopology
    letI := P.fiberBundle
    let hι₁ := hι.of_le (show (1 : ℕ∞ω) ≤ ∞ from by simp)
    let cov := CovariantDerivative.pullbackFiberwiseLinearEquiv
      (fun y => (ι t y).toLinearEquiv) hι₁.clm_bundle_map (LeviCivita (S.family.metric t))
    let hc := CovariantDerivative.isMetricCompatible_pullback_leviCivita
      (S.family.metric t) (ι t) hι₁ hmetric
    let T := fun s y => (S.base.rm04 s y).compContinuousLinearMap
      (fun _ => (ι s y).toContinuousLinearMap)
    let hT := fun s y => riemann_pullback_isAlgCurvForm S s y (ι s y)
    let R : ℝ → ∀ y, P.fiber y := fun s y =>
      exteriorPower.traceNormalizedCurvatureSelfAdjoint (T s y) (hT s y)
    let Q : P.fiber x := curvatureOperatorReactionSelfAdjoint3 (R t x)
    HasDerivWithinAt (fun s => R s x)
      (rawBundleConnLap (F := Fin P.rank → ℝ) (V := fun y => P.fiber y)
        (S.family.metric t)
        ((cov.exteriorPower 2).selfAdjoint
          (F := ⋀[ℝ]^2 F) (V := fun y => ⋀[ℝ]^2 (V y))
          (hc.exteriorPower 2)) (R t) x + Q) J t :=
  traceNormalizedCurvatureSelfAdjoint_pullback_hasDerivWithinAt_of_evolution S t ι hι hmetric x hdim
    (riemann_tensor_hasDerivAt_of_solution S hS t x).hasDerivWithinAt hode

theorem exists_uhlenbeck_isometry_with_traceNormalizedCurvatureSelfAdjoint_evolution
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn S) (hdim : Module.finrank ℝ F = 3)
    {J : Set ℝ} {t₀ : ℝ} (hJ : J.OrdConnected) (ht₀ : t₀ ∈ J)
    (hJD : J ⊆ D.regular) (ι₀ : ∀ x, V x ≃L[ℝ] TangentSpace I x)
    (hι₀ : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] E)) ∞
      (fun x => TotalSpace.mk' (F →L[ℝ] E) x (ι₀ x).toContinuousLinearMap))
    (h₀ : ∀ x v w, (S.family.metric t₀).inner x (ι₀ x v) (ι₀ x w) = ⟪v, w⟫) :
    ∃ ι : ℝ → ∀ x, V x ≃L[ℝ] TangentSpace I x,
      (∀ x, ι t₀ x = ι₀ x) ∧
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, F →L[ℝ] E)) ∞
        (fun p : ℝ × M => TotalSpace.mk' (F →L[ℝ] E) p.2
          (E := fun x => V x →L[ℝ] TangentSpace I x)
          (ι p.1 p.2).toContinuousLinearMap) (J ×ˢ (Set.univ : Set M)) ∧
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] F)) ∞
        (fun p : ℝ × M => TotalSpace.mk' (E →L[ℝ] F) p.2
          (E := fun x => TangentSpace I x →L[ℝ] V x)
          (ι p.1 p.2).symm.toContinuousLinearMap) (J ×ˢ (Set.univ : Set M)) ∧
      (∀ x v, ∀ t ∈ J, HasDerivWithinAt (fun s => ι s x v)
        (ricciSharp (I := I) (S.family.metric t) x (ι t x v)) J t) ∧
      ∃ hmetric : ∀ t ∈ J, ∀ x v w,
          (S.family.metric t).inner x (ι t x v) (ι t x w) = ⟪v, w⟫,
        ∀ t ht, ∃ hιt : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] E)) ∞
            (fun x => TotalSpace.mk' (F →L[ℝ] E) x (ι t x).toContinuousLinearMap),
          letI : ∀ y, FiniteDimensional ℝ (V y) :=
            fun y => VectorBundle.finiteDimensional ℝ F V y
          letI := Bundle.ExteriorPower.totalSpaceTopology F V 2
          letI := Bundle.ExteriorPower.fiberBundle F V 2
          letI := Bundle.ExteriorPower.vector_bundle F V 2
          letI := Bundle.ExteriorPower.contMDiffVectorBundle (IB := I) (n := ∞) F V 2
          letI := Bundle.ExteriorPower.isContMDiffRiemannianBundle (IB := I) (n := ∞) F V 2
          let P := selfAdjointSubbundle (I := I) (F := ⋀[ℝ]^2 F)
            (V := fun y => ⋀[ℝ]^2 (V y)) (n := ∞)
          letI := P.totalSpaceTopology
          letI := P.fiberBundle
          let hι₁ := hιt.of_le (show (1 : ℕ∞ω) ≤ ∞ from by simp)
          let cov := CovariantDerivative.pullbackFiberwiseLinearEquiv
            (fun y => (ι t y).toLinearEquiv) hι₁.clm_bundle_map (LeviCivita (S.family.metric t))
          let hc := CovariantDerivative.isMetricCompatible_pullback_leviCivita
            (S.family.metric t) (ι t) hι₁ (hmetric t ht)
          let T := fun s y => (S.base.rm04 s y).compContinuousLinearMap
            (fun _ => (ι s y).toContinuousLinearMap)
          let hT := fun s y => riemann_pullback_isAlgCurvForm S s y (ι s y)
          let R : ℝ → ∀ y, P.fiber y := fun s y =>
            exteriorPower.traceNormalizedCurvatureSelfAdjoint (T s y) (hT s y)
          ∀ x, let Q : P.fiber x := curvatureOperatorReactionSelfAdjoint3 (R t x)
            HasDerivWithinAt (fun s => R s x)
              (rawBundleConnLap (F := Fin P.rank → ℝ) (V := fun y => P.fiber y)
                (S.family.metric t)
                ((cov.exteriorPower 2).selfAdjoint
                  (F := ⋀[ℝ]^2 F) (V := fun y => ⋀[ℝ]^2 (V y))
                  (hc.exteriorPower 2)) (R t) x + Q) J t := by
  have he := exists_uhlenbeck_isometry_on_interval (F := F) (V := V) S hS hJ ht₀ hJD
      (RiemannianMetric.ofInnerProductSpace V) ι₀ hι₀ h₀
  rcases he with ⟨ι, hinit, hsmooth, hinverse, hderiv, hmetric⟩
  refine ⟨ι, hinit, hsmooth, hinverse, hderiv, hmetric, ?_⟩
  intro t ht
  have hpair : ContMDiff I (𝓘(ℝ, ℝ).prod I) ∞ (fun x : M => (t, x)) :=
    contMDiff_const.prodMk contMDiff_id
  have hιt := hsmooth.comp_contMDiff hpair (fun x => ⟨ht, Set.mem_univ x⟩)
  refine ⟨hιt, ?_⟩
  dsimp only
  intro x
  exact traceNormalizedCurvatureSelfAdjoint_pullback_hasDerivWithinAt_of_ricci_ode
    (F := F) (V := V) S hS ⟨t, hJD ht⟩ ι hιt (hmetric t ht) x
    ((VectorBundle.finrank_eq ℝ F V x).trans hdim) (fun v => hderiv x v t ht)


end DifferentialGeometry.PDE.RicciFlow
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Estimates/Uhlenbeck/CurvatureOperatorEvolution.lean ======
