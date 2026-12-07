-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Connection/Laplacian/Trivial.lean, DifferentialGeometry/Geometry/Connection/TensorNabla/HomTrace.lean, DifferentialGeometry/Geometry/Connection/Laplacian/Trace.lean, DifferentialGeometry/Analysis/Parabolic/MaximumPrinciple/TraceScalarization.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Analysis.InnerProductSpace.Trace
import Submission.DG.Geometry.Connection.Laplacian.VectorBundle
import Submission.DG.Geometry.Connection.Trivial
import Submission.DG.Geometry.Operator.Hessian.Trace.Realization
import Submission.DG.Geometry.Connection.MetricCompatibility.Hom
import Submission.DG.Geometry.Connection.Laplacian.Map
import Submission.DG.Bundle.ContinuousLinearMapSection.Basic
import Submission.DG.Analysis.Parabolic.MaximumPrinciple.Scalar.Weak

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Connection/Laplacian/Trivial.lean ======
section


noncomputable section

open Bundle
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open scoped BigOperators
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

theorem rawBundleConnLap_trivial_eq_laplacian [BoundarylessManifold I M]
    (g : SmoothRiemannianMetric I M) {f : M → ℝ} {x : M} (hf : ContMDiffAt I 𝓘(ℝ) 2 f x) :
    rawBundleConnLap g (CovariantDerivative.trivial I M ℝ) f x =
      laplacian (LeviCivita g) g f x := by
  let _ : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let targetNorm : ∀ y : M, NormedAddCommGroup (TangentSpace I y) := fun y =>
    Bundle.instNormedAddCommGroupOfRiemannianBundleOfIsTopologicalAddGroupOfContinuousConstSMulReal y
  let _ : ∀ y : M, SeminormedAddCommGroup (TangentSpace I y) :=
    fun y => (targetNorm y).toSeminormedAddCommGroup
  let _ : ∀ y : M, InnerProductSpace ℝ (TangentSpace I y) := fun y => Bundle.instInnerProductSpaceReal y
  let frame : Fin (Module.finrank ℝ E) → TangentSpace I x := fun i => smoothOrthoFrame g x i x
  have hframe : Orthonormal ℝ frame := by
    rw [orthonormal_iff_ite]
    intro i j
    let _ : NeZero (Module.finrank ℝ E) := ⟨Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le i.val) i.isLt)⟩
    exact smoothOrthoFrame_orthonormal_at_center g x i j
  have hcard : Fintype.card (Fin (Module.finrank ℝ E)) = Module.finrank ℝ (TangentSpace I x) := by
    rw [Fintype.card_fin]
    rfl
  let b := OrthonormalBasis.mk hframe
    ((hframe.linearIndependent.span_eq_top_of_card_eq_finrank' hcard).ge)
  rw [laplacian, divergence, LinearMap.trace_eq_sum_inner _ b, rawBundleConnLap_def]
  apply Finset.sum_congr rfl
  intro i _
  let _ : NeZero (Module.finrank ℝ E) := ⟨Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le i.val) i.isLt)⟩
  have hX := (smoothOrthoFrame_smooth g x i).mdifferentiableAt (x := x) (by simp)
  have hfSection : ContMDiffAt I (I.prod 𝓘(ℝ, ℝ)) 2 (T% f) x :=
    (contMDiffAt_section (F := ℝ) (E := Bundle.Trivial M ℝ) x).mpr hf
  have hθ := ((CovariantDerivative.trivial_contMDiff I M ℝ ∞).contMDiffAt
    (m := 1) hfSection (by norm_num)).mdifferentiableAt one_ne_zero
  change MDifferentiableAt I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ))
    (fun y => (⟨y, mvfderiv I f y⟩ : TotalSpace (E →L[ℝ] ℝ)
      (fun y => TangentSpace I y →L[ℝ] ℝ))) x at hθ
  have hpair := cotangentCov_dualPairing (LeviCivita g) hθ hX (frame i)
  have hflat : metricFlat g (gradientFun g f) = mvfderiv I f := by
    funext y
    ext v
    exact inner_gradientFun g f y v
  have hdual := cotangentCov_metricDuality g ((gradientFun_contMDiffAt_one g hf).mdifferentiableAt one_ne_zero)
    (frame i) (frame i)
  rw [hflat] at hdual
  change mvfderiv I (fun y => mvfderiv I f y (smoothOrthoFrame g x i y)) x (frame i) -
    mvfderiv I f x (LeviCivita g (smoothOrthoFrame g x i) x (frame i)) = _
  rw [hpair, hdual, add_sub_cancel_right]
  change g.inner x _ (frame i) = g.inner x (b i) _
  have hb : b i = frame i := congrFun (OrthonormalBasis.coe_mk _ _) i
  rw [hb, g.symm]
  rfl

end DifferentialGeometry.Geometry.Connection
end
end
-- ====== end DifferentialGeometry/Geometry/Connection/Laplacian/Trivial.lean ======

-- ====== begin DifferentialGeometry/Geometry/Connection/TensorNabla/HomTrace.lean ======
section


noncomputable section

open Bundle
open scoped Manifold ContDiff InnerProductSpace

namespace DifferentialGeometry.HomConnectionGen

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

section Identity

variable {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, NormedSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]

theorem homBundleCovariantDerivativeGen_id
    (cov : CovariantDerivative I F V) :
    homBundleCovariantDerivativeGen I M F V F V cov cov
      (fun y => ContinuousLinearMap.id ℝ (V y)) = 0 := by
  funext x
  ext v w
  obtain ⟨Y, hY⟩ := ContMDiffSection.exists_eq_at
    (I := I) (F := F) (V := V) (n := (⊤ : ℕ∞)) x w
  let Id : Cₛ^∞⟮I; F →L[ℝ] F, (fun y => V y →L[ℝ] V y)⟯ :=
    ⟨fun y => ContinuousLinearMap.id ℝ (V y), contMDiff_id.clm_bundle_id⟩
  have hh := homBundleCovariantDerivativeGen_apply I M F V F V cov cov Id Y x v
  change homBundleCovariantDerivativeGen I M F V F V cov cov
    (fun y => ContinuousLinearMap.id ℝ (V y)) x v (Y x) = cov Y x v - cov Y x v at hh
  simpa only [hY, sub_self, Pi.zero_apply, zero_apply] using hh

end Identity

private theorem hilbertSchmidtInner_id {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] (A : W →L[ℝ] W) :
    ContinuousLinearMap.hilbertSchmidtInner A (ContinuousLinearMap.id ℝ W) =
      LinearMap.trace ℝ W A.toLinearMap := by
  rw [LinearMap.trace_eq_sum_inner _ (stdOrthonormalBasis ℝ W)]
  simp only [ContinuousLinearMap.hilbertSchmidtInner, ContinuousLinearMap.id_apply,
    real_inner_comm, ContinuousLinearMap.coe_coe]

variable {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  [IsContMDiffRiemannianBundle I 1 F V]

theorem mvfderiv_trace_of_isMetricCompatible
    (cov : CovariantDerivative I F V) (hcov : cov.IsMetricCompatible)
    {A : ∀ y, V y →L[ℝ] V y} {x : M}
    (hA : MDifferentiableAt I (I.prod 𝓘(ℝ, F →L[ℝ] F))
      (fun y => (⟨y, A y⟩ : TotalSpace (F →L[ℝ] F) (fun y => V y →L[ℝ] V y))) x)
    (v : TangentSpace I x) :
    mvfderiv I (fun y => LinearMap.trace ℝ (V y) (A y).toLinearMap) x v =
      LinearMap.trace ℝ (V x)
        (homBundleCovariantDerivativeGen I M F V F V cov cov A x v).toLinearMap := by
  let _ : ∀ y, FiniteDimensional ℝ (V y) := fun y => VectorBundle.finiteDimensional ℝ F V y
  have hId : MDifferentiableAt I (I.prod 𝓘(ℝ, F →L[ℝ] F))
      (fun y => (⟨y, ContinuousLinearMap.id ℝ (V y)⟩ : TotalSpace (F →L[ℝ] F)
        (fun y => V y →L[ℝ] V y))) x := mdifferentiableAt_id.clm_bundle_id
  have h := mvfderiv_hilbertSchmidtInner cov hcov cov hcov hA hId v
  dsimp only at h
  simp only [homBundleCovariantDerivativeGen_id, Pi.zero_apply, zero_apply,
    hilbertSchmidtInner_id] at h
  rw [show ContinuousLinearMap.hilbertSchmidtInner (A x) 0 = 0 by simp [ContinuousLinearMap.hilbertSchmidtInner]] at h
  simpa using h


end DifferentialGeometry.HomConnectionGen
end
end
-- ====== end DifferentialGeometry/Geometry/Connection/TensorNabla/HomTrace.lean ======

-- ====== begin DifferentialGeometry/Geometry/Connection/Laplacian/Trace.lean ======
section


noncomputable section

open Bundle
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Connection
open HomConnectionGen
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  [IsContMDiffRiemannianBundle I 1 F V]

theorem trace_rawBundleEndomorphismConnLap_of_isMetricCompatible
    (g : SmoothRiemannianMetric I M) (cov : CovariantDerivative I F V)
    (hcov : cov.IsMetricCompatible) (hsmooth : cov.ContMDiffCovariantDerivative ∞)
    (A : ∀ y, V y →L[ℝ] V y)
    (hA : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) 2
      (fun y => (⟨y, A y⟩ : TotalSpace (F →L[ℝ] F) (fun y => V y →L[ℝ] V y))))
    (x : M) :
    LinearMap.trace ℝ (V x) (rawBundleEndomorphismConnLap g cov A x).toLinearMap =
      rawBundleConnLap g (CovariantDerivative.trivial I M ℝ)
        (fun y => LinearMap.trace ℝ (V y) (A y).toLinearMap) x := by
  let _ : cov.ContMDiffCovariantDerivative ∞ := hsmooth
  let D := homBundleCovariantDerivativeGen I M F V F V cov cov
  let φ : ∀ y, (V y →L[ℝ] V y) →ₗ[ℝ] ℝ := fun y =>
    { toFun := fun B => LinearMap.trace ℝ (V y) B.toLinearMap
      map_add' := by intro B C; simp
      map_smul' := by intro a B; simp }
  have hm (B : ∀ y, V y →L[ℝ] V y)
      (hB : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) 1
        (fun y => (⟨y, B y⟩ : TotalSpace (F →L[ℝ] F) (fun y => V y →L[ℝ] V y))))
      (y : M) (v : TangentSpace I y) :
      CovariantDerivative.trivial I M ℝ (fun z => φ z (B z)) y v = φ y (D B y v) := by
    exact mvfderiv_trace_of_isMetricCompatible cov hcov ((hB y).mdifferentiableAt one_ne_zero) v
  exact (CovariantDerivative.rawBundleConnLap_map D inferInstance
    (CovariantDerivative.trivial I M ℝ) φ hm g A hA x).symm

open DifferentialGeometry.Geometry.Operator

theorem trace_rawBundleEndomorphismConnLap_eq_laplacian_of_isMetricCompatible
    [BoundarylessManifold I M]
    (g : SmoothRiemannianMetric I M) (cov : CovariantDerivative I F V)
    (hcov : cov.IsMetricCompatible) (hsmooth : cov.ContMDiffCovariantDerivative ∞)
    (A : ∀ y, V y →L[ℝ] V y)
    (hA : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) 2
      (fun y => (⟨y, A y⟩ : TotalSpace (F →L[ℝ] F) (fun y => V y →L[ℝ] V y))))
    (x : M) :
    LinearMap.trace ℝ (V x) (rawBundleEndomorphismConnLap g cov A x).toLinearMap =
      laplacian (LeviCivita g) g
        (fun y => LinearMap.trace ℝ (V y) (A y).toLinearMap) x := by
  rw [trace_rawBundleEndomorphismConnLap_of_isMetricCompatible g cov hcov hsmooth A hA x]
  exact rawBundleConnLap_trivial_eq_laplacian g (contMDiffAt_linearMap_trace A (hA x))

end DifferentialGeometry.Geometry.Connection
end
end
-- ====== end DifferentialGeometry/Geometry/Connection/Laplacian/Trace.lean ======

-- ====== begin DifferentialGeometry/Analysis/Parabolic/MaximumPrinciple/TraceScalarization.lean ======
section


noncomputable section
open Bundle CovariantDerivative Filter Set
open DifferentialGeometry
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Analysis.Parabolic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  [IsContMDiffRiemannianBundle I 1 F V]

theorem parabolicOperatorWithDrift_trace
    [BoundarylessManifold I M]
    (G : MetricConnectionFamily (I := I) (M := M) ℝ)
    (cov : CovariantDerivative I F V)
    (hcov : cov.IsMetricCompatible) (hsmooth : ContMDiffCovariantDerivative cov ∞)
    {T : ℝ} (hT : 0 < T) {t : ℝ} (ht : t ∈ Icc 0 T)
    (A : ℝ → Cₛ^∞⟮I; F →L[ℝ] F, (fun x : M => V x →L[ℝ] V x)⟯)
    (x : M) (X : ℝ → (y : M) → TangentSpace I y)
    (hGconn : G.connection t = LeviCivita (I := I) (G.metric t))
    (hAt : DifferentiableWithinAt ℝ (fun q => A q x) (Icc 0 T) t) :
    parabolicOperatorWithDrift (I := I) G T X
      (fun q y => LinearMap.trace ℝ (V y) (A q y).toLinearMap) t x =
      LinearMap.trace ℝ (V x)
        (derivWithin (fun q => A q x) (Icc 0 T) t -
          rawBundleEndomorphismConnLap (I := I) (G.metric t) cov (fun y => A t y) x -
          HomConnectionGen.homBundleCovariantDerivativeGen I M F V F V cov cov
            (fun y => A t y) x (X t x)).toLinearMap := by
  let : FiniteDimensional ℝ (V x) := VectorBundle.finiteDimensional ℝ F V x
  let L₀ : (V x →L[ℝ] V x) →ₗ[ℝ] ℝ :=
    { toFun := fun B => LinearMap.trace ℝ (V x) B.toLinearMap
      map_add' := by intro B C; simp
      map_smul' := by intro a B; simp }
  let L : (V x →L[ℝ] V x) →L[ℝ] ℝ := L₀.toContinuousLinearMap
  have htime : derivWithin (fun q => LinearMap.trace ℝ (V x) (A q x).toLinearMap)
      (Icc 0 T) t = LinearMap.trace ℝ (V x)
        (derivWithin (fun q => A q x) (Icc 0 T) t).toLinearMap := by
    exact (L.hasFDerivAt.comp_hasDerivWithinAt t hAt.hasDerivWithinAt).derivWithin
      ((uniqueDiffOn_Icc hT).uniqueDiffWithinAt ht)
  have hAspace : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) 2
      (fun y => (⟨y, A t y⟩ : TotalSpace (F →L[ℝ] F) (fun y => V y →L[ℝ] V y))) :=
    (A t).contMDiff.of_le (by exact WithTop.coe_le_coe.mpr le_top)
  have hlap : laplacianAt (I := I) G t
      (fun y => LinearMap.trace ℝ (V y) (A t y).toLinearMap) x =
      LinearMap.trace ℝ (V x)
        (rawBundleEndomorphismConnLap (I := I) (G.metric t) cov (fun y => A t y) x).toLinearMap := by
    unfold laplacianAt
    rw [hGconn]
    exact (trace_rawBundleEndomorphismConnLap_eq_laplacian_of_isMetricCompatible
      (G.metric t) cov hcov hsmooth (fun y => A t y) hAspace x).symm
  have hdrift : driftTerm (I := I) G t (X t)
      (fun y => LinearMap.trace ℝ (V y) (A t y).toLinearMap) x =
      LinearMap.trace ℝ (V x)
        (HomConnectionGen.homBundleCovariantDerivativeGen I M F V F V cov cov
          (fun y => A t y) x (X t x)).toLinearMap := by
    unfold driftTerm gradientAt
    rw [(G.metric t).symm, inner_gradientFun]
    exact HomConnectionGen.mvfderiv_trace_of_isMetricCompatible cov hcov
      ((A t).contMDiff.mdifferentiableAt (by simp)) (X t x)
  unfold parabolicOperatorWithDrift heatOperatorWithDrift
  rw [htime, hlap, hdrift]
  simp only [ContinuousLinearMap.toLinearMap_sub, map_sub]
  ring

end DifferentialGeometry.Analysis.Parabolic
end
end
-- ====== end DifferentialGeometry/Analysis/Parabolic/MaximumPrinciple/TraceScalarization.lean ======
