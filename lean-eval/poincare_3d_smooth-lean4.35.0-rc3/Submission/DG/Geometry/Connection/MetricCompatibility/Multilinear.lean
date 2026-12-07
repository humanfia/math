-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Connection/PullbackMetric.lean, DifferentialGeometry/Geometry/Connection/MetricCompatibility/Trivial.lean, DifferentialGeometry/Geometry/Connection/MetricCompatibility/Multilinear.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric
import Submission.DG.Geometry.Connection.Pullback
import Submission.DG.Geometry.Connection.Trivial
import Submission.DG.Geometry.Metric.BundleMultilinear
import Submission.DG.Geometry.Connection.TensorNabla.Multilinear
import Submission.DG.Geometry.Connection.MetricCompatibility.Hom

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Connection/PullbackMetric.lean ======
section


set_option autoImplicit false

noncomputable section

open Bundle
open scoped Manifold ContDiff

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable {F₁ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
  [FiniteDimensional ℝ F₁]
variable {V₁ : M → Type*} [TopologicalSpace (TotalSpace F₁ V₁)]
  [∀ x, NormedAddCommGroup (V₁ x)] [∀ x, InnerProductSpace ℝ (V₁ x)]
  [FiberBundle F₁ V₁] [VectorBundle ℝ F₁ V₁]
  [ContMDiffVectorBundle 1 F₁ V₁ I] [IsContMDiffRiemannianBundle I 1 F₁ V₁]
variable {F₂ : Type*} [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
  [FiniteDimensional ℝ F₂]
variable {V₂ : M → Type*} [TopologicalSpace (TotalSpace F₂ V₂)]
  [∀ x, NormedAddCommGroup (V₂ x)] [∀ x, InnerProductSpace ℝ (V₂ x)]
  [FiberBundle F₂ V₂] [VectorBundle ℝ F₂ V₂]
  [ContMDiffVectorBundle 1 F₂ V₂ I] [IsContMDiffRiemannianBundle I 1 F₂ V₂]

theorem IsMetricCompatible.pullbackFiberwiseLinearEquiv_of_inner_eq_mul
    {cov : CovariantDerivative I F₂ V₂} (hcov : cov.IsMetricCompatible)
    (φ : ∀ x, V₁ x ≃ₗ[ℝ] V₂ x)
    (hφ : ContMDiff (I.prod 𝓘(ℝ, F₁)) (I.prod 𝓘(ℝ, F₂)) 1
      (fun p : TotalSpace F₁ V₁ => (⟨p.1, φ p.1 p.2⟩ : TotalSpace F₂ V₂)))
    (c : ℝ) (hc : c ≠ 0)
    (hinner : ∀ x v w, inner ℝ (φ x v) (φ x w) = c * inner ℝ v w) :
    (CovariantDerivative.pullbackFiberwiseLinearEquiv φ hφ cov).IsMetricCompatible := by
  classical
  unfold IsMetricCompatible
  funext x
  ext v w X
  rw [derivMetricTensor_apply_eq_extend]
  let σ := FiberBundle.extend F₁ v
  let τ := FiberBundle.extend F₁ w
  have hσ : MDifferentiableAt I (I.prod 𝓘(ℝ, F₁)) (T% σ) x :=
    FiberBundle.mdifferentiableAt_extend I F₁ v
  have hτ : MDifferentiableAt I (I.prod 𝓘(ℝ, F₁)) (T% τ) x :=
    FiberBundle.mdifferentiableAt_extend I F₁ w
  have hφσ : MDifferentiableAt I (I.prod 𝓘(ℝ, F₂)) (T% (fun y => φ y (σ y))) x :=
    (hφ.mdifferentiableAt one_ne_zero).comp x hσ
  have hφτ : MDifferentiableAt I (I.prod 𝓘(ℝ, F₂)) (T% (fun y => φ y (τ y))) x :=
    (hφ.mdifferentiableAt one_ne_zero).comp x hτ
  have hmetric := hcov.mvfderiv_inner_eq
    (Function.update (fun y => (0 : TangentSpace I y)) x X) hφσ hφτ
  simp only [Function.update_self] at hmetric
  rw [← map_pullbackFiberwiseLinearEquiv_apply φ hφ cov σ x X,
    ← map_pullbackFiberwiseLinearEquiv_apply φ hφ cov τ x X] at hmetric
  simp_rw [hinner] at hmetric
  have hd := mvfderiv_smul (I := I) (a := fun _ : M => c)
    (mdifferentiableAt_const (c := c)) (hσ.inner_bundle hτ)
  simp only [mvfderiv_const, ContinuousLinearMap.zero_smulRight, add_zero] at hd
  change mvfderiv (I := I) (fun y => c * inner ℝ (σ y) (τ y)) x =
    c • mvfderiv (I := I) (fun y => inner ℝ (σ y) (τ y)) x at hd
  rw [hd, smul_apply, smul_eq_mul, ← mul_add] at hmetric
  have hcancel := mul_left_cancel₀ hc hmetric
  simp only [σ, τ, FiberBundle.extend_apply_self] at hcancel
  simp only [Pi.zero_apply, zero_apply]
  linarith


theorem IsMetricCompatible.pullbackFiberwiseLinearEquiv
    {cov : CovariantDerivative I F₂ V₂} (hcov : cov.IsMetricCompatible)
    (φ : ∀ x, V₁ x ≃ₗ[ℝ] V₂ x)
    (hφ : ContMDiff (I.prod 𝓘(ℝ, F₁)) (I.prod 𝓘(ℝ, F₂)) 1
      (fun p : TotalSpace F₁ V₁ => (⟨p.1, φ p.1 p.2⟩ : TotalSpace F₂ V₂)))
    (hφinner : ∀ x v w, inner ℝ (φ x v) (φ x w) = inner ℝ v w) :
    (CovariantDerivative.pullbackFiberwiseLinearEquiv φ hφ cov).IsMetricCompatible := by
  apply hcov.pullbackFiberwiseLinearEquiv_of_inner_eq_mul φ hφ 1 one_ne_zero
  intro x v w
  simpa only [one_mul] using hφinner x v w

end CovariantDerivative
end
end
-- ====== end DifferentialGeometry/Geometry/Connection/PullbackMetric.lean ======

-- ====== begin DifferentialGeometry/Geometry/Connection/MetricCompatibility/Trivial.lean ======
section


open Bundle
open scoped Manifold ContDiff

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M]
  (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

theorem trivial_isMetricCompatible : (trivial I M F).IsMetricCompatible := by
  unfold IsMetricCompatible
  funext x
  ext v w X
  rw [derivMetricTensor_apply_eq_extend]
  have hext (a : F) : FiberBundle.extend (E := Bundle.Trivial M F) F (x := x) a = fun _ => a := by
    funext y
    simp [FiberBundle.extend]
  simp only [trivial_apply, hext, mvfderiv_const, Pi.zero_apply, zero_apply,
    inner_zero_left, inner_zero_right, sub_zero]
  change mvfderiv I (fun _ : M => inner ℝ v w) x X = 0
  rw [mvfderiv_const, zero_apply]

end CovariantDerivative
end
-- ====== end DifferentialGeometry/Geometry/Connection/MetricCompatibility/Trivial.lean ======

-- ====== begin DifferentialGeometry/Geometry/Connection/MetricCompatibility/Multilinear.lean ======
section


noncomputable section

open Bundle
open scoped Manifold ContDiff

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  [IsContMDiffRiemannianBundle I 1 F V]

theorem IsMetricCompatible.multilinear {cov : CovariantDerivative I F V}
    (hcov : cov.IsMetricCompatible) (k : ℕ) :
    letI : RiemannianBundle (Bundle.continuousMultilinearMap ℝ k F V) :=
      ⟨(multilinearContMDiffRiemannianMetric (IB := I) (n := 1) (F := F) V k).toRiemannianMetric⟩
    let tensorNorm : ∀ x, NormedAddCommGroup (Bundle.continuousMultilinearMap ℝ k F V x) :=
      fun x => Bundle.instNormedAddCommGroupOfRiemannianBundleOfIsTopologicalAddGroupOfContinuousConstSMulReal
        (E := Bundle.continuousMultilinearMap ℝ k F V) x
    let _ : ∀ x, SeminormedAddCommGroup (Bundle.continuousMultilinearMap ℝ k F V x) :=
      fun x => (tensorNorm x).toSeminormedAddCommGroup
    let _ : ∀ x, InnerProductSpace ℝ (Bundle.continuousMultilinearMap ℝ k F V x) :=
      fun x => Bundle.instInnerProductSpaceReal (E := Bundle.continuousMultilinearMap ℝ k F V) x
    let _ : IsContMDiffRiemannianBundle I 1
        (ContinuousMultilinearMap ℝ (fun _ : Fin k => F) ℝ)
        (Bundle.continuousMultilinearMap ℝ k F V) :=
      ⟨(multilinearRiemannianMetric (F := F) V k).inner,
        contMDiff_multilinearRiemannianMetric_inner (IB := I) (n := 1) V k, fun _ _ _ => rfl⟩
    (CovariantDerivative.multilinear cov k).IsMetricCompatible := by
  induction k with
  | zero =>
    let _ : RiemannianBundle (Bundle.continuousMultilinearMap ℝ 0 F V) :=
      ⟨(multilinearContMDiffRiemannianMetric (IB := I) (n := 1) (F := F) V 0).toRiemannianMetric⟩
    let sourceNorm : ∀ x, NormedAddCommGroup (Bundle.continuousMultilinearMap ℝ 0 F V x) :=
      fun x => Bundle.instNormedAddCommGroupOfRiemannianBundleOfIsTopologicalAddGroupOfContinuousConstSMulReal
        (E := Bundle.continuousMultilinearMap ℝ 0 F V) x
    let _ : ∀ x, SeminormedAddCommGroup (Bundle.continuousMultilinearMap ℝ 0 F V x) :=
      fun x => (sourceNorm x).toSeminormedAddCommGroup
    let _ : ∀ x, InnerProductSpace ℝ (Bundle.continuousMultilinearMap ℝ 0 F V x) :=
      fun x => Bundle.instInnerProductSpaceReal (E := Bundle.continuousMultilinearMap ℝ 0 F V) x
    dsimp only
    have he : ContMDiff (I.prod 𝓘(ℝ, ContinuousMultilinearMap ℝ (fun _ : Fin 0 => F) ℝ))
        (I.prod 𝓘(ℝ, ℝ)) 1
        (fun p : TotalSpace (ContinuousMultilinearMap ℝ (fun _ : Fin 0 => F) ℝ)
          (Bundle.continuousMultilinearMap ℝ 0 F V) =>
          (⟨p.proj, Bundle.continuousMultilinearMap.curryFin0Equiv (F := F) (E := V) p.proj p.snd⟩ :
            TotalSpace ℝ (Bundle.Trivial M ℝ))) :=
      ContMDiff.multilinear_bundle_curry_zero contMDiff_id
    apply (trivial_isMetricCompatible I M ℝ).pullbackFiberwiseLinearEquiv
      (F₁ := ContinuousMultilinearMap ℝ (fun _ : Fin 0 => F) ℝ)
      (V₁ := Bundle.continuousMultilinearMap ℝ 0 F V)
      (fun x => (Bundle.continuousMultilinearMap.curryFin0Equiv (F := F) (E := V) x).toLinearEquiv)
      he
    intro x A C
    rfl
  | succ k ih =>
    let _ : ∀ x, FiniteDimensional ℝ (V x) := fun x => VectorBundle.finiteDimensional ℝ F V x
    let gk := multilinearContMDiffRiemannianMetric (IB := I) (n := 1) (F := F) V k
    let _ : RiemannianBundle (Bundle.continuousMultilinearMap ℝ k F V) := ⟨gk.toRiemannianMetric⟩
    let tensorNorm : ∀ x, NormedAddCommGroup (Bundle.continuousMultilinearMap ℝ k F V x) :=
      fun x => Bundle.instNormedAddCommGroupOfRiemannianBundleOfIsTopologicalAddGroupOfContinuousConstSMulReal
        (E := Bundle.continuousMultilinearMap ℝ k F V) x
    let _ : ∀ x, SeminormedAddCommGroup (Bundle.continuousMultilinearMap ℝ k F V x) :=
      fun x => (tensorNorm x).toSeminormedAddCommGroup
    let _ : ∀ x, InnerProductSpace ℝ (Bundle.continuousMultilinearMap ℝ k F V x) :=
      fun x => Bundle.instInnerProductSpaceReal (E := Bundle.continuousMultilinearMap ℝ k F V) x
    have hk : (CovariantDerivative.multilinear cov k).IsMetricCompatible := ih
    let gH := homContMDiffRiemannianMetric (IB := I) (n := 1) (FU := F)
      (FV := ContinuousMultilinearMap ℝ (fun _ : Fin k => F) ℝ)
      V (Bundle.continuousMultilinearMap ℝ k F V)
    let _ : RiemannianBundle (fun x => V x →L[ℝ] Bundle.continuousMultilinearMap ℝ k F V x) :=
      ⟨gH.toRiemannianMetric⟩
    let homNorm : ∀ x, NormedAddCommGroup (V x →L[ℝ] Bundle.continuousMultilinearMap ℝ k F V x) :=
      fun x => Bundle.instNormedAddCommGroupOfRiemannianBundleOfIsTopologicalAddGroupOfContinuousConstSMulReal
        (E := fun x => V x →L[ℝ] Bundle.continuousMultilinearMap ℝ k F V x) x
    let _ : ∀ x, SeminormedAddCommGroup (V x →L[ℝ] Bundle.continuousMultilinearMap ℝ k F V x) :=
      fun x => (homNorm x).toSeminormedAddCommGroup
    let _ : ∀ x, InnerProductSpace ℝ (V x →L[ℝ] Bundle.continuousMultilinearMap ℝ k F V x) :=
      fun x => Bundle.instInnerProductSpaceReal
        (E := fun x => V x →L[ℝ] Bundle.continuousMultilinearMap ℝ k F V x) x
    have hH := DifferentialGeometry.HomConnectionGen.homBundleCovariantDerivativeGen_isMetricCompatible
      cov hcov (CovariantDerivative.multilinear cov k) hk
    have he : ContMDiff (I.prod 𝓘(ℝ, ContinuousMultilinearMap ℝ (fun _ : Fin (k + 1) => F) ℝ))
        (I.prod 𝓘(ℝ, F →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin k => F) ℝ)) 1
        (fun p : TotalSpace (ContinuousMultilinearMap ℝ (fun _ : Fin (k + 1) => F) ℝ)
          (Bundle.continuousMultilinearMap ℝ (k + 1) F V) =>
          (⟨p.proj, Bundle.continuousMultilinearMap.curryLeftEquiv (F := F) (E := V) k p.proj p.snd⟩ :
            TotalSpace (F →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin k => F) ℝ)
              (fun x => V x →L[ℝ] Bundle.continuousMultilinearMap ℝ k F V x))) :=
      ContMDiff.multilinear_bundle_curry_left contMDiff_id
    let _ : RiemannianBundle (Bundle.continuousMultilinearMap ℝ (k + 1) F V) :=
      ⟨(multilinearContMDiffRiemannianMetric (IB := I) (n := 1) (F := F) V (k + 1)).toRiemannianMetric⟩
    let sourceNorm : ∀ x, NormedAddCommGroup (Bundle.continuousMultilinearMap ℝ (k + 1) F V x) :=
      fun x => Bundle.instNormedAddCommGroupOfRiemannianBundleOfIsTopologicalAddGroupOfContinuousConstSMulReal
        (E := Bundle.continuousMultilinearMap ℝ (k + 1) F V) x
    let _ : ∀ x, SeminormedAddCommGroup (Bundle.continuousMultilinearMap ℝ (k + 1) F V x) :=
      fun x => (sourceNorm x).toSeminormedAddCommGroup
    let _ : ∀ x, InnerProductSpace ℝ (Bundle.continuousMultilinearMap ℝ (k + 1) F V x) :=
      fun x => Bundle.instInnerProductSpaceReal (E := Bundle.continuousMultilinearMap ℝ (k + 1) F V) x
    dsimp only at hH ⊢
    apply hH.pullbackFiberwiseLinearEquiv
      (F₁ := ContinuousMultilinearMap ℝ (fun _ : Fin (k + 1) => F) ℝ)
      (V₁ := Bundle.continuousMultilinearMap ℝ (k + 1) F V)
      (fun x => (Bundle.continuousMultilinearMap.curryLeftEquiv (F := F) (E := V) k x).toLinearEquiv)
      he
    intro x A C
    change gH.inner x _ _ = (multilinearRiemannianMetric V (k + 1)).inner x A C
    rw [multilinearRiemannianMetric_inner_succ_eq_sum V k x (stdOrthonormalBasis ℝ (V x))]
    dsimp only [gH]
    rw [homContMDiffRiemannianMetric_inner,
      ContinuousLinearMap.hilbertSchmidtInner_eq_sum (stdOrthonormalBasis ℝ (V x))]
    apply Finset.sum_congr rfl
    intro i _
    change gk.inner x _ _ = (multilinearRiemannianMetric V k).inner x _ _
    rfl

theorem IsMetricCompatible.multilinear_mvfderiv_inner
    {cov : CovariantDerivative I F V} (hcov : cov.IsMetricCompatible) (k : ℕ)
    {T S : ∀ x, Bundle.continuousMultilinearMap ℝ k F V x} {x : M}
    (hT : MDifferentiableAt I
      (I.prod 𝓘(ℝ, ContinuousMultilinearMap ℝ (fun _ : Fin k => F) ℝ))
      (fun y => (⟨y, T y⟩ : TotalSpace
        (ContinuousMultilinearMap ℝ (fun _ : Fin k => F) ℝ)
        (Bundle.continuousMultilinearMap ℝ k F V))) x)
    (hS : MDifferentiableAt I
      (I.prod 𝓘(ℝ, ContinuousMultilinearMap ℝ (fun _ : Fin k => F) ℝ))
      (fun y => (⟨y, S y⟩ : TotalSpace
        (ContinuousMultilinearMap ℝ (fun _ : Fin k => F) ℝ)
        (Bundle.continuousMultilinearMap ℝ k F V))) x)
    (X : TangentSpace I x) :
    mfderiv I 𝓘(ℝ, ℝ)
        (fun y => (multilinearRiemannianMetric (F := F) V k).inner y (T y) (S y)) x (X) =
      (multilinearRiemannianMetric (F := F) V k).inner x
        ((CovariantDerivative.multilinear cov k) T x X) (S x) +
      (multilinearRiemannianMetric (F := F) V k).inner x (T x)
        ((CovariantDerivative.multilinear cov k) S x X) := by
  let _ : RiemannianBundle (Bundle.continuousMultilinearMap ℝ k F V) :=
    ⟨(multilinearContMDiffRiemannianMetric (IB := I) (n := 1)
      (F := F) V k).toRiemannianMetric⟩
  let tensorNorm : ∀ y, NormedAddCommGroup (Bundle.continuousMultilinearMap ℝ k F V y) :=
    fun y => Bundle.instNormedAddCommGroupOfRiemannianBundleOfIsTopologicalAddGroupOfContinuousConstSMulReal
      (E := Bundle.continuousMultilinearMap ℝ k F V) y
  let _ : ∀ y, SeminormedAddCommGroup (Bundle.continuousMultilinearMap ℝ k F V y) :=
    fun y => (tensorNorm y).toSeminormedAddCommGroup
  let _ : ∀ y, InnerProductSpace ℝ (Bundle.continuousMultilinearMap ℝ k F V y) :=
    fun y => Bundle.instInnerProductSpaceReal
      (E := Bundle.continuousMultilinearMap ℝ k F V) y
  have hmc : (CovariantDerivative.multilinear cov k).IsMetricCompatible :=
    CovariantDerivative.IsMetricCompatible.multilinear hcov k
  have h := hmc.mvfderiv_inner_eq (X := fun y => X) hT hS
  change d% (fun y => (multilinearRiemannianMetric (F := F) V k).inner y (T y) (S y)) x X =
    (multilinearRiemannianMetric (F := F) V k).inner x
      ((CovariantDerivative.multilinear cov k) T x X) (S x) +
      (multilinearRiemannianMetric (F := F) V k).inner x (T x)
        ((CovariantDerivative.multilinear cov k) S x X) at h
  change d% (fun y => (multilinearRiemannianMetric (F := F) V k).inner y (T y) (S y)) x X = _
  simpa only [multilinearContMDiffRiemannianMetric_toRiemannianMetric] using h

end CovariantDerivative
end
end
-- ====== end DifferentialGeometry/Geometry/Connection/MetricCompatibility/Multilinear.lean ======
