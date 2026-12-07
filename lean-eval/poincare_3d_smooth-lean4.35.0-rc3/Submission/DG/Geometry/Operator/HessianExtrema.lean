-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Metric/BilinearTrace.lean, DifferentialGeometry/Geometry/Connection/Laplacian/VectorBundleTrace.lean, DifferentialGeometry/Geometry/Operator/HessianExtrema.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Analysis.InnerProductSpace.PiL2
import Submission.DG.Geometry.Connection.Laplacian.VectorBundle
import Submission.DG.Geometry.Connection.ChartBridge.Scalar.Hessian
import Submission.DG.Geometry.Operator.Laplacian.Minimum
import Submission.DG.Geometry.Connection.Hessian.Scalar
import Submission.DG.Topology.Manifold.Curve
import Submission.DG.Topology.Manifold.LocalExtrema
import Submission.DG.Analysis.Calculus.LocalExtrema

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Metric/BilinearTrace.lean ======
section


noncomputable section

open scoped BigOperators RealInnerProductSpace

namespace OrthonormalBasis

variable {E F ι κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [AddCommMonoid F] [Module ℝ F] [Fintype ι] [Fintype κ]

theorem sum_bilinear_diag_eq (e : OrthonormalBasis ι ℝ E)
    (f : OrthonormalBasis κ ℝ E) (B : E →ₗ[ℝ] E →ₗ[ℝ] F) :
    (∑ i, B (e i) (e i)) = ∑ j, B (f j) (f j) := by
  classical
  have h_expand (v : E) :
      B v v = ∑ j, ∑ l, (⟪f j, v⟫ * ⟪f l, v⟫) • B (f j) (f l) := by
    conv_lhs => rw [← f.sum_repr' v]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
      Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp only [mul_comm]
  have h_coeff (j l : κ) :
      (∑ i, ⟪f j, e i⟫ * ⟪f l, e i⟫) = if j = l then 1 else 0 := by
    calc
      _ = ∑ i, ⟪f j, e i⟫ * ⟪e i, f l⟫ := by
        apply Finset.sum_congr rfl
        intro i _
        rw [real_inner_comm (f l) (e i)]
      _ = ⟪f j, f l⟫ := e.sum_inner_mul_inner _ _
      _ = _ := orthonormal_iff_ite.mp f.orthonormal j l
  conv_lhs => simp only [h_expand]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul, h_coeff]
  simp

end OrthonormalBasis
end
end
-- ====== end DifferentialGeometry/Geometry/Metric/BilinearTrace.lean ======

-- ====== begin DifferentialGeometry/Geometry/Connection/Laplacian/VectorBundleTrace.lean ======
section


noncomputable section

open Bundle CovariantDerivative
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff BigOperators Topology

namespace DifferentialGeometry.Geometry.Connection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, NormedSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V]

theorem rawBundleConnLap_eq_sum_hessian_of_orthonormal
    (g : SmoothRiemannianMetric I M) (cov : CovariantDerivative I F V)
    {σ : ∀ x, V x} {x : M}
    (hDσ : MDifferentiableAt I (I.prod 𝓘(ℝ, E →L[ℝ] F))
      (fun y => (⟨y, cov σ y⟩ : TotalSpace (E →L[ℝ] F)
        (fun y => TangentSpace I y →L[ℝ] V y))) x)
    (e : Fin (Module.finrank ℝ E) → TangentSpace I x)
    (he : ∀ i j, g.inner x (e i) (e j) = if i = j then 1 else 0) :
    rawBundleConnLap g cov σ x =
      ∑ i, cov.hessian (LeviCivita g) σ x (e i) (e i) := by
  classical
  by_cases hdim : Module.finrank ℝ E = 0
  · let _ : IsEmpty (Fin (Module.finrank ℝ E)) := by
      simp [hdim]
    simp [rawBundleConnLap]
  let _ : NeZero (Module.finrank ℝ E) := ⟨hdim⟩
  rw [rawBundleConnLap_eq_sum_hessian g cov hDσ]
  let A := cov.hessian (LeviCivita g) σ x
  let B : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] V x :=
    { toFun := fun v => (A v).toLinearMap
      map_add' := by intro v w; ext z; simp
      map_smul' := by intro c v; ext z; simp }
  have hcard : Fintype.card (Fin (Module.finrank ℝ E)) =
      Module.finrank ℝ (TangentSpace I x) := by rw [Fintype.card_fin]; rfl
  change (∑ i, B (smoothOrthoFrame g x i x) (smoothOrthoFrame g x i x)) =
    ∑ i, B (e i) (e i)
  let D := (tangentMetricData (I := I) g x).metric
  let : InnerProductSpace.Core ℝ (TangentSpace I x) := D.toCore
  let : NormedAddCommGroup (TangentSpace I x) :=
    @InnerProductSpace.Core.toNormedAddCommGroup ℝ (TangentSpace I x) _ _ _ D.toCore
  let : InnerProductSpace ℝ (TangentSpace I x) :=
    @InnerProductSpace.ofCore ℝ (TangentSpace I x) _ _ _ D.toCore.toCore
  have hg (v w : TangentSpace I x) : g.inner x v w = inner ℝ v w := by
    rw [← TangentMetricData.inner_eq (tangentMetricData (I := I) g x) v w]
    exact (MetricFiberData.toCore_inner D v w).symm
  let f := fun i => smoothOrthoFrame g x i x
  have hf : Orthonormal ℝ f := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [← hg]
    exact smoothOrthoFrame_orthonormal_at_center g x i j
  have he' : Orthonormal ℝ e := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [← hg]
    exact he i j
  let b := OrthonormalBasis.mk hf
    (ge_of_eq (hf.linearIndependent.span_eq_top_of_card_eq_finrank hcard))
  let c := OrthonormalBasis.mk he'
    (ge_of_eq (he'.linearIndependent.span_eq_top_of_card_eq_finrank hcard))
  simpa only [b, c, OrthonormalBasis.coe_mk] using b.sum_bilinear_diag_eq c B

theorem rawBundleConnLap_eq_sum_covariantDerivative_of_orthonormal
    (g : SmoothRiemannianMetric I M) (cov : CovariantDerivative I F V)
    {σ : ∀ x, V x} {x : M}
    (hDσ : MDifferentiableAt I (I.prod 𝓘(ℝ, E →L[ℝ] F))
      (fun y => (⟨y, cov σ y⟩ : TotalSpace (E →L[ℝ] F)
        (fun y => TangentSpace I y →L[ℝ] V y))) x)
    (e : Fin (Module.finrank ℝ E) → ∀ y, TangentSpace I y)
    (he : ∀ i j, g.inner x (e i x) (e j x) = if i = j then 1 else 0)
    (heDiff : ∀ i, MDifferentiableAt I (I.prod 𝓘(ℝ, E)) (T% (e i)) x) :
    rawBundleConnLap g cov σ x =
      ∑ i, (cov (fun y => cov σ y (e i y)) x (e i x) -
        cov σ x (LeviCivita g (e i) x (e i x))) := by
  rw [rawBundleConnLap_eq_sum_hessian_of_orthonormal g cov hDσ (fun i => e i x) he]
  apply Finset.sum_congr rfl
  intro i _
  exact cov.hessian_apply (LeviCivita g) hDσ (heDiff i) (e i x)

variable [FiniteDimensional ℝ F] [ContMDiffVectorBundle ∞ F V I]

theorem rawBundleConnLap_eq_sum_hessian_of_orthonormal_of_contMDiffAt
    (g : SmoothRiemannianMetric I M) (cov : CovariantDerivative I F V)
    (hcov : ContMDiffCovariantDerivative cov ∞)
    {σ : ∀ x, V x} {x : M}
    (hσ : ContMDiffAt I (I.prod 𝓘(ℝ, F)) 2 (T% σ) x)
    (e : Fin (Module.finrank ℝ E) → TangentSpace I x)
    (he : ∀ i j, g.inner x (e i) (e j) = if i = j then 1 else 0) :
    rawBundleConnLap g cov σ x =
      ∑ i, cov.hessian (LeviCivita g) σ x (e i) (e i) :=
  rawBundleConnLap_eq_sum_hessian_of_orthonormal g cov
    ((hcov.contMDiffAt (m := 1) hσ (by norm_num)).mdifferentiableAt (by simp)) e he

theorem rawBundleConnLap_eq_sum_covariantDerivative_of_orthonormal_of_contMDiffAt
    (g : SmoothRiemannianMetric I M) (cov : CovariantDerivative I F V)
    (hcov : ContMDiffCovariantDerivative cov ∞)
    {σ : ∀ x, V x} {x : M}
    (hσ : ContMDiffAt I (I.prod 𝓘(ℝ, F)) 2 (T% σ) x)
    (e : Fin (Module.finrank ℝ E) → ∀ y, TangentSpace I y)
    (he : ∀ i j, g.inner x (e i x) (e j x) = if i = j then 1 else 0)
    (heDiff : ∀ i, MDifferentiableAt I (I.prod 𝓘(ℝ, E)) (T% (e i)) x) :
    rawBundleConnLap g cov σ x =
      ∑ i, (cov (fun y => cov σ y (e i y)) x (e i x) -
        cov σ x (LeviCivita g (e i) x (e i x))) :=
  rawBundleConnLap_eq_sum_covariantDerivative_of_orthonormal g cov
    ((hcov.contMDiffAt (m := 1) hσ (by norm_num)).mdifferentiableAt (by simp)) e he heDiff

end DifferentialGeometry.Geometry.Connection
end
end
-- ====== end DifferentialGeometry/Geometry/Connection/Laplacian/VectorBundleTrace.lean ======

-- ====== begin DifferentialGeometry/Geometry/Operator/HessianExtrema.lean ======
section


set_option autoImplicit false

noncomputable section

open Bundle Manifold
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Operator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]

theorem hessFun_apply_self_nonneg_at_spatial_min
    [I.Boundaryless]
    (g : SmoothRiemannianMetric I M)
    {f : M -> Real} {x : M}
    (hmin : IsLocalMin f x)
    (hf : ContMDiff I 𝓘(Real, Real) ∞ f)
    (v : TangentSpace I x) :
    0 <= hessFun (I := I) g f x v v := by
  rw [Connection.hessFun_eq_cov_grad (I := I) g hf x v v]
  exact cov_gradientFun_inner_self_nonneg_at_spatial_min_of_isInteriorPoint
    (I := I) (Connection.LeviCivita (I := I) g) g
      (by
        simpa [Connection.LeviCivita] using
          (Connection.leviCivitaConnectionOfMetric_isMetricCompatible
            (I := I) g))
      hmin BoundarylessManifold.isInteriorPoint
      (hf.mdifferentiable (by simp) x)
      (Filter.Eventually.of_forall fun y => hf.mdifferentiable (by simp) y)
      (gradientFun_mdiffAt (I := I) g hf x) v

theorem hessFun_apply_self_nonpos_at_spatial_max
    [I.Boundaryless]
    (g : SmoothRiemannianMetric I M)
    {f : M -> Real} {x : M}
    (hmax : IsLocalMax f x)
    (hf : ContMDiff I 𝓘(Real, Real) ∞ f)
    (v : TangentSpace I x) :
    hessFun (I := I) g f x v v <= 0 := by
  have hnonneg := hessFun_apply_self_nonneg_at_spatial_min
    (I := I) g hmax.neg hf.neg v
  have hneg : hessFun (I := I) g (fun y : M => -f y) x v v =
      -hessFun (I := I) g f x v v := by
    rw [show (fun y : M => -f y) = (-1 : Real) • f by
      funext y
      simp]
    rw [hessFun_smul]
    simp
  rw [hneg] at hnonneg
  linarith

end DifferentialGeometry.Geometry.Operator

section

open Set Filter CovariantDerivative DifferentialGeometry
open DifferentialGeometry.Geometry.Connection
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]

theorem IsLocalMax.hessian_trivial_nonpos
    (base : CovariantDerivative I E (TangentSpace I : M → Type _))
    {f : M → ℝ} {x : M} (hf : ContMDiffAt I 𝓘(ℝ, ℝ) 2 f x)
    (hx : I.IsInteriorPoint x) (hmax : IsLocalMax f x) (v : TangentSpace I x) :
    (CovariantDerivative.trivial I M ℝ).hessian base f x v v ≤ 0 := by
  obtain ⟨ε, hε, γ, hγ, hbound, hlaunch⟩ :=
    exists_contMDiff_curve_with_velocity (n := ∞) (by simp) hx v hmax
  have hγ₀ : γ 0 = x := congrArg TotalSpace.proj hlaunch
  have hvelocity :
      (mfderiv 𝓘(ℝ, ℝ) I γ 0 ((NormedSpace.fromTangentSpace (0 : ℝ)).symm 1) : E) = v :=
    congrArg (fun z : TangentBundle I M => (z.2 : E)) hlaunch
  have hJ : Icc (-ε) ε ∈ 𝓝 (0 : ℝ) := Icc_mem_nhds (neg_neg_of_pos hε) hε
  have hγat : ContMDiffAt 𝓘(ℝ, ℝ) I 2 γ 0 :=
    (hγ.contMDiffAt hJ).of_le (show (2 : ℕ∞ω) ≤ ∞ from ENat.LEInfty.out)
  have hf₀ : ContMDiffAt I 𝓘(ℝ, ℝ) 2 f (γ 0) := by simpa only [hγ₀] using hf
  have hσ : ContMDiffAt I (I.prod 𝓘(ℝ, ℝ)) 2 (T% f) (γ 0) :=
    (contMDiffAt_section (F := ℝ) (E := Bundle.Trivial M ℝ) (γ 0)).mpr hf₀
  have hlocal : IsLocalMax (fun t => f (γ t)) 0 := by
    filter_upwards [hJ] with t ht
    simpa only [hγ₀] using (show f (γ t) ≤ f x from hbound ht)
  have hsecond := hlocal.deriv_deriv_nonpos (hf₀.continuousAt.comp hγat.continuousAt)
  have h := (CovariantDerivative.trivial I M ℝ).derivAlongWithin_derivAlongWithin_section
    inferInstance base (J := univ) Filter.univ_mem hγat hσ
  dsimp only at h
  have hmax₀ : IsLocalMax f (γ 0) := by simpa only [hγ₀] using hmax
  have hx₀ : I.IsInteriorPoint (γ 0) := by simpa only [hγ₀] using hx
  have hfirst := hmax₀.mvfderiv_eq_zero hx₀
  simp only [CovariantDerivative.derivAlongWithin_trivial, derivWithin_univ,
    mfderivWithin_univ, CovariantDerivative.trivial_apply,
    hfirst, zero_apply, add_zero] at h
  rw [hvelocity, hγ₀] at h
  exact h ▸ hsecond

theorem IsLocalMax.abstractHessian_nonpos
    (g : SmoothRiemannianMetric I M) {f : M → ℝ} {x : M}
    (hf : ContMDiffAt I 𝓘(ℝ, ℝ) 2 f x)
    (hx : I.IsInteriorPoint x) (hmax : IsLocalMax f x) (v : TangentSpace I x) :
    abstractHessian g f x v v ≤ 0 := by
  have h := hmax.hessian_trivial_nonpos (LeviCivita g) hf hx v
  rwa [CovariantDerivative.hessian_trivial_eq_cotangentCov _ hf] at h

theorem IsLocalMax.rawBundleConnLap_trivial_nonpos
    (g : SmoothRiemannianMetric I M) {f : M → ℝ} {x : M}
    (hf : ContMDiffAt I 𝓘(ℝ, ℝ) 2 f x)
    (hx : I.IsInteriorPoint x) (hmax : IsLocalMax f x) :
    rawBundleConnLap g (CovariantDerivative.trivial I M ℝ) f x ≤ 0 := by
  classical
  by_cases hdim : Module.finrank ℝ E = 0
  · let _ : IsEmpty (Fin (Module.finrank ℝ E)) := by
      simpa only [hdim] using (Fin.isEmpty : IsEmpty (Fin 0))
    simp [rawBundleConnLap]
  let _ : NeZero (Module.finrank ℝ E) := ⟨hdim⟩
  have hσ : ContMDiffAt I (I.prod 𝓘(ℝ, ℝ)) 2 (T% f) x :=
    (contMDiffAt_section (F := ℝ) (E := Bundle.Trivial M ℝ) x).mpr hf
  rw [rawBundleConnLap_eq_sum_hessian_of_orthonormal_of_contMDiffAt g
    (CovariantDerivative.trivial I M ℝ) inferInstance hσ
    (fun i => smoothOrthoFrame g x i x) (smoothOrthoFrame_orthonormal_at_center g x)]
  exact Finset.sum_nonpos fun i _ =>
    hmax.hessian_trivial_nonpos (LeviCivita g) hf hx (smoothOrthoFrame g x i x)

end
end
end
-- ====== end DifferentialGeometry/Geometry/Operator/HessianExtrema.lean ======
