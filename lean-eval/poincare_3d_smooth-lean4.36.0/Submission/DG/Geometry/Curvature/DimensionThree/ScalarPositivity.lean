-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Tensor/Alternating/Trace.lean, DifferentialGeometry/Geometry/Curvature/CurvatureOperator/ScalarPositivity.lean, DifferentialGeometry/Geometry/Curvature/DimensionThree/ScalarPositivity.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.Multilinear.Basis
import Submission.DG.Tensor.Alternating.Coordinates.Basis
import Submission.DG.Geometry.Curvature.CurvatureOperator.Smoothness
import Submission.DG.Geometry.Curvature.DimensionThree.ExteriorKernel
import Submission.DG.Geometry.Curvature.CurvatureOperator.ExteriorPositivity

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Tensor/Alternating/Trace.lean ======
section


set_option autoImplicit false

noncomputable section

open scoped BigOperators

namespace ContinuousAlternatingMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private theorem elementaryCovector_pair_basis_apply {n : ℕ}
    (B : Module.Basis (Fin n) ℝ E) (i j p q : Fin n) :
    elementaryCovector B.cDualBasis ![i,j] ![B p,B q] =
      (if i = p then 1 else 0) * (if j = q then 1 else 0) -
        (if i = q then 1 else 0) * (if j = p then 1 else 0) := by
  rw [elementaryCovector_apply, Matrix.det_fin_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
    Module.Basis.cDualBasis_apply_self]

private theorem sum_pair_elementaryCovector {n : ℕ}
    (B : Module.Basis (Fin n) ℝ E) (a : E [⋀^Fin 2]→L[ℝ] ℝ) :
    (2 : ℝ) • a = ∑ i, ∑ j, a ![B i,B j] • elementaryCovector B.cDualBasis ![i,j] := by
  apply toContinuousMultilinearMap_injective
  apply ContinuousMultilinearMap.toMultilinearMap_injective
  apply Module.Basis.ext_multilinear (fun _ => B)
  intro v
  change ((2 : ℝ) • a) (fun k => B (v k)) =
    (∑ i, ∑ j, a ![B i,B j] • elementaryCovector B.cDualBasis ![i,j]) (fun k => B (v k))
  have hv : (fun k => B (v k)) = ![B (v 0), B (v 1)] := by
    funext k
    fin_cases k <;> rfl
  rw [hv]
  simp only [smul_apply, sum_apply, smul_eq_mul, elementaryCovector_pair_basis_apply]
  simp only [mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hswap : a ![B (v 1),B (v 0)] = -a ![B (v 0),B (v 1)] := by
    simpa using a.map_swap (v := ![B (v 0),B (v 1)]) (i := 0) (j := 1) (by decide)
  rw [hswap]
  ring

theorem trace_eq_half_sum_pair {n : ℕ}
    (B : Module.Basis (Fin n) ℝ E)
    (A : (E [⋀^Fin 2]→L[ℝ] ℝ) →ₗ[ℝ] (E [⋀^Fin 2]→L[ℝ] ℝ)) :
    LinearMap.trace ℝ _ A = (1 / 2 : ℝ) *
      ∑ i, ∑ j, A (elementaryCovector B.cDualBasis ![i,j]) ![B i,B j] := by
  let _ : FiniteDimensional ℝ (E [⋀^Fin 2]→L[ℝ] ℝ) :=
    (elementaryCovectorBasis (k := 2) B).finiteDimensional_of_finite
  let ev (i j : Fin n) : (E [⋀^Fin 2]→L[ℝ] ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun a => a ![B i,B j]
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have heq : (2 : ℝ) • A =
      ∑ i, ∑ j, (ev i j).smulRight (A (elementaryCovector B.cDualBasis ![i,j])) := by
    apply LinearMap.ext
    intro a
    have h := congrArg A (sum_pair_elementaryCovector B a)
    simpa [ev, LinearMap.sum_apply, LinearMap.smulRight_apply,
      LinearMap.smul_apply] using h
  have htrace := congrArg (LinearMap.trace ℝ (E [⋀^Fin 2]→L[ℝ] ℝ)) heq
  simp only [_root_.map_smul, _root_.map_sum, smul_eq_mul, LinearMap.trace_smulRight] at htrace
  change 2 * LinearMap.trace ℝ _ A =
    ∑ i, ∑ j, A (elementaryCovector B.cDualBasis ![i,j]) ![B i,B j] at htrace
  linarith

end ContinuousAlternatingMap
end
end
-- ====== end DifferentialGeometry/Tensor/Alternating/Trace.lean ======

-- ====== begin DifferentialGeometry/Geometry/Curvature/CurvatureOperator/ScalarPositivity.lean ======
section


set_option autoImplicit false
noncomputable section
open DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff BigOperators
namespace DifferentialGeometry.Geometry.Curvature
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E] [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

noncomputable local instance scalarTwoFormFiniteDimensional (x : M) :
    FiniteDimensional Real (TangentSpace I x [⋀^Fin 2]→L[Real] Real) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := 2)
    (Module.finBasis Real (TangentSpace I x))).finiteDimensional_of_finite

omit [T2Space M] in
private theorem curvatureOperatorEndomorphismAt_pair_apply_orthonormal
    {n : ℕ} (g : SmoothRiemannianMetric I M) (x : M)
    (basis : Module.Basis (Fin n) Real (TangentSpace I x))
    (horth : ∀ i j, g.inner x (basis i) (basis j) = if i = j then (1 : Real) else 0)
    (A : algebraicCurvatureTensorSubmodule (I := I) (M := M) x) (i j : Fin n) :
    curvatureOperatorEndomorphismAt (I := I) g x A
      (ContinuousAlternatingMap.elementaryCovector basis.cDualBasis ![i,j])
      ![basis i,basis j] =
      (A : Tensor0SSpace 4 I x) ![basis i,basis j,basis j,basis i] := by
  rw [curvatureOperatorEndomorphismAt_elementaryCovector_apply g x basis horth A]
  have hlast := (mem_algebraicCurvatureTensorSubmodule_iff_symmetries.mp A.property).2.1
    (basis i) (basis j) (basis i) (basis j)
  have hvec (v w z u : TangentSpace I x) :
      tensor04StandardAt (A : Tensor0SSpace 4 I x) v w z u =
        (A : Tensor0SSpace 4 I x) ![v,w,z,u] := by
    unfold tensor04StandardAt
    congr 1
    funext q
    fin_cases q <;> rfl
  simp only [hvec] at hlast
  linarith

private theorem metricScalarAt_eq_sum_rm04_orthonormal
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (g : SmoothRiemannianMetric I M) (x : M)
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (horth : ∀ i j, g.inner x (basis i) (basis j) = if i = j then (1 : Real) else 0) :
    metricScalarAt (I := I) g x =
      ∑ i : Idx, ∑ a : Idx,
        metricRm04 (I := I) (M := M) g x
          (vec4 (basis a) (basis i) (basis i) (basis a)) := by
  rw [metricScalarAt_def, Operator.metricTracePair0SAt_eq_sum_basis
    (I := I) g basis (identityInvMetric (Idx := Idx))
    (metricInverseInBasis_identity_of_orthonormal g basis horth)]
  simp only [identityInvMetric, diagonalInvMetric, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  apply Finset.sum_congr rfl
  intro i _
  exact ricci_diag_eq_sum_rm04_diag_of_orthonormal (I := I) g basis
    (metricRicci (I := I) g) (metricRm13 (I := I) g) (metricRm04 (I := I) g)
    (metricCurvatureSections (I := I) g).ricciRealizes
    (rm04LowersRm13At_of_realizes (I := I) g (metricCov (I := I) g)
      (metricRm13 (I := I) g) (metricRm04 (I := I) g)
      (metricCurvatureSections (I := I) g).rm13Realizes (metricCurvatureSections (I := I) g).rm04Realizes x)
    horth i i

theorem trace_curvatureOperatorEndomorphismAt_eq_half_metricScalarAt
    (g : SmoothRiemannianMetric I M) (x : M) :
    LinearMap.trace Real (TangentSpace I x [⋀^Fin 2]→L[Real] Real)
      (curvatureOperatorEndomorphismAt (I := I) g x
        ⟨metricRm04 (I := I) g x,
          metricRm04At_mem_algebraicCurvatureTensorSubmodule (I := I) g x⟩).toLinearMap =
      metricScalarAt (I := I) g x / 2 := by
  obtain ⟨basis, horth⟩ : ∃ basis : Module.Basis
      (Fin (Module.finrank Real (TangentSpace I x))) Real (TangentSpace I x),
      ∀ i j, g.inner x (basis i) (basis j) = if i = j then 1 else 0 := by
    let D := (tangentMetricData (I := I) g x).metric
    let _ : InnerProductSpace.Core Real (TangentSpace I x) := D.toCore
    let _ : NormedAddCommGroup (TangentSpace I x) :=
      @InnerProductSpace.Core.toNormedAddCommGroup Real (TangentSpace I x) _ _ _ D.toCore
    let _ : InnerProductSpace Real (TangentSpace I x) :=
      @InnerProductSpace.ofCore Real (TangentSpace I x) _ _ _ D.toCore.toCore
    let basis := stdOrthonormalBasis Real (TangentSpace I x)
    refine ⟨basis.toBasis, ?_⟩
    intro i j
    change D.inner (basis i) (basis j) = if i = j then 1 else 0
    rw [← D.toCore_inner]
    exact basis.inner_eq_ite i j
  rw [ContinuousAlternatingMap.trace_eq_half_sum_pair basis]
  simp_rw [ContinuousLinearMap.coe_coe,
    curvatureOperatorEndomorphismAt_pair_apply_orthonormal g x basis horth]
  rw [metricScalarAt_eq_sum_rm04_orthonormal g x basis horth]
  rw [Finset.sum_comm]
  simp only [div_eq_mul_inv, one_mul]
  rw [mul_comm]
  congr 1

theorem metricScalarAt_pos_of_curvatureOperator_ne_zero
    (g : SmoothRiemannianMetric I M) (x : M)
    (hpositive : ∀ a : TangentSpace I x [⋀^Fin 2]→L[Real] Real,
      0 ≤ (twoFormMetricData (I := I) g x).inner
        (curvatureOperatorEndomorphismAt (I := I) g x
          ⟨metricRm04 (I := I) g x,
            metricRm04At_mem_algebraicCurvatureTensorSubmodule (I := I) g x⟩ a) a)
    (hne : curvatureOperatorEndomorphismAt (I := I) g x
      ⟨metricRm04 (I := I) g x,
        metricRm04At_mem_algebraicCurvatureTensorSubmodule (I := I) g x⟩ ≠ 0) :
    0 < metricScalarAt (I := I) g x := by
  have htrace := (twoFormMetricData (I := I) g x).trace_pos_of_isSymmetric_of_nonneg_of_ne_zero
    (curvatureOperatorEndomorphismAt (I := I) g x
      ⟨metricRm04 (I := I) g x,
        metricRm04At_mem_algebraicCurvatureTensorSubmodule (I := I) g x⟩).toLinearMap
    (curvatureOperatorEndomorphismAt_isSymmetric (I := I) g x _) hpositive
    (fun hz => hne (ContinuousLinearMap.ext fun a => LinearMap.congr_fun hz a))
  rw [trace_curvatureOperatorEndomorphismAt_eq_half_metricScalarAt] at htrace
  linarith

theorem metricScalarAt_pos_of_curvatureOperator_rank_pos
    (g : SmoothRiemannianMetric I M) (x : M)
    (hpositive : ∀ a : TangentSpace I x [⋀^Fin 2]→L[Real] Real,
      0 ≤ (twoFormMetricData (I := I) g x).inner
        (curvatureOperatorEndomorphismAt (I := I) g x
          ⟨metricRm04 (I := I) g x,
            metricRm04At_mem_algebraicCurvatureTensorSubmodule (I := I) g x⟩ a) a)
    (hrank : 0 < Module.finrank Real
      (curvatureOperatorImageAt (I := I) g x
        ⟨metricRm04 (I := I) g x,
          metricRm04At_mem_algebraicCurvatureTensorSubmodule (I := I) g x⟩)) :
    0 < metricScalarAt (I := I) g x := by
  apply metricScalarAt_pos_of_curvatureOperator_ne_zero g x hpositive
  intro hzero
  change 0 < Module.finrank Real
    (curvatureOperatorEndomorphismAt (I := I) g x
      ⟨metricRm04 (I := I) g x,
        metricRm04At_mem_algebraicCurvatureTensorSubmodule (I := I) g x⟩).toLinearMap.range at hrank
  rw [hzero] at hrank
  change 0 < Module.finrank Real (LinearMap.range
    (0 : (TangentSpace I x [⋀^Fin 2]→L[Real] Real) →ₗ[Real]
      (TangentSpace I x [⋀^Fin 2]→L[Real] Real))) at hrank
  rw [LinearMap.range_zero, finrank_bot] at hrank
  exact (lt_irrefl 0) hrank

theorem metricScalarAt_eq_zero_of_curvatureOperatorEndomorphismAt_eq_zero
    (g : SmoothRiemannianMetric I M) (x : M)
    (hzero : curvatureOperatorEndomorphismAt (I := I) g x
      ⟨metricRm04 (I := I) g x,
        metricRm04At_mem_algebraicCurvatureTensorSubmodule (I := I) g x⟩ = 0) :
    metricScalarAt (I := I) g x = 0 := by
  have htrace := trace_curvatureOperatorEndomorphismAt_eq_half_metricScalarAt g x
  have htrzero : LinearMap.trace Real (TangentSpace I x [⋀^Fin 2]→L[Real] Real)
      (curvatureOperatorEndomorphismAt (I := I) g x
        ⟨metricRm04 (I := I) g x,
          metricRm04At_mem_algebraicCurvatureTensorSubmodule (I := I) g x⟩).toLinearMap = 0 := by
    rw [hzero]
    change LinearMap.trace Real (TangentSpace I x [⋀^Fin 2]→L[Real] Real)
      (0 : (TangentSpace I x [⋀^Fin 2]→L[Real] Real) →ₗ[Real]
        (TangentSpace I x [⋀^Fin 2]→L[Real] Real)) = 0
    exact map_zero _
  rw [htrace] at htrzero
  linarith

end DifferentialGeometry.Geometry.Curvature
end
end
-- ====== end DifferentialGeometry/Geometry/Curvature/CurvatureOperator/ScalarPositivity.lean ======

-- ====== begin DifferentialGeometry/Geometry/Curvature/DimensionThree/ScalarPositivity.lean ======
section


set_option autoImplicit false

noncomputable section

open DifferentialGeometry.Tensor0SBundle
open Bundle
open scoped Manifold ContDiff RealInnerProductSpace

namespace DifferentialGeometry.Geometry.Curvature.DimensionThree

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I ∞ M] [T2Space M]

noncomputable local instance scalarPositivityTwoFormFiniteDimensional
    (x : M) :
    FiniteDimensional Real (TangentSpace I x [⋀^Fin 2]→L[Real] Real) :=
    (ContinuousAlternatingMap.elementaryCovectorBasis (k := 2)
    (Module.finBasis Real (TangentSpace I x))).finiteDimensional_of_finite

omit [T2Space M] in
theorem curvatureOperatorEndomorphismAt_inner_nonneg_of_mem_nonnegativeCone
    (hdim : Module.finrank ℝ E = 3) (g : SmoothRiemannianMetric I M) (x : M)
    (A : algebraicCurvatureTensorSubmodule (I := I) (M := M) x)
    (hA : A ∈ algebraicCurvatureOperatorNonnegativeCone (I := I) (M := M))
    (a : TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) :
    0 ≤ (twoFormMetricData g x).inner (curvatureOperatorEndomorphismAt g x A a) a := by
  let _ : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let _ : NormedAddCommGroup (TangentSpace I x) :=
    Bundle.instNormedAddCommGroupOfRiemannianBundleOfIsTopologicalAddGroupOfContinuousConstSMulReal
      (E := (TangentSpace I : M → Type _)) x
  let _ : InnerProductSpace ℝ (TangentSpace I x) :=
    Bundle.instInnerProductSpaceReal (E := (TangentSpace I : M → Type _)) x
  let ι : TangentSpace I x ≃L[ℝ] TangentSpace I x := ContinuousLinearEquiv.refl ℝ _
  have hmetric : ∀ v w, g.inner x (ι v) (ι w) = ⟪v, w⟫ := by intros; rfl
  let e := (exteriorPower.musicalEquiv (E := TangentSpace I x) 2).trans
    (ι.continuousAlternatingMapCongrLeft (ι := Fin 2))
  obtain ⟨u, hu⟩ := e.surjective a
  have hpos := traceNormalizedCurvatureEndomorphism_pullback_isPositive_of_mem_nonnegativeCone
    A hA ι.toContinuousLinearMap
  have hp := curvatureOperatorPairingAt_pullback_musical (F := TangentSpace I x) hdim g x A ι hmetric u u
  rw [twoFormMetricData_inner_curvatureOperatorEndomorphismAt, ← hu]
  exact hp ▸ hpos.inner_nonneg_left u


theorem metricScalarAt_pos_of_curvatureOperator_rank_one
    (g : SmoothRiemannianMetric I M) (x : M)
    (hpositive : ∀ a : TangentSpace I x [⋀^Fin 2]→L[Real] Real,
      0 ≤ (twoFormMetricData (I := I) g x).inner
        (curvatureOperatorEndomorphismAt (I := I) g x
          ⟨metricRm04 (I := I) g x,
            metricRm04At_mem_algebraicCurvatureTensorSubmodule (I := I) g x⟩ a) a)
    (hrank : Module.finrank Real
        (curvatureOperatorImageAt (I := I) g x
          ⟨metricRm04 (I := I) g x,
            metricRm04At_mem_algebraicCurvatureTensorSubmodule (I := I) g x⟩) = 1) :
    0 < metricScalarAt (I := I) g x := by
  exact Curvature.metricScalarAt_pos_of_curvatureOperator_rank_pos g x hpositive
    (by rw [hrank]; exact Nat.zero_lt_one)

theorem metricScalarAt_pos_of_mem_nonnegativeCone_of_curvatureOperator_rank_one
    (hE : Module.finrank Real E = 3)
    (g : SmoothRiemannianMetric I M) (x : M)
    (hcone : (⟨metricRm04At g x,
      metricRm04At_mem_algebraicCurvatureTensorSubmodule g x⟩ :
        algebraicCurvatureTensorSubmodule (I := I) (M := M) x) ∈
          algebraicCurvatureOperatorNonnegativeCone (I := I) (M := M))
    (hrank : Module.finrank Real (curvatureOperatorImageAt g x
      ⟨metricRm04At g x,
        metricRm04At_mem_algebraicCurvatureTensorSubmodule g x⟩) = 1) :
    0 < metricScalarAt g x := by
  exact metricScalarAt_pos_of_curvatureOperator_rank_one g x
    (fun a => curvatureOperatorEndomorphismAt_inner_nonneg_of_mem_nonnegativeCone
      hE g x _ hcone a) hrank

end DifferentialGeometry.Geometry.Curvature.DimensionThree
end
end
-- ====== end DifferentialGeometry/Geometry/Curvature/DimensionThree/ScalarPositivity.lean ======
