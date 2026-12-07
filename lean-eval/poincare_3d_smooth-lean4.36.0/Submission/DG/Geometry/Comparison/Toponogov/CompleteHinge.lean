-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Comparison/Toponogov/SharpRadialHessian.lean, DifferentialGeometry/Geometry/Comparison/Toponogov/SharpDistanceSupport.lean, DifferentialGeometry/Geometry/Comparison/Toponogov/SquaredDistanceConvexity.lean, DifferentialGeometry/Geometry/Comparison/Toponogov/CompleteHinge.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Comparison.Hessian.Radial
import Submission.DG.Geometry.Comparison.Distance.Hessian
import Submission.DG.Geometry.Comparison.Toponogov.CalabiTail
import Submission.DG.Geometry.Comparison.Toponogov.LowerSupportConvexity
import Submission.DG.Analysis.Calculus.Derivative.Curve
import Submission.DG.Geometry.Exponential.Intrinsic.Geodesic.Smoothness
import Submission.DG.Geometry.Comparison.Toponogov.PrescribedDistanceSupport
import Submission.DG.Geometry.Comparison.Toponogov.ComparisonAngle

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Comparison/Toponogov/SharpRadialHessian.lean ======
section


open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator

set_option autoImplicit false

noncomputable section

open Bundle Filter Function Manifold Set
open scoped ContDiff Manifold Matrix Topology

namespace DifferentialGeometry
namespace Geometry
namespace Riemannian

open Exponential
open Variation
open CovariantDerivativeAlong

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E] [NeZero (Module.finrank Real E)]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
variable [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

private theorem exists_intrinsicJacobi_one_eq
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (p : M) (B : ExponentialInverseBranch (I := I) g hEnorm p)
    {u : TangentSpace I p}
    (hu : tangentSpaceModelContinuousLinearEquiv (I := I) p u ∈ B.hom.source)
    (Y : TangentSpace I (intrinsicGeodesic (I := I) g hEnorm p u 1)) :
    ∃ w : TangentSpace I p,
      intrinsicJacobi (I := I) g hEnorm p u w 1 = Y := by
  let eP : TangentSpace I p ≃L[Real] E :=
    tangentSpaceModelContinuousLinearEquiv (I := I) p
  let uE : E := eP u
  let expf : E → M := fun v =>
    expMapIntrinsic (I := I) g hEnorm p (eP.symm v)
  let q : M := expf uE
  let eU : TangentSpace 𝓘(Real, E) uE ≃L[Real] E :=
    tangentSpaceModelContinuousLinearEquiv (I := 𝓘(Real, E)) uE
  let eQ : TangentSpace I q ≃L[Real] E :=
    tangentSpaceModelContinuousLinearEquiv (I := I) q
  have hq : q ∈ B.dom := by
    have hqexp : q = B.hom uE := B.hom_eq hu
    rw [hqexp]
    exact B.hom.map_source hu
  have hinv : B.inv q = uE := by
    simpa only [q, expf, uE, eP] using B.left_inv hu
  let dInv : E := eU (mfderiv I 𝓘(Real, E) B.inv q Y)
  let w : TangentSpace I p := eP.symm dInv
  refine ⟨w, ?_⟩
  have hexpInv := exp_inv_mfderiv (I := I) B hq Y
  rw [hinv] at hexpInv
  have hmodel :
      eQ (mfderiv 𝓘(Real, E) I expf uE (eU.symm dInv)) = eQ Y := by
    dsimp only [q, expf, uE, eP, eU, eQ, dInv] at hexpInv ⊢
    exact hexpInv
  have hexp :
      mfderiv 𝓘(Real, E) I expf uE (eU.symm dInv) = Y :=
    eQ.injective hmodel
  let expOld : E → M := fun v =>
    expMapIntrinsic (I := I) g hEnorm p
      (v : TangentSpace I p)
  have hexpFun : expOld = expf := by
    funext v
    simp only [expOld, expf, eP,
      tangentSpaceModelContinuousLinearEquiv_symm_apply]
  have hcurve :
      (fun s : Real => intrinsicGeodesic (I := I) g hEnorm p
        (uE + s • dInv : TangentSpace I p) 1) =
        fun s => intrinsicGeodesic (I := I) g hEnorm p
          (u + s • w) 1 := by
    funext s
    congr 2
  have hj := intrinsic_jacobi_one (I := I) g hEnorm p uE dInv
  change
    mfderiv 𝓘(Real, Real) I
        (fun s : Real => intrinsicGeodesic (I := I) g hEnorm p
          (uE + s • dInv : TangentSpace I p) 1)
        0 (1 : Real) =
      mfderiv 𝓘(Real, E) I expOld uE
        (dInv : TangentSpace 𝓘(Real, E) uE) at hj
  rw [hexpFun] at hj
  have hdir :
      (dInv : TangentSpace 𝓘(Real, E) uE) = eU.symm dInv := by
    with_unfolding_all rfl
  have hrhs :
      mfderiv 𝓘(Real, E) I expf uE
          (dInv : TangentSpace 𝓘(Real, E) uE) = Y := by
    rw [hdir]
    exact hexp
  rw [hrhs] at hj
  rw [hcurve] at hj
  with_unfolding_all exact hj

private theorem branchHess_perp_radial_eq_zero
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (p : M) (v : TangentSpace I p)
    (B : ExponentialInverseBranch (I := I) g hEnorm p)
    (hv : 0 < g.inner p v v)
    (hsrc : tangentSpaceModelContinuousLinearEquiv (I := I) p v ∈
      B.hom.source)
    (Y : TangentSpace I
      (intrinsicGeodesic (I := I) g hEnorm p v 1))
    (hYperp : g.inner
      (intrinsicGeodesic (I := I) g hEnorm p v 1)
      (curveVelocity (I := I)
        (intrinsicGeodesic (I := I) g hEnorm p v) 1) Y = 0) :
    hessFun (I := I) g (branchRadius (I := I) g B)
        (intrinsicGeodesic (I := I) g hEnorm p v 1) Y
        (curveVelocity (I := I)
          (intrinsicGeodesic (I := I) g hEnorm p v) 1) = 0 := by
  let γ : Real → M := intrinsicGeodesic (I := I) g hEnorm p v
  let J : TangentSpace I p → ∀ t, TangentSpace I (γ t) := fun w =>
    intrinsicJacobi (I := I) g hEnorm p v w
  obtain ⟨w, hw⟩ :=
    exists_intrinsicJacobi_one_eq (I := I) g hEnorm p B hsrc Y
  have hGauss := intrinsicJacobi_perp (I := I) g hEnorm p v w
  have hGauss' :
      g.inner (intrinsicGeodesic (I := I) g hEnorm p v 1)
          (curveVelocity (I := I)
            (intrinsicGeodesic (I := I) g hEnorm p v) 1)
          (intrinsicJacobi (I := I) g hEnorm p v w 1) =
        g.inner p v w := by
    with_unfolding_all exact hGauss
  have hvw : g.inner p v w = 0 := by
    rw [hw, hYperp] at hGauss'
    exact hGauss'.symm
  have hDperp :
      g.inner (γ 1) (covDerivAlong (I := I) g γ (J w) 1)
        (curveVelocity (I := I) γ 1) = 0 := by
    rw [g.symm (γ 1)]
    simpa only [γ, J] using
      intrinsicJacobi_dperp (I := I) g hEnorm p v w one_ne_zero hvw
  have hshape := branchHess_jacobi (I := I) B hsrc hv
    (w₁ := w) (w₂ := v)
  dsimp only at hshape
  change hessFun (I := I) g (branchRadius (I := I) g B) (γ 1)
    (J w 1) (intrinsicJacobi (I := I) g hEnorm p v v 1) = _ at hshape
  rw [intrinsicJacobi_self (I := I) g hEnorm p v, hDperp, hvw,
    zero_div, zero_mul, zero_div, sub_zero] at hshape
  rw [← hw]
  simpa only [γ, J] using hshape

private theorem branchHess_symm
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (p : M) (v : TangentSpace I p)
    (B : ExponentialInverseBranch (I := I) g hEnorm p)
    (hv : 0 < g.inner p v v)
    (hsrc : tangentSpaceModelContinuousLinearEquiv (I := I) p v ∈
      B.hom.source)
    (Y Z : TangentSpace I
      (intrinsicGeodesic (I := I) g hEnorm p v 1)) :
    hessFun (I := I) g (branchRadius (I := I) g B)
        (intrinsicGeodesic (I := I) g hEnorm p v 1) Y Z =
      hessFun (I := I) g (branchRadius (I := I) g B)
        (intrinsicGeodesic (I := I) g hEnorm p v 1) Z Y := by
  let q : M := expMapIntrinsic (I := I) g hEnorm p v
  obtain ⟨U, hUopen, hqU, hrU⟩ :=
    branchRadius_open (I := I) B hsrc hv
  obtain ⟨rSmooth, hrSmooth, hr_eq⟩ :=
    DifferentialGeometry.exists_smooth_germ (I := I) hUopen hqU hrU
  have hcongr := hessFun_congr (I := I) g hr_eq
  have hsymm := hessFun_symm_of_boundaryless (I := I) g hrSmooth q Y Z
  change hessFun (I := I) g (branchRadius (I := I) g B) q Y Z =
    hessFun (I := I) g (branchRadius (I := I) g B) q Z Y
  calc
    _ = hessFun (I := I) g rSmooth q Y Z := by
      exact congrArg (fun T => T Y Z) hcongr.symm
    _ = hessFun (I := I) g rSmooth q Z Y := hsymm
    _ = _ := by
      exact congrArg (fun T => T Z Y) hcongr

theorem branchHess_sharp_le_of_minimizing_of_sectional_curvature_nonnegative
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (p : M) (u : TangentSpace I p) (L : Real)
    (B : ExponentialInverseBranch (I := I) g hEnorm p)
    (hL : 0 < L)
    (hu : g.inner p u u = 1)
    (hsrc : tangentSpaceModelContinuousLinearEquiv (I := I) p (L • u) ∈
      B.hom.source)
    (hmin : ∀ η : Real → M,
      ContMDiffOn 𝓘(Real, Real) I 1 η (Set.Icc 0 L) →
      η 0 = p →
      η L = intrinsicGeodesic (I := I) g hEnorm p u L →
      arcLength (I := I) g
          (intrinsicGeodesic (I := I) g hEnorm p u) 0 L ≤
        arcLength (I := I) g η 0 L)
    (hsec : ∀ t ∈ Set.Icc (0 : Real) L,
      metricRm04At (I := I) g
          (intrinsicGeodesic (I := I) g hEnorm p u t) ∈
        DifferentialGeometry.tensor04SectionalNonnegativeCone
          (I := I) (M := M))
    (Y : TangentSpace I
      (intrinsicGeodesic (I := I) g hEnorm p (L • u) 1)) :
    hessFun (I := I) g (branchRadius (I := I) g B)
        (intrinsicGeodesic (I := I) g hEnorm p (L • u) 1) Y Y ≤
      (g.inner (intrinsicGeodesic (I := I) g hEnorm p (L • u) 1) Y Y -
        (g.inner (intrinsicGeodesic (I := I) g hEnorm p (L • u) 1)
          (curveVelocity (I := I) (intrinsicGeodesic (I := I) g hEnorm p (L • u)) 1)
          Y / L) ^ 2) / L := by
  let v : TangentSpace I p := L • u
  let γ : Real → M := intrinsicGeodesic (I := I) g hEnorm p v
  let q : M := γ 1
  let V : TangentSpace I q := curveVelocity (I := I) γ 1
  let Hess := hessFun (I := I) g (branchRadius (I := I) g B) q
  have hv : 0 < g.inner p v v := by
    dsimp only [v]
    rw [gInner_smul_self (I := I) g p L u, hu]
    positivity
  have hVsq : g.inner q V V = L ^ 2 := by
    calc
      g.inner q V V = g.inner p v v := by
        with_unfolding_all exact
          intrinsicGeodesic_speedSq_eq (I := I) g hEnorm p v 1
      _ = L ^ 2 := by
        dsimp only [v]
        rw [gInner_smul_self (I := I) g p L u, hu, mul_one]
  let a : Real := g.inner q V Y / L ^ 2
  let Z : TangentSpace I q := Y - a • V
  have hZperp : g.inner q V Z = 0 := by
    dsimp only [Z, a]
    rw [map_sub, map_smul, smul_eq_mul, hVsq]
    field_simp
    ring
  have hZbound : Hess Z Z ≤ g.inner q Z Z / L := by
    simpa only [Hess, q, γ, v] using
      branchHess_le_of_minimizing_of_sectional_curvature_nonnegative
        (I := I) g hEnorm p u L B hL hu hsrc hmin hsec Z
  have hZV : Hess Z V = 0 := by
    simpa only [Hess, q, γ, v, V] using
      branchHess_perp_radial_eq_zero (I := I) g hEnorm p v B hv hsrc Z hZperp
  have hsymm : Hess Z V = Hess V Z := by
    simpa only [Hess, q, γ, v, V] using
      branchHess_symm (I := I) g hEnorm p v B hv hsrc Z V
  have hVZ : Hess V Z = 0 := hsymm.symm.trans hZV
  have hsrcv : (v : E) ∈ B.hom.source := by
    with_unfolding_all exact hsrc
  have hVV : Hess V V = 0 := by
    simpa only [Hess, q, γ, v, V] using
      branchHess_radial (I := I) B (u := v) hsrcv hv
  have hYdecomp : Y = Z + a • V := by
    dsimp only [Z]
    module
  have hHZaV : Hess Z (a • V) = 0 := by
    calc
      Hess Z (a • V) = a • Hess Z V := (Hess Z).map_smul a V
      _ = 0 := by rw [hZV, smul_zero]
  have hHaVZ : Hess (a • V) Z = 0 := by
    calc
      Hess (a • V) Z = a • Hess V Z := LinearMap.map_smul₂ Hess a V Z
      _ = 0 := by rw [hVZ, smul_zero]
  have hHaVaV : Hess (a • V) (a • V) = 0 := by
    calc
      Hess (a • V) (a • V) = a • Hess V (a • V) :=
        LinearMap.map_smul₂ Hess a V (a • V)
      _ = a • (a • Hess V V) := by rw [(Hess V).map_smul]
      _ = 0 := by rw [hVV, smul_zero, smul_zero]
  have hHdecomp : Hess Y Y = Hess Z Z := by
    rw [hYdecomp]
    have hleft := LinearMap.map_add₂ Hess Z (a • V) (Z + a • V)
    have hrightZ := (Hess Z).map_add Z (a • V)
    have hrightaV := (Hess (a • V)).map_add Z (a • V)
    calc
      Hess (Z + a • V) (Z + a • V) =
          (Hess Z Z + Hess Z (a • V)) +
            (Hess (a • V) Z + Hess (a • V) (a • V)) :=
        hleft.trans
          (congrArg₂ (fun x y : Real => x + y) hrightZ hrightaV)
      _ = Hess Z Z := by rw [hHZaV, hHaVZ, hHaVaV]; ring
  have hZVinner : g.inner q Z V = 0 := by
    rw [g.symm q]
    exact hZperp
  have hGZaV : g.inner q Z (a • V) = 0 := by
    calc
      g.inner q Z (a • V) = a • g.inner q Z V :=
        (g.inner q Z).map_smul a V
      _ = 0 := by rw [hZVinner, smul_zero]
  have hGaVZ : g.inner q (a • V) Z = 0 := by
    calc
      g.inner q (a • V) Z = a • g.inner q V Z :=
        ContinuousLinearMap.map_smul₂ (g.inner q) a V Z
      _ = 0 := by rw [hZperp, smul_zero]
  have hGaVaV :
      g.inner q (a • V) (a • V) = a ^ 2 * g.inner q V V := by
    rw [ContinuousLinearMap.map_smul₂, ContinuousLinearMap.map_smul,
      smul_eq_mul]
    ring
  have hnorm :
      g.inner q Y Y = g.inner q Z Z + a ^ 2 * g.inner q V V := by
    rw [hYdecomp]
    have hleft :=
      ContinuousLinearMap.map_add₂ (g.inner q) Z (a • V) (Z + a • V)
    have hrightZ := (g.inner q Z).map_add Z (a • V)
    have hrightaV := (g.inner q (a • V)).map_add Z (a • V)
    calc
      g.inner q (Z + a • V) (Z + a • V) =
          (g.inner q Z Z + g.inner q Z (a • V)) +
            (g.inner q (a • V) Z + g.inner q (a • V) (a • V)) :=
        hleft.trans
          (congrArg₂ (fun x y : Real => x + y) hrightZ hrightaV)
      _ = g.inner q Z Z + a ^ 2 * g.inner q V V := by
        rw [hGZaV, hGaVZ, hGaVaV]
        ring
  have hradial : a ^ 2 * g.inner q V V = (g.inner q V Y / L) ^ 2 := by
    rw [hVsq]
    dsimp only [a]
    field_simp
  have hnorm_exact : g.inner q Z Z =
      g.inner q Y Y - (g.inner q V Y / L) ^ 2 := by
    rw [hradial] at hnorm
    linarith only [hnorm]
  calc
    Hess Y Y = Hess Z Z := hHdecomp
    _ ≤ g.inner q Z Z / L := hZbound
    _ = (g.inner q Y Y - (g.inner q V Y / L) ^ 2) / L := by rw [hnorm_exact]


theorem branchHess_gradient_le_of_minimizing_of_sectional_curvature_nonnegative
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (p : M) (u : TangentSpace I p) (L : Real)
    (B : ExponentialInverseBranch (I := I) g hEnorm p)
    (hL : 0 < L)
    (hu : g.inner p u u = 1)
    (hsrc : tangentSpaceModelContinuousLinearEquiv (I := I) p (L • u) ∈
      B.hom.source)
    (hmin : ∀ η : Real → M,
      ContMDiffOn 𝓘(Real, Real) I 1 η (Set.Icc 0 L) →
      η 0 = p →
      η L = intrinsicGeodesic (I := I) g hEnorm p u L →
      arcLength (I := I) g
          (intrinsicGeodesic (I := I) g hEnorm p u) 0 L ≤
        arcLength (I := I) g η 0 L)
    (hsec : ∀ t ∈ Set.Icc (0 : Real) L,
      metricRm04At (I := I) g
          (intrinsicGeodesic (I := I) g hEnorm p u t) ∈
        DifferentialGeometry.tensor04SectionalNonnegativeCone
          (I := I) (M := M))
    (Y : TangentSpace I
      (intrinsicGeodesic (I := I) g hEnorm p (L • u) 1)) :
    hessFun (I := I) g (branchRadius (I := I) g B)
        (intrinsicGeodesic (I := I) g hEnorm p (L • u) 1) Y Y ≤
      (g.inner (intrinsicGeodesic (I := I) g hEnorm p (L • u) 1) Y Y -
        (g.inner (intrinsicGeodesic (I := I) g hEnorm p (L • u) 1)
          (gradientFun (I := I) g (branchRadius (I := I) g B)
            (intrinsicGeodesic (I := I) g hEnorm p (L • u) 1)) Y) ^ 2) / L := by
  let v : TangentSpace I p := L • u
  let q : M := intrinsicGeodesic (I := I) g hEnorm p v 1
  let V : TangentSpace I q :=
    curveVelocity (I := I) (intrinsicGeodesic (I := I) g hEnorm p v) 1
  have hvsq : g.inner p v v = L ^ 2 := by
    dsimp only [v]
    rw [gInner_smul_self (I := I) g p L u, hu, mul_one]
  have hv : 0 < g.inner p v v := hvsq.symm ▸ sq_pos_of_pos hL
  have hgrad : gradientFun (I := I) g (branchRadius (I := I) g B) q =
      L⁻¹ • V := by
    have h := grad_branchRadius (I := I) B hsrc hv
    rw [hvsq, Real.sqrt_sq_eq_abs, abs_of_pos hL] at h
    with_unfolding_all exact h
  have hradial : g.inner q
      (gradientFun (I := I) g (branchRadius (I := I) g B) q) Y =
      g.inner q V Y / L := by
    rw [hgrad, ContinuousLinearMap.map_smul₂, smul_eq_mul]
    ring
  have h := branchHess_sharp_le_of_minimizing_of_sectional_curvature_nonnegative
    (I := I) g hEnorm p u L B hL hu hsrc hmin hsec Y
  change hessFun (I := I) g (branchRadius (I := I) g B) q Y Y ≤
    (g.inner q Y Y -
      (g.inner q (gradientFun (I := I) g (branchRadius (I := I) g B) q) Y) ^ 2) / L
  rw [hradial]
  exact h

end Riemannian
end Geometry
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Geometry/Comparison/Toponogov/SharpRadialHessian.lean ======

-- ====== begin DifferentialGeometry/Geometry/Comparison/Toponogov/SharpDistanceSupport.lean ======
section


open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator

set_option autoImplicit false

noncomputable section

open Bundle Filter Manifold Set Topology
open scoped ContDiff ENNReal Manifold

namespace DifferentialGeometry

open Geometry.Riemannian
open Geometry.Riemannian.Exponential
open Geometry.Riemannian.HopfRinow
open Geometry.Riemannian.Variation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E] [NeZero (Module.finrank Real E)]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem calabiDist_sharp_hess_support_on
    [RiemannianBundle (fun y : M => TangentSpace I y)]
    [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun y : M => TangentSpace I y)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (hsec : ∀ y : M, metricRm04At (I := I) g y ∈
      tensor04SectionalNonnegativeCone (I := I) (M := M))
    {O x : M} (hOx : O ≠ x)
    (hfin : riemannianEDist I O x ≠ (⊤ : ENNReal))
    (s : Real) (hs : 0 < s) (hs_half : s ≤ 1 / 2) :
    let r := (riemannianEDist I O x).toReal
    ∃ rho : M → Real, ∃ U : Set M,
      IsOpen U ∧
      x ∈ U ∧
      ContMDiffOn I 𝓘(Real, Real) ∞ rho U ∧
      rho x = r ∧
      (∀ᶠ y in nhds x, (riemannianEDist I O y).toReal ≤ rho y) ∧
      g.inner x
          (gradientFun (I := I) g rho x)
          (gradientFun (I := I) g rho x) = 1 ∧
      ∀ Y : TangentSpace I x,
        hessFun (I := I) g rho x Y Y ≤
          (g.inner x Y Y -
            (g.inner x (gradientFun (I := I) g rho x) Y) ^ 2) / ((1 - s) * r) := by
  dsimp only
  let r : Real := (riemannianEDist I O x).toReal
  have hdist_ne : riemannianEDist I O x ≠ 0 := by
    intro hzero
    exact hOx (riemannianEDist_eq_zero_imp_eq (I := I) O x hzero)
  have hr : 0 < r := ENNReal.toReal_pos hdist_ne hfin
  have hRic : Geometry.Riemannian.BonnetMyers.RicciBoundedBelow (I := I) g 0 :=
    Geometry.Riemannian.BonnetMyers.ricciLower_of_sec (I := I) g hsec
  obtain ⟨v, hexp, hlen⟩ := minExp_of_ne_top (I := I) g hEnorm O x hfin
  obtain ⟨tail, _hleft, hell⟩ :=
    exists_calabiTail_fraction (I := I) g hEnorm v hexp hlen hr rfl s hs hs_half
  have hdata := calabi_support_of_tail (I := I) g hEnorm 0 le_rfl tail
    (by
      intro _
      dsimp only
      intro t _
      simpa using hRic _ _)
  obtain ⟨_hrho_inf, hrho_x, hupper, _hrho_ev, _hrho_grad,
    hgrad_norm, _hlap⟩ := hdata
  let rho : M → Real := fun y =>
    tail.initialLength + branchRadius (I := I) g tail.branch y
  have hrad_x :
      branchRadius (I := I) g tail.branch x = tail.terminalLength := by
    calc
      branchRadius (I := I) g tail.branch x =
          branchRadius (I := I) g tail.branch
            (expMapIntrinsic (I := I) g hEnorm tail.splitPoint tail.endpointVector) :=
        congrArg (branchRadius (I := I) g tail.branch) tail.exp_eq.symm
      _ = Real.sqrt (g.inner tail.splitPoint tail.endpointVector tail.endpointVector) :=
        branchRadius_exp (I := I) tail.branch tail.source_mem
      _ = tail.terminalLength := tail.endpointVector_norm
  have hpx_upper :
      riemannianEDist I tail.splitPoint x ≤ ENNReal.ofReal tail.terminalLength := by
    have h := tail.branch.edist_le_radius tail.target_mem
    rw [hrad_x] at h
    exact h
  have hfull : riemannianEDist I O x = ENNReal.ofReal r := by
    dsimp only [r]
    exact (ENNReal.ofReal_toReal hfin).symm
  have hsplit :
      ENNReal.ofReal r =
        ENNReal.ofReal tail.initialLength + ENNReal.ofReal tail.terminalLength := by
    rw [← ENNReal.ofReal_add tail.initialLength_nonneg tail.terminalLength_pos.le, tail.length_sum]
  have hpx_lower :
      ENNReal.ofReal tail.terminalLength ≤ riemannianEDist I tail.splitPoint x := by
    apply (ENNReal.add_le_add_iff_left ENNReal.ofReal_ne_top).mp
    calc
      ENNReal.ofReal tail.initialLength + ENNReal.ofReal tail.terminalLength =
          ENNReal.ofReal r := hsplit.symm
      _ = riemannianEDist I O x := hfull.symm
      _ ≤ riemannianEDist I O tail.splitPoint + riemannianEDist I tail.splitPoint x :=
        riemannianEDist_triangle
      _ = ENNReal.ofReal tail.initialLength + riemannianEDist I tail.splitPoint x := by
        rw [tail.initial_edist]
  have hpx :
      riemannianEDist I tail.splitPoint x = ENNReal.ofReal tail.terminalLength :=
    le_antisymm hpx_upper hpx_lower
  have hu_sq : g.inner tail.splitPoint tail.endpointVector tail.endpointVector = tail.terminalLength ^ 2 := by
    have hsq := Real.sq_sqrt
      (gInner_self_nonneg (I := I) g tail.splitPoint tail.endpointVector)
    rw [tail.endpointVector_norm] at hsq
    exact hsq.symm
  let e : TangentSpace I tail.splitPoint := tail.terminalLength⁻¹ • tail.endpointVector
  have he_unit : g.inner tail.splitPoint e e = 1 := by
    dsimp only [e]
    rw [gInner_smul_self (I := I) g tail.splitPoint, hu_sq]
    field_simp [tail.terminalLength_pos.ne']
  have hscale : tail.terminalLength • e = tail.endpointVector := by
    dsimp only [e]
    rw [smul_smul, mul_inv_cancel₀ tail.terminalLength_pos.ne', one_smul]
  let gamma : Real → M :=
    intrinsicGeodesic (I := I) g hEnorm tail.splitPoint e
  have hend : gamma tail.terminalLength = x := by
    dsimp only [gamma]
    rw [← intrinsicGeodesic_smul (I := I) g hEnorm tail.splitPoint e tail.terminalLength,
      hscale, ← expMapIntrinsic_def]
    exact tail.exp_eq
  have hmin : ∀ eta : Real → M,
      ContMDiffOn 𝓘(Real, Real) I 1 eta (Set.Icc 0 tail.terminalLength) →
      eta 0 = tail.splitPoint → eta tail.terminalLength = gamma tail.terminalLength →
      arcLength (I := I) g gamma 0 tail.terminalLength ≤
        arcLength (I := I) g eta 0 tail.terminalLength := by
    intro eta heta heta0 hetaell
    have heta_end : eta tail.terminalLength = x := hetaell.trans hend
    have heta_nonneg : 0 ≤ arcLength (I := I) g eta 0 tail.terminalLength := by
      unfold arcLength
      exact intervalIntegral.integral_nonneg tail.terminalLength_pos.le
        (fun _ _ => Real.sqrt_nonneg _)
    have hed :
        riemannianEDist I (eta 0) (eta tail.terminalLength) ≤
          ENNReal.ofReal (arcLength (I := I) g eta 0 tail.terminalLength) :=
      Geometry.Riemannian.Geodesic.riemannianEDist_le_arcLength
        (I := I) g tail.terminalLength_pos.le heta
        (fun t _ => hEnorm (eta t) _)
    have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hed
    have hell_le : tail.terminalLength ≤ arcLength (I := I) g eta 0 tail.terminalLength := by
      rw [heta0, heta_end, hpx, ENNReal.toReal_ofReal tail.terminalLength_pos.le,
        ENNReal.toReal_ofReal heta_nonneg] at hreal
      exact hreal
    dsimp only [gamma]
    rw [arcLength_radial (I := I) g hEnorm tail.splitPoint e,
      he_unit, Real.sqrt_one, sub_zero, mul_one]
    exact hell_le
  have hsrc :
      tangentSpaceModelContinuousLinearEquiv (I := I) tail.splitPoint
          (tail.terminalLength • e) ∈ tail.branch.hom.source := by
    rw [hscale]
    with_unfolding_all exact tail.source_mem
  have hsec_tail : ∀ t ∈ Set.Icc (0 : Real) tail.terminalLength,
      metricRm04At (I := I) g (gamma t) ∈
        tensor04SectionalNonnegativeCone (I := I) (M := M) := by
    intro t _
    exact hsec (gamma t)
  have hend' :
      intrinsicGeodesic (I := I) g hEnorm tail.splitPoint (tail.terminalLength • e) 1 = x := by
    rw [hscale, ← expMapIntrinsic_def]
    exact tail.exp_eq
  have hcomp :=
    Geometry.Riemannian.branchHess_gradient_le_of_minimizing_of_sectional_curvature_nonnegative
      (I := I) g hEnorm tail.splitPoint e tail.terminalLength tail.branch tail.terminalLength_pos he_unit
        hsrc hmin hsec_tail
  rw [hend'] at hcomp
  obtain ⟨U, hUopen, hxU, hbrU⟩ :=
    branchRadius_open (I := I) tail.branch tail.source_mem
      (Real.sqrt_pos.mp (tail.endpointVector_norm.symm ▸ tail.terminalLength_pos))
  rw [tail.exp_eq] at hxU
  have hhess := hessFun_add_const (I := I) g tail.initialLength hUopen hbrU hxU
  have hbrDiff := (hbrU x hxU).contMDiffAt (hUopen.mem_nhds hxU) |>.mdifferentiableAt
    (by simp)
  have hgrad : gradientFun (I := I) g rho x =
      gradientFun (I := I) g (branchRadius (I := I) g tail.branch) x := by
    dsimp only [rho]
    rw [gradientFun_add (I := I) g mdifferentiableAt_const hbrDiff,
      gradientFun_const, zero_add]
  refine ⟨rho, U, hUopen, hxU, contMDiffOn_const.add hbrU,
    hrho_x, hupper, hgrad_norm, ?_⟩
  intro Y
  change hessFun (I := I) g
    (fun y => tail.initialLength + branchRadius (I := I) g tail.branch y) x Y Y ≤ _
  rw [hhess, hgrad, ← hell]
  exact hcomp Y

end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Geometry/Comparison/Toponogov/SharpDistanceSupport.lean ======

-- ====== begin DifferentialGeometry/Geometry/Comparison/Toponogov/SquaredDistanceConvexity.lean ======
section


set_option autoImplicit false

noncomputable section

open Bundle Filter Manifold Set
open scoped Topology ContDiff Manifold
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.HopfRinow
open DifferentialGeometry.Geometry.Riemannian.Variation

namespace DifferentialGeometry.Geometry.Comparison.Toponogov

private theorem convexOn_of_approx_lower_support {D : Set ℝ} {f : ℝ → ℝ}
    (hD : Convex ℝ D) (hf : ContinuousOn f D)
    (hsupport : ∀ x ∈ interior D, ∀ epsilon : ℝ, 0 < epsilon → ∃ psi : ℝ → ℝ,
      ContDiffAt ℝ 2 psi x ∧ psi x = f x ∧
        (∀ᶠ y in 𝓝 x, psi y ≤ f y) ∧ -epsilon ≤ deriv (deriv psi) x) :
    ConvexOn ℝ D f := by
  refine LinearOrder.convexOn_of_lt hD ?_
  intro a ha b hb hab alpha beta halpha hbeta hsum
  simp only [smul_eq_mul]
  by_contra hbad
  let y : ℝ := alpha * a + beta * b
  have hgap : alpha * f a + beta * f b < f y := lt_of_not_ge hbad
  have hya : y - a = beta * (b - a) := by dsimp [y]; linear_combination a * hsum
  have hby : b - y = alpha * (b - a) := by dsimp [y]; linear_combination -b * hsum
  have hay : a < y := by nlinarith [mul_pos hbeta (sub_pos.2 hab)]
  have hyb : y < b := by nlinarith [mul_pos halpha (sub_pos.2 hab)]
  let c : ℝ := (f b - f a) / (b - a)
  let ell : ℝ → ℝ := fun t => f a + c * (t - a)
  have hca : c * (b - a) = f b - f a := by
    dsimp [c]
    exact div_mul_cancel₀ _ (ne_of_gt (sub_pos.2 hab))
  have hell_a : ell a = f a := by simp [ell]
  have hell_b : ell b = f b := by dsimp [ell]; linarith
  have hell_y : ell y = alpha * f a + beta * f b := by
    dsimp [ell]
    rw [hya]
    linear_combination beta * hca - f a * hsum
  have hdelta : 0 < f y - ell y := by rw [hell_y]; linarith
  let eta : ℝ := (f y - ell y) / (2 * (y - a) * (b - y))
  have heta : 0 < eta := div_pos hdelta (by positivity)
  have heta_eq : eta * (y - a) * (b - y) = (f y - ell y) / 2 := by
    dsimp [eta]
    field_simp [ne_of_gt (sub_pos.2 hay), ne_of_gt (sub_pos.2 hyb)]
  let P : ℝ → ℝ := fun t => eta * (t - a) * (t - b) - ell t
  let G : ℝ → ℝ := fun t => f t + P t
  have hGa : G a = 0 := by simp [G, P, hell_a]
  have hGb : G b = 0 := by simp [G, P, hell_b]
  have hGy : 0 < G y := by dsimp [G, P]; nlinarith [heta_eq]
  have hPcont : Continuous P := by dsimp [P, ell]; fun_prop
  have hGD : ContinuousOn G (Icc a b) :=
    (hf.mono (hD.ordConnected.out ha hb)).add hPcont.continuousOn
  obtain ⟨m, hm, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hab.le) hGD
  have hGm : 0 < G m := lt_of_lt_of_le hGy (hmax ⟨hay.le, hyb.le⟩)
  have ham : a < m := by
    refine lt_of_le_of_ne hm.1 ?_
    intro h
    rw [← h, hGa] at hGm
    exact lt_irrefl _ hGm
  have hmb : m < b := by
    refine lt_of_le_of_ne hm.2 ?_
    intro h
    rw [h, hGb] at hGm
    exact lt_irrefl _ hGm
  have hmD : m ∈ interior D := mem_interior_iff_mem_nhds.2
    (Filter.mem_of_superset (Ioo_mem_nhds ham hmb)
      (Ioo_subset_Icc_self.trans (hD.ordConnected.out ha hb)))
  obtain ⟨psi, hpsiC, hcontact, hbelow, hsecond⟩ := hsupport m hmD eta heta
  let phi : ℝ → ℝ := fun t => psi t + P t
  have hmaxloc : IsLocalMax G m := hmax.isLocalMax (Icc_mem_nhds ham hmb)
  have hphimax : IsLocalMax phi m := by
    filter_upwards [hmaxloc, hbelow] with t ht hle
    dsimp [phi, G] at *
    rw [hcontact]
    linarith
  have hell_deriv (t : ℝ) : HasDerivAt ell c t := by
    simpa only [zero_add, mul_one] using!
      (hasDerivAt_const t (f a)).add (((hasDerivAt_id t).sub_const a).const_mul c)
  have hPderiv (t : ℝ) : HasDerivAt P (eta * (2 * t - a - b) - c) t := by
    have h := ((((hasDerivAt_id t).sub_const a).const_mul eta).mul
      ((hasDerivAt_id t).sub_const b)).sub (hell_deriv t)
    convert! h using 1
    simp only [id_eq]
    ring
  have hPd : deriv P = fun t => eta * (2 * t - a - b) - c :=
    funext fun t => (hPderiv t).deriv
  have hPsecond : HasDerivAt (deriv P) (2 * eta) m := by
    rw [hPd]
    simpa only [mul_one, mul_comm eta 2] using!
      (((((hasDerivAt_id m).const_mul 2).sub_const a).sub_const b).const_mul eta).sub_const c
  have hpsiDiff : ∀ᶠ t in 𝓝 m, DifferentiableAt ℝ psi t :=
    (hpsiC.eventually (by norm_num)).mono fun _ h => h.differentiableAt (by norm_num)
  have hphi_deriv : deriv phi =ᶠ[𝓝 m] fun t => deriv psi t + deriv P t := by
    filter_upwards [hpsiDiff] with t ht
    exact deriv_add ht (hPderiv t).differentiableAt
  have hpsiSecond : DifferentiableAt ℝ (deriv psi) m :=
    (hpsiC.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hphi_second : deriv (deriv phi) m = deriv (deriv psi) m + 2 * eta := by
    rw [hphi_deriv.deriv_eq]
    exact (hpsiSecond.hasDerivAt.add hPsecond).deriv
  have hnonpos := second_deriv_nonpos_of_isLocalMax hphimax
    (hpsiC.continuousAt.add hPcont.continuousAt)
  rw [hphi_second] at hnonpos
  linarith

private theorem second_deriv_sq_sub_sq {f : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ 2 f x) :
    deriv (deriv (fun t => t ^ 2 - f t ^ 2)) x =
      2 - 2 * (deriv f x) ^ 2 - 2 * f x * deriv (deriv f) x := by
  have hfDiff : ∀ᶠ t in 𝓝 x, DifferentiableAt ℝ f t :=
    (hf.eventually (by norm_num)).mono fun _ h => h.differentiableAt (by norm_num)
  have hfirst : deriv (fun t => t ^ 2 - f t ^ 2) =ᶠ[𝓝 x]
      fun t => 2 * t - 2 * f t * deriv f t := by
    filter_upwards [hfDiff] with t ht
    simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one, id_eq,
      Pi.sub_apply, Pi.pow_apply] using!
      (((hasDerivAt_id t).pow 2).sub (ht.hasDerivAt.pow 2)).deriv
  have hsecond : DifferentiableAt ℝ (deriv f) x :=
    (hf.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hd := ((hasDerivAt_id x).const_mul 2).sub
    (((hf.differentiableAt (by norm_num)).hasDerivAt.const_mul 2).mul hsecond.hasDerivAt)
  rw [hfirst.deriv_eq]
  convert! hd.deriv using 1
  ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable [RiemannianBundle (fun x : M => TangentSpace I x)]
  [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

private theorem unit_intrinsic_dist_le_abs
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (q : M) (u : TangentSpace I q) (hu : g.inner q u u = 1) (s t : ℝ) :
    (riemannianEDist I (intrinsicGeodesic (I := I) g hEnorm q u s)
      (intrinsicGeodesic (I := I) g hEnorm q u t)).toReal ≤ |t - s| := by
  have hbound : riemannianEDist I
      (intrinsicGeodesic (I := I) g hEnorm q u s)
      (intrinsicGeodesic (I := I) g hEnorm q u t) ≤ ENNReal.ofReal |t - s| := by
    rcases le_total s t with hst | hts
    · simpa only [hu, Real.sqrt_one, one_mul, abs_of_nonneg (sub_nonneg.mpr hst)] using
        intrinsicGeodesic_riemannianEDist_le (I := I) g hEnorm q u hst
    · rw [riemannianEDist_comm]
      simpa only [hu, Real.sqrt_one, one_mul,
        abs_of_nonpos (sub_nonpos.mpr hts), neg_sub] using
        intrinsicGeodesic_riemannianEDist_le (I := I) g hEnorm q u hts
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound
  rwa [ENNReal.toReal_ofReal (abs_nonneg _)] at h

theorem convexOn_sq_sub_sq_riemannianEDist_intrinsicGeodesic
    [ConnectedSpace M]
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (hsec : ∀ y : M, metricRm04At (I := I) g y ∈
      tensor04SectionalNonnegativeCone (I := I) (M := M))
    (p q : M) (u : TangentSpace I q) (hu : g.inner q u u = 1)
    {D : Set ℝ} (hD : Convex ℝ D) :
    ConvexOn ℝ D (fun t => t ^ 2 -
      (riemannianEDist I p (intrinsicGeodesic (I := I) g hEnorm q u t)).toReal ^ 2) := by
  let gamma : ℝ → M := intrinsicGeodesic (I := I) g hEnorm q u
  have hgamma : ContMDiff 𝓘(ℝ, ℝ) I ∞ gamma :=
    intrinsicGeodesic_contMDiff (I := I) g hEnorm q u
  have hgeo : Geometry.Riemannian.Geodesic.IsGeodesic (I := I) g gamma :=
    intrinsicGeodesic_isGeodesic (I := I) g hEnorm q u
  have hspeed (t : ℝ) : g.inner (gamma t)
      (curveVelocity (I := I) gamma t) (curveVelocity (I := I) gamma t) = 1 := by
    exact (intrinsicGeodesic_speedSq_eq (I := I) g hEnorm q u t).trans hu
  have hdistCont : Continuous (fun t => (riemannianEDist I p (gamma t)).toReal) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    apply (ENNReal.continuousAt_toReal (riemannianEDist_ne_top (I := I) p (gamma t))).comp
      (f := fun z : ℝ => riemannianEDist I p (gamma z))
    simpa only [Function.comp_def, riemannianEDist_comm] using
      ((continuous_riemannianEDist_to (I := I) p).comp hgamma.continuous).continuousAt
  apply convexOn_of_approx_lower_support
    (f := fun t => t ^ 2 - (riemannianEDist I p (gamma t)).toReal ^ 2) hD
    ((continuous_id.fun_pow 2).fun_sub (hdistCont.fun_pow 2)).continuousOn
  intro x _ epsilon hepsilon
  by_cases hpx : p = gamma x
  · refine ⟨fun t => 2 * x * t - x ^ 2, by fun_prop, ?_, ?_, ?_⟩
    · change 2 * x * x - x ^ 2 = x ^ 2 - (riemannianEDist I p (gamma x)).toReal ^ 2
      rw [hpx, riemannianEDist_self, ENNReal.toReal_zero]
      ring
    · apply Filter.Eventually.of_forall
      intro t
      have hle := unit_intrinsic_dist_le_abs (I := I) g hEnorm q u hu x t
      change (riemannianEDist I (gamma x) (gamma t)).toReal ≤ |t - x| at hle
      change 2 * x * t - x ^ 2 ≤ t ^ 2 - (riemannianEDist I p (gamma t)).toReal ^ 2
      rw [hpx]
      have hsq := mul_self_le_mul_self ENNReal.toReal_nonneg hle
      nlinarith [sq_abs (t - x)]
    · have hd : deriv (fun t : ℝ => 2 * x * t - x ^ 2) = fun _ => 2 * x := by
        funext t
        simpa only [mul_one] using!
          (((hasDerivAt_id t).const_mul (2 * x)).sub_const (x ^ 2)).deriv
      rw [hd, deriv_const]
      linarith
  · let delta : ℝ := min epsilon 1
    have hdelta : 0 < delta := lt_min hepsilon zero_lt_one
    have hdelta_one : delta ≤ 1 := min_le_right _ _
    have hdelta_epsilon : delta ≤ epsilon := min_le_left _ _
    have hdelta_two : 0 < 2 + delta := by linarith
    let s : ℝ := delta / (2 + delta)
    have hs : 0 < s := div_pos hdelta hdelta_two
    have hs_half : s ≤ 1 / 2 := by
      apply (div_le_iff₀ hdelta_two).2
      linarith
    have hs_one : s < 1 := lt_of_le_of_lt hs_half (by norm_num)
    let r : ℝ := (riemannianEDist I p (gamma x)).toReal
    have hfin := riemannianEDist_ne_top (I := I) p (gamma x)
    have hdist_ne : riemannianEDist I p (gamma x) ≠ 0 := by
      intro hzero
      exact hpx (riemannianEDist_eq_zero_imp_eq (I := I) p (gamma x) hzero)
    have hr : 0 < r := ENNReal.toReal_pos hdist_ne hfin
    obtain ⟨rho, U, hU, hxU, hrho, hvalue, hupper, _hgrad, hhess⟩ :=
      calabiDist_sharp_hess_support_on (I := I) g hEnorm hsec hpx hfin s hs hs_half
    let w : ℝ → ℝ := fun t => rho (gamma t)
    have hw : ContDiffAt ℝ 2 w x := by
      have h := ((hrho (gamma x) hxU).contMDiffAt (hU.mem_nhds hxU)).comp
        x hgamma.contMDiffAt
      exact (contMDiffAt_iff_contDiffAt.mp h).of_le
        (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))
    change w x = r at hvalue
    refine ⟨fun t => t ^ 2 - w t ^ 2, contDiffAt_id.pow 2 |>.sub (hw.pow 2), ?_, ?_, ?_⟩
    · change x ^ 2 - w x ^ 2 = x ^ 2 - r ^ 2
      rw [hvalue]
    · filter_upwards [hgamma.continuous.continuousAt.eventually hupper] with t ht
      have hsq := mul_self_le_mul_self ENNReal.toReal_nonneg ht
      change t ^ 2 - w t ^ 2 ≤ t ^ 2 - (riemannianEDist I p (gamma t)).toReal ^ 2
      dsimp only [w]
      nlinarith
    · have hfirst : deriv w x =
          g.inner (gamma x) (gradientFun (I := I) g rho (gamma x))
            (curveVelocity (I := I) gamma x) := by
        rw [inner_gradientFun]
        have hd := DifferentialGeometry.Analysis.Calculus.hasDerivAt_comp_mfderiv_along
          I rho gamma x
          (((hrho (gamma x) hxU).contMDiffAt (hU.mem_nhds hxU)).mdifferentiableAt (by simp))
          (hgamma.contMDiffAt.mdifferentiableAt (by simp))
        with_unfolding_all exact hd.deriv
      have hsecond : deriv (deriv w) x =
          hessFun (I := I) g rho (gamma x)
            (curveVelocity (I := I) gamma x) (curveVelocity (I := I) gamma x) := by
        exact deriv2_comp_geo_on (I := I) g hU hrho hgamma hgeo hxU
      have hbound := hhess (curveVelocity (I := I) gamma x)
      rw [hspeed x, ← hfirst, ← hsecond] at hbound
      change deriv (deriv w) x ≤ (1 - (deriv w x) ^ 2) / ((1 - s) * r) at hbound
      have hden_pos : 0 < (1 - s) * r := mul_pos (sub_pos.mpr hs_one) hr
      have hden : ((1 - s) * r) * (2 + delta) = 2 * r := by
        dsimp only [s]
        field_simp
        ring
      have hscaled : 2 * r * deriv (deriv w) x ≤
          (1 - (deriv w x) ^ 2) * (2 + delta) := by
        calc
          _ = (deriv (deriv w) x * ((1 - s) * r)) * (2 + delta) := by
            linear_combination -(deriv (deriv w) x) * hden
          _ ≤ _ := mul_le_mul_of_nonneg_right
            ((le_div_iff₀ hden_pos).1 hbound) hdelta_two.le
      rw [second_deriv_sq_sub_sq hw, hvalue]
      nlinarith [mul_nonneg hdelta.le (sq_nonneg (deriv w x))]

end DifferentialGeometry.Geometry.Comparison.Toponogov

end
end
-- ====== end DifferentialGeometry/Geometry/Comparison/Toponogov/SquaredDistanceConvexity.lean ======

-- ====== begin DifferentialGeometry/Geometry/Comparison/Toponogov/CompleteHinge.lean ======
section


set_option autoImplicit false

noncomputable section

open Bundle Filter Manifold Set
open scoped Topology ContDiff Manifold
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.HopfRinow
open DifferentialGeometry.Geometry.Riemannian.Variation

namespace DifferentialGeometry.Geometry.Comparison.Toponogov

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable [RiemannianBundle (fun x : M => TangentSpace I x)]
  [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] [ConnectedSpace M]

theorem complete_hinge_sq
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (hsec : ∀ y : M, metricRm04At (I := I) g y ∈
      tensor04SectionalNonnegativeCone (I := I) (M := M))
    (o : M) (u v : TangentSpace I o) (a b : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hu : g.inner o u u = 1) (hv : g.inner o v v = 1)
    (hmin : (riemannianEDist I o (intrinsicGeodesic (I := I) g hEnorm o u a)).toReal = a) :
    (riemannianEDist I (intrinsicGeodesic (I := I) g hEnorm o u a)
      (intrinsicGeodesic (I := I) g hEnorm o v b)).toReal ^ 2 ≤
      a ^ 2 + b ^ 2 - 2 * a * b * g.inner o u v := by
  let sigma : ℝ → M := intrinsicGeodesic (I := I) g hEnorm o u
  let tau : ℝ → M := intrinsicGeodesic (I := I) g hEnorm o v
  have hsigma : ContMDiff 𝓘(ℝ, ℝ) I ∞ sigma :=
    intrinsicGeodesic_contMDiff (I := I) g hEnorm o u
  have htau : ContMDiff 𝓘(ℝ, ℝ) I ∞ tau :=
    intrinsicGeodesic_contMDiff (I := I) g hEnorm o v
  have hsigma0 : sigma 0 = o := intrinsicGeodesic_zero (I := I) g hEnorm o u
  have htau0 : tau 0 = o := intrinsicGeodesic_zero (I := I) g hEnorm o v
  have hu0 : (curveVelocity (I := I) sigma 0 : E) = (u : E) :=
    intrinsicGeodesic_mfderiv_zero (I := I) g hEnorm o u
  have hv0 : (curveVelocity (I := I) tau 0 : E) = (v : E) :=
    intrinsicGeodesic_mfderiv_zero (I := I) g hEnorm o v
  have hspeed : g.inner (sigma a)
      (curveVelocity (I := I) sigma a) (curveVelocity (I := I) sigma a) = 1 :=
    (intrinsicGeodesic_speedSq_eq (I := I) g hEnorm o u a).trans hu
  let W : TangentSpace I (sigma a) := (-a) • curveVelocity (I := I) sigma a
  let rev : ℝ → M := intrinsicGeodesic (I := I) g hEnorm (sigma a) W
  have hrev : rev = fun t => sigma ((-a) * t + a) := by
    funext t
    calc
      rev t = intrinsicGeodesic (I := I) g hEnorm (sigma a)
          (curveVelocity (I := I) sigma a) ((-a) * t) :=
        intrinsicGeo_smul_apply (I := I) g hEnorm (sigma a)
          (curveVelocity (I := I) sigma a) (-a) t
      _ = _ := (congrFun (intrinsicGeodesic_continuation (I := I) g hEnorm o u a)
        ((-a) * t)).symm
  have htime : (-a) * 1 + a = 0 := by ring
  have hrev1 : rev 1 = o := by
    rw [hrev]
    change sigma ((-a) * 1 + a) = o
    rw [htime, hsigma0]
  have hWnorm : g.inner (sigma a) W W = a ^ 2 := by
    dsimp only [W]
    rw [gInner_smul_self (I := I) g (sigma a), hspeed, mul_one, neg_sq]
  have hWpos : 0 < g.inner (sigma a) W W := hWnorm.symm ▸ sq_pos_of_pos ha
  have hrevMin : Real.sqrt (g.inner (sigma a) W W) =
      (riemannianEDist I (sigma a) (rev 1)).toReal := by
    rw [hWnorm, Real.sqrt_sq_eq_abs, abs_of_pos ha, hrev1, riemannianEDist_comm]
    exact hmin.symm
  have hrevVel : (curveVelocity (I := I) rev 1 : E) = (-a) • (u : E) := by
    have h := curveVelocity_affine (I := I) sigma (-a) a 1
      (hsigma.contMDiffAt.mdifferentiableAt (by simp))
    rw [htime] at h
    change (curveVelocity (I := I) (fun t => sigma ((-a) * t + a)) 1 : E) =
      (-a) • (curveVelocity (I := I) sigma 0 : E) at h
    rw [hu0] at h
    rw [hrev]
    exact h
  have hsupp := smooth_distance_upper_support_of_minimizing_exp (I := I)
    g hEnorm (sigma a) W hWpos hrevMin
  change ∃ rho : M → ℝ, ContMDiffAt I 𝓘(ℝ, ℝ) ∞ rho (rev 1) ∧
    rho (rev 1) = Real.sqrt (g.inner (sigma a) W W) ∧
    (∀ᶠ y in 𝓝 (rev 1), (riemannianEDist I (sigma a) y).toReal ≤ rho y) ∧
    gradientFun (I := I) g rho (rev 1) =
      (Real.sqrt (g.inner (sigma a) W W))⁻¹ • curveVelocity (I := I) rev 1 at hsupp
  rw [hrev1, hWnorm, Real.sqrt_sq_eq_abs, abs_of_pos ha] at hsupp
  obtain ⟨rho, hrho, hvalue, hupper, hgradR⟩ := hsupp
  have hgrad : gradientFun (I := I) g rho o = -u := by
    change (gradientFun (I := I) g rho o : E) = _ at hgradR ⊢
    rw [hrevVel, smul_smul] at hgradR
    have hc : a⁻¹ * (-a) = -1 := by field_simp
    rw [hc, neg_one_smul] at hgradR
    exact hgradR
  let w : ℝ → ℝ := fun t => rho (tau t)
  have hw0 : w 0 = a := by
    dsimp only [w]
    rw [htau0, hvalue]
  have hw : HasDerivAt w (-g.inner o u v) 0 := by
    have hrho0 : MDifferentiableAt I 𝓘(ℝ, ℝ) rho (tau 0) := by
      rw [htau0]
      exact hrho.mdifferentiableAt (by simp)
    have hd := DifferentialGeometry.Analysis.Calculus.hasDerivAt_comp_mfderiv_along
      I rho tau 0 hrho0 (htau.contMDiffAt.mdifferentiableAt (by simp))
    refine hd.congr_deriv ?_
    change mvfderiv (I := I) rho (tau 0) (curveVelocity (I := I) tau 0) =
      -g.inner o u v
    rw [← inner_gradientFun (I := I) g rho (tau 0) (curveVelocity (I := I) tau 0)]
    rw [hv0, htau0, hgrad, map_neg, neg_apply]
  let psi : ℝ → ℝ := fun t => t ^ 2 - w t ^ 2
  let F : ℝ → ℝ := fun t => t ^ 2 - (riemannianEDist I (sigma a) (tau t)).toReal ^ 2
  have hF : ConvexOn ℝ (Icc 0 b) F :=
    convexOn_sq_sub_sq_riemannianEDist_intrinsicGeodesic (I := I)
      g hEnorm hsec (sigma a) o v hv (convex_Icc 0 b)
  have hF0 : F 0 = -a ^ 2 := by
    dsimp only [F]
    rw [htau0, riemannianEDist_comm, hmin]
    ring
  have hpsi0 : psi 0 = F 0 := by
    dsimp only [psi]
    rw [hw0, hF0]
    ring
  have hpsiD : HasDerivAt psi (2 * a * g.inner o u v) 0 := by
    convert! (((hasDerivAt_id (0 : ℝ)).pow 2).sub (hw.pow 2)) using 1
    simp only [id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one, hw0]
    ring
  have hupper0 : ∀ᶠ y in 𝓝 (tau 0),
      (riemannianEDist I (sigma a) y).toReal ≤ rho y := htau0.symm ▸ hupper
  have hbelow : ∀ᶠ t in 𝓝[>] (0 : ℝ), psi t ≤ F t := by
    filter_upwards [nhdsWithin_le_nhds (htau.continuous.continuousAt.eventually hupper0)]
      with t ht
    have hsq := mul_self_le_mul_self ENNReal.toReal_nonneg ht
    dsimp only [psi, F, w]
    nlinarith
  have hend := convex_endpoint_lower_support hb hF hpsiD.hasDerivWithinAt hpsi0 hbelow
  rw [hF0] at hend
  dsimp only [F] at hend
  change (riemannianEDist I (sigma a) (tau b)).toReal ^ 2 ≤ _
  nlinarith

theorem complete_equal_arm_norm
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (hsec : ∀ y : M, metricRm04At (I := I) g y ∈
      tensor04SectionalNonnegativeCone (I := I) (M := M))
    (o : M) (u v : TangentSpace I o) (a : ℝ)
    (ha : 0 < a) (hu : g.inner o u u = 1) (hv : g.inner o v v = 1)
    (hmin : (riemannianEDist I o (intrinsicGeodesic (I := I) g hEnorm o u a)).toReal = a) :
    (riemannianEDist I (intrinsicGeodesic (I := I) g hEnorm o u a)
      (intrinsicGeodesic (I := I) g hEnorm o v a)).toReal ≤
      a * Real.sqrt (g.inner o (u - v) (u - v)) := by
  have h := complete_hinge_sq (I := I) g hEnorm hsec o u v a a ha ha hu hv hmin
  have hsub : g.inner o (u - v) (u - v) = 2 - 2 * g.inner o u v := by
    rw [ContinuousLinearMap.map_sub₂, map_sub, map_sub, hu, hv, g.symm o v u]
    ring
  have hsquare : (a * Real.sqrt (g.inner o (u - v) (u - v))) ^ 2 =
      a ^ 2 + a ^ 2 - 2 * a * a * g.inner o u v := by
    rw [mul_pow, Real.sq_sqrt (gInner_self_nonneg (I := I) g o (u - v)), hsub]
    ring
  rw [← hsquare] at h
  have hnonneg : 0 ≤ a * Real.sqrt (g.inner o (u - v) (u - v)) :=
    mul_nonneg ha.le (Real.sqrt_nonneg _)
  exact (sq_le_sq₀ ENNReal.toReal_nonneg hnonneg).1 h

theorem complete_equal_arm_angle
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (hsec : ∀ y : M, metricRm04At (I := I) g y ∈
      tensor04SectionalNonnegativeCone (I := I) (M := M))
    (o : M) (u v : TangentSpace I o) (a : ℝ)
    (ha : 0 < a) (hu : g.inner o u u = 1) (hv : g.inner o v v = 1)
    (hmin : (riemannianEDist I o (intrinsicGeodesic (I := I) g hEnorm o u a)).toReal = a) :
    (riemannianEDist I (intrinsicGeodesic (I := I) g hEnorm o u a)
      (intrinsicGeodesic (I := I) g hEnorm o v a)).toReal ≤
      2 * a * Real.sin (Real.arccos (g.inner o u v) / 2) := by
  have hsub : g.inner o (u - v) (u - v) = 2 - 2 * g.inner o u v := by
    rw [ContinuousLinearMap.map_sub₂, map_sub, map_sub, hu, hv, g.symm o v u]
    ring
  have hadd : g.inner o (u + v) (u + v) = 2 + 2 * g.inner o u v := by
    rw [ContinuousLinearMap.map_add₂, map_add, map_add, hu, hv, g.symm o v u]
    ring
  have hc : g.inner o u v ∈ Icc (-1) 1 := by
    have hplus := gInner_self_nonneg (I := I) g o (u + v)
    have hminus := gInner_self_nonneg (I := I) g o (u - v)
    rw [hadd] at hplus
    rw [hsub] at hminus
    constructor <;> linarith
  let theta : ℝ := Real.arccos (g.inner o u v)
  have htheta0 : 0 ≤ theta := Real.arccos_nonneg _
  have htheta_pi : theta ≤ Real.pi := Real.arccos_le_pi _
  have hsin : 0 ≤ Real.sin (theta / 2) := Real.sin_nonneg_of_mem_Icc
    ⟨div_nonneg htheta0 (by norm_num), by linarith [Real.pi_pos]⟩
  have hcos : Real.cos theta = g.inner o u v := Real.cos_arccos hc.1 hc.2
  have hdouble := Real.cos_two_mul (theta / 2)
  have htime : 2 * (theta / 2) = theta := by ring
  rw [htime] at hdouble
  have hnorm : g.inner o (u - v) (u - v) = (2 * Real.sin (theta / 2)) ^ 2 := by
    rw [hsub]
    nlinarith [Real.sin_sq_add_cos_sq (theta / 2)]
  have h := complete_equal_arm_norm (I := I) g hEnorm hsec o u v a ha hu hv hmin
  rw [hnorm, Real.sqrt_sq (mul_nonneg (by norm_num) hsin)] at h
  change (riemannianEDist I (intrinsicGeodesic (I := I) g hEnorm o u a)
    (intrinsicGeodesic (I := I) g hEnorm o v a)).toReal ≤ 2 * a * Real.sin (theta / 2)
  nlinarith only [h]

end DifferentialGeometry.Geometry.Comparison.Toponogov

end
end
-- ====== end DifferentialGeometry/Geometry/Comparison/Toponogov/CompleteHinge.lean ======
