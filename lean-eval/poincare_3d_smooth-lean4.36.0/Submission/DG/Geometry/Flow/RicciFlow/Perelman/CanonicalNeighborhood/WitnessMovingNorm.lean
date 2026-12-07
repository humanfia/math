-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Flow/RicciFlow/Estimates/Shi/LaplacianBoundScaling.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/WitnessNormContinuity.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/WitnessNormalizedNormConvergence.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/WitnessMovingNorm.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Basic.Real.Pointwise
import Submission.DG.Geometry.Flow.RicciFlow.Estimates.Shi.LocalAllOrdersScaled
import Submission.DG.Geometry.Operator.HessianAlgebra
import Submission.DG.Geometry.Operator.Scaling
import Submission.DG.Geometry.Operator.Hessian.Trace.Realization
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.TensorNormChartConvergence
import Submission.DG.Geometry.Metric.Convergence.CovariantDerivative.Norm.ChartConvergence
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.ClosedWindowTimeJets
import Submission.DG.Geometry.Compactness.CheegerGromov.Gluing.AtomWeights.Convergence

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Estimates/Shi/LaplacianBoundScaling.lean ======
section


open DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Geometry.Operator

open Bundle
open scoped _root_.Manifold ContDiff Matrix

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [FiniteDimensional Real E] in
private theorem metric_inner_smul_self
    (g : SmoothRiemannianMetric I M) (c : Real) {x : M} (v : TangentSpace I x) :
    g.inner x (c • v) (c • v) = c ^ 2 * g.inner x v v := by
  have h1 : ∀ w : TangentSpace I x, g.inner x (c • v) w = c * g.inner x v w := by
    intro w
    rw [(g.inner x).map_smul c v, smul_apply, smul_eq_mul]
  rw [h1 (c • v), g.symm x v (c • v), h1 v]
  ring

theorem inner_gradientFun_self_scaleMetric_const_smul
    (c : Real) (hc : 0 < c) (g : SmoothRiemannianMetric I M) (a : Real)
    {f : M → Real} {x : M}
    (hf : MDifferentiableAt I 𝓘(Real, Real) f x) :
    (scaleMetric (I := I) c hc g).inner x
        (gradientFun (I := I) (scaleMetric (I := I) c hc g) (a • f) x)
        (gradientFun (I := I) (scaleMetric (I := I) c hc g) (a • f) x) =
      a ^ 2 / c *
        g.inner x (gradientFun (I := I) g f x) (gradientFun (I := I) g f x) := by
  have hcne : c ≠ 0 := ne_of_gt hc
  rw [gradientFun_scale (I := I) c hc g (a • f) x,
    gradientFun_const_smul (I := I) g a hf, smul_smul, scaleMetric_inner,
    metric_inner_smul_self (I := I) g (c⁻¹ * a) _]
  field_simp

variable [VectorBundle Real E (TangentSpace I : M -> Type _)]

theorem laplacian_const_smul_of_contMDiffOn
    (cov : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (g : SmoothRiemannianMetric I M) (a : Real)
    {f : M → Real} {U : Set M} {x : M}
    (hU : IsOpen U) (hx : x ∈ U) (hf : ContMDiffOn I 𝓘(Real, Real) ∞ f U) :
    laplacian (I := I) cov g (a • f) x = a * laplacian (I := I) cov g f x := by
  refine laplacian_smul_at (I := I) cov g a ?_ (gradientFun_mdiffOn (I := I) g hU hf hx)
  filter_upwards [hU.mem_nhds hx] with y hy
  exact ((hf y hy).contMDiffAt (hU.mem_nhds hy)).mdifferentiableAt (by simp)

theorem laplacian_scaleMetric_of_contMDiffOn
    (c : Real) (hc : 0 < c)
    (cov : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (g : SmoothRiemannianMetric I M)
    {f : M → Real} {U : Set M} {x : M}
    (hU : IsOpen U) (hx : x ∈ U) (hf : ContMDiffOn I 𝓘(Real, Real) ∞ f U) :
    laplacian (I := I) cov (scaleMetric (I := I) c hc g) f x =
      c⁻¹ * laplacian (I := I) cov g f x :=
  laplacian_scaleMetric (I := I) c hc cov g (gradientFun_mdiffOn (I := I) g hU hf hx)

theorem laplacian_scaleMetric_const_smul_of_contMDiffOn
    (c : Real) (hc : 0 < c)
    (cov : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (g : SmoothRiemannianMetric I M) (a : Real)
    {f : M → Real} {U : Set M} {x : M}
    (hU : IsOpen U) (hx : x ∈ U) (hf : ContMDiffOn I 𝓘(Real, Real) ∞ f U) :
    laplacian (I := I) cov (scaleMetric (I := I) c hc g) (a • f) x =
      a / c * laplacian (I := I) cov g f x := by
  rw [laplacian_const_smul_of_contMDiffOn (I := I) cov
      (scaleMetric (I := I) c hc g) a hU hx hf,
    laplacian_scaleMetric_of_contMDiffOn (I := I) c hc cov g hU hx hf]
  ring

end DifferentialGeometry.Geometry.Operator

namespace DifferentialGeometry.PDE.RicciFlow

open Bundle Filter Set
open scoped _root_.Manifold ContDiff BigOperators Bundle _root_.Topology Pointwise



theorem sSup_image_const_mul {c : Real} (hc : 0 ≤ c) (A : Set Real) :
    sSup ((fun a : Real => c * a) '' A) = c * sSup A := by
  have himg : (fun a : Real => c * a) '' A = c • A := by
    simp only [← Set.image_smul, smul_eq_mul]
  rw [himg, Real.sSup_smul_of_nonneg hc A, smul_eq_mul]

section SupWeight

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable [FiniteDimensional Real E] [NeZero (Module.finrank Real E)] [CompleteSpace E]
variable [I.Boundaryless]
variable [IsManifold I 1 M] [IsManifold I 2 M] [IsManifold I ∞ M]
variable [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M]
variable [VectorBundle Real E (TangentSpace I : M -> Type _)]

omit [NeZero (Module.finrank Real E)] [I.Boundaryless] [SigmaCompactSpace M]
    [BoundarylessManifold I M]
    [VectorBundle Real E (TangentSpace I : M -> Type _)] in
theorem nablaRmSupWeight_curvatureScaleSolution
    {alpha omega : Real} {halphaomega : alpha < omega}
    (S : SolutionOn (I := I) (M := M)
      (DifferentialGeometry.Geometry.Curvature.RealTimeInterval.closedOpen alpha omega
        halphaomega))
    {K : Real} (hK : 0 < K)
    (h0 : (0 : Real) ∈
      (DifferentialGeometry.Geometry.Curvature.RealTimeInterval.closedOpen alpha omega
        halphaomega).carrier) (t : Real) (x : M) :
    nablaRmSupWeight (I := I) (curvatureScaleSolution (I := I) S hK h0) (K * t) x =
      nablaRmSupWeight (I := I) S t x / Real.sqrt K := by
  have hKne : K ≠ 0 := ne_of_gt hK
  have hsk : 0 < Real.sqrt K := Real.sqrt_pos.mpr hK
  have hskne : Real.sqrt K ≠ 0 := ne_of_gt hsk
  have hskmul : Real.sqrt K * Real.sqrt K = K := Real.mul_self_sqrt hK.le
  have hIcc : Set.Icc (0 : Real) (K * t) = (fun u : Real => K * u) '' Set.Icc 0 t := by
    ext s
    constructor
    · intro hs
      exact ⟨s / K, ⟨div_nonneg hs.1 hK.le,
        (div_le_iff₀ hK).mpr (by nlinarith [hs.2])⟩, by field_simp⟩
    · rintro ⟨u, hu, rfl⟩
      exact ⟨mul_nonneg hK.le hu.1, mul_le_mul_of_nonneg_left hu.2 hK.le⟩
  have hfun :
      (fun s : Real =>
          Real.sqrt (s * nablaKRm04NormSqIntrinsic (I := I)
            (curvatureScaleSolution (I := I) S hK h0) 1 s x)) ∘
          (fun u : Real => K * u) =
        (fun b : Real => K⁻¹ * b) ∘
          (fun u : Real =>
            Real.sqrt (u * nablaKRm04NormSqIntrinsic (I := I) S 1 u x)) := by
    funext u
    simp only [Function.comp_apply]
    rw [nablaKRm04NormSqIntrinsic_curvatureScaleSolution (I := I) S hK h0 1 (K * u) x,
      mul_div_cancel_left₀ u hKne]
    have hcancel : K * (K⁻¹ : Real) ^ (2 + 1) = (K⁻¹ : Real) ^ 2 := by
      have h1 : (K⁻¹ : Real) ^ (2 + 1) = K⁻¹ * (K⁻¹ : Real) ^ 2 := by ring
      rw [h1, ← mul_assoc, mul_inv_cancel₀ hKne, one_mul]
    have hexp : K * u *
          ((K⁻¹) ^ (2 + 1) * nablaKRm04NormSqIntrinsic (I := I) S 1 u x) =
        (K⁻¹) ^ 2 * (u * nablaKRm04NormSqIntrinsic (I := I) S 1 u x) := by
      calc K * u * ((K⁻¹) ^ (2 + 1) * nablaKRm04NormSqIntrinsic (I := I) S 1 u x)
          = K * (K⁻¹ : Real) ^ (2 + 1) *
              (u * nablaKRm04NormSqIntrinsic (I := I) S 1 u x) := by ring
        _ = (K⁻¹) ^ 2 * (u * nablaKRm04NormSqIntrinsic (I := I) S 1 u x) := by
            rw [hcancel]
    rw [hexp, Real.sqrt_mul (by positivity),
      Real.sqrt_sq (le_of_lt (inv_pos.mpr hK))]
  have hset :
      (fun s : Real =>
          Real.sqrt (s * nablaKRm04NormSqIntrinsic (I := I)
            (curvatureScaleSolution (I := I) S hK h0) 1 s x)) '' Set.Icc 0 (K * t) =
        (fun b : Real => K⁻¹ * b) ''
          ((fun u : Real =>
            Real.sqrt (u * nablaKRm04NormSqIntrinsic (I := I) S 1 u x)) ''
            Set.Icc 0 t) := by
    rw [hIcc, ← Set.image_comp, hfun, Set.image_comp]
  have hdefL : nablaRmSupWeight (I := I)
        (curvatureScaleSolution (I := I) S hK h0) (K * t) x =
      2 * Real.sqrt (K * t) *
        sSup ((fun s : Real =>
          Real.sqrt (s * nablaKRm04NormSqIntrinsic (I := I)
            (curvatureScaleSolution (I := I) S hK h0) 1 s x)) ''
          Set.Icc 0 (K * t)) := rfl
  have hdefR : nablaRmSupWeight (I := I) S t x =
      2 * Real.sqrt t *
        sSup ((fun u : Real =>
          Real.sqrt (u * nablaKRm04NormSqIntrinsic (I := I) S 1 u x)) ''
          Set.Icc 0 t) := rfl
  have hinv : K⁻¹ = (Real.sqrt K)⁻¹ * (Real.sqrt K)⁻¹ := by
    rw [← mul_inv, hskmul]
  rw [hdefL, hdefR, hset,
    sSup_image_const_mul (le_of_lt (inv_pos.mpr hK)), Real.sqrt_mul hK.le t, hinv]
  field_simp

end SupWeight



section LaplacianBound

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable [FiniteDimensional Real E] [NeZero (Module.finrank Real E)] [CompleteSpace E]
variable [I.Boundaryless]
variable [IsManifold I 1 M] [IsManifold I 2 M] [IsManifold I ∞ M]
variable [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M]
variable [VectorBundle Real E (TangentSpace I : M -> Type _)]

omit [NeZero (Module.finrank Real E)] [I.Boundaryless] [SigmaCompactSpace M]
    [BoundarylessManifold I M] in
theorem initialDistanceFlowLaplacianBound_curvatureScaleSolution
    {alpha omega : Real} {halphaomega : alpha < omega}
    (S : SolutionOn (I := I) (M := M)
      (DifferentialGeometry.Geometry.Curvature.RealTimeInterval.closedOpen alpha omega
        halphaomega))
    {K : Real} (hK : 0 < K)
    (h0 : (0 : Real) ∈
      (DifferentialGeometry.Geometry.Curvature.RealTimeInterval.closedOpen alpha omega
        halphaomega).carrier)
    {T r₁ Ksec Clap Cconn : Real} {B : Set M} (p : M)
    (hlap : InitialDistanceFlowLaplacianBound (I := I) S T p B r₁ Ksec Clap Cconn
      (nablaRmSupWeight (I := I) S)) :
    InitialDistanceFlowLaplacianBound (I := I)
      (curvatureScaleSolution (I := I) S hK h0) (K * T) p B (Real.sqrt K * r₁)
      (Ksec / K) (Clap / Real.sqrt K) Cconn
      (nablaRmSupWeight (I := I) (curvatureScaleSolution (I := I) S hK h0)) := by
  intro t' ht' x hxB rho' U hU hxU hrho'On hr₁rho' hvalue' hupper' hgrad' hhess'
  have hKne : K ≠ 0 := ne_of_gt hK
  set sk : Real := Real.sqrt K with hskdef
  have hsk : 0 < sk := Real.sqrt_pos.mpr hK
  have hskne : sk ≠ 0 := ne_of_gt hsk
  have hskmul : sk * sk = K := Real.mul_self_sqrt hK.le
  have hskinv : (0 : Real) < sk⁻¹ := inv_pos.mpr hsk
  set t : Real := t' / K with htdef
  have hKt : K * t = t' := by
    rw [htdef]
    field_simp
  have ht : t ∈ Set.Ioc (0 : Real) T := by
    refine ⟨div_pos ht'.1 hK, ?_⟩
    rw [htdef, div_le_iff₀ hK]
    nlinarith [ht'.2]
  set rho : M → Real := fun y => sk⁻¹ * rho' y with hrhodef
  have hrho'_eq : rho' = sk • rho := by
    funext y
    simp only [hrhodef, Pi.smul_apply, smul_eq_mul]
    field_simp
  have hmet0 : (curvatureScaleSolution (I := I) S hK h0).base.metric 0 =
      scaleMetric (I := I) K hK (S.base.metric 0) :=
    curvatureScaleSolution_metric_zero (I := I) S hK h0
  have hpt : parabolicTime 0 K t' = t := by
    unfold parabolicTime
    rw [htdef]
    ring
  have hmett : (curvatureScaleSolution (I := I) S hK h0).base.metric t' =
      scaleMetric (I := I) K hK (S.base.metric t) := by
    rw [curvatureScaleSolution_metric (I := I) S hK h0 t', hpt]
  have hdist : ∀ y : M,
      (riemannianEDistOf (I := I)
          ((curvatureScaleSolution (I := I) S hK h0).base.metric 0) p y).toReal =
        sk * (riemannianEDistOf (I := I) (S.base.metric 0) p y).toReal := by
    intro y
    rw [hmet0, edistOf_scale (I := I) K hK (S.base.metric 0) p y,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.sqrt_nonneg K)]
  have hxnhds : U ∈ nhds x := hU.mem_nhds hxU
  have hrhoOn : ContMDiffOn I 𝓘(Real, Real) ∞ rho U := by
    rw [hrhodef]
    exact contMDiffOn_const.mul hrho'On
  have hrhoDiff : MDifferentiableAt I 𝓘(Real, Real) rho x :=
    ((hrhoOn x hxU).contMDiffAt hxnhds).mdifferentiableAt (by simp)
  have hvalue : rho x = (riemannianEDistOf (I := I) (S.base.metric 0) p x).toReal := by
    simp only [hrhodef]
    rw [hvalue', hdist x]
    field_simp
  have hr₁rho : r₁ ≤ rho x := by
    simp only [hrhodef]
    calc r₁ = sk⁻¹ * (sk * r₁) := by field_simp
      _ ≤ sk⁻¹ * rho' x := mul_le_mul_of_nonneg_left hr₁rho' hskinv.le
  have hupper : ∀ᶠ y in nhds x,
      (riemannianEDistOf (I := I) (S.base.metric 0) p y).toReal ≤ rho y := by
    filter_upwards [hupper'] with y hy
    rw [hdist y] at hy
    simp only [hrhodef]
    calc (riemannianEDistOf (I := I) (S.base.metric 0) p y).toReal
        = sk⁻¹ * (sk * (riemannianEDistOf (I := I) (S.base.metric 0) p y).toReal) := by
          field_simp
      _ ≤ sk⁻¹ * rho' y := mul_le_mul_of_nonneg_left hy hskinv.le
  have hgradEq : (S.base.metric 0).inner x
      (gradientFun (I := I) (S.base.metric 0) rho x)
      (gradientFun (I := I) (S.base.metric 0) rho x) = 1 := by
    rw [hmet0, hrho'_eq, inner_gradientFun_self_scaleMetric_const_smul (I := I) K hK
      (S.base.metric 0) sk hrhoDiff] at hgrad'
    have hsq : sk ^ 2 / K = 1 := by
      rw [sq, hskmul, div_self hKne]
    rw [hsq, one_mul] at hgrad'
    exact hgrad'
  have hhess : ∀ Y : TangentSpace I x,
      hessFun (I := I) (S.base.metric 0) rho x Y Y ≤
        (2 / rho x + Real.sqrt (-Ksec)) * (S.base.metric 0).inner x Y Y := by
    intro Y
    have h := hhess' Y
    rw [hmet0, hrho'_eq, hessFun_scaleMetric (I := I) K hK (S.base.metric 0),
      hessFun_smul (I := I) (S.base.metric 0) sk rho] at h
    have hsqrtdiv : Real.sqrt (-(Ksec / K)) = Real.sqrt (-Ksec) / sk := by
      rw [← neg_div, Real.sqrt_div' (-Ksec) hK.le]
    have hlhs : (sk • hessFun (I := I) (S.base.metric 0) rho) x Y Y =
        sk * hessFun (I := I) (S.base.metric 0) rho x Y Y := by
      simp [Pi.smul_apply, LinearMap.smul_apply, smul_eq_mul]
    have hrhs : (2 / (sk • rho) x + Real.sqrt (-(Ksec / K))) *
          (scaleMetric (I := I) K hK (S.base.metric 0)).inner x Y Y =
        sk * ((2 / rho x + Real.sqrt (-Ksec)) * (S.base.metric 0).inner x Y Y) := by
      simp only [Pi.smul_apply, smul_eq_mul, scaleMetric_inner, hsqrtdiv]
      rw [div_mul_eq_div_div_swap, ← hskmul]
      field_simp
    rw [hlhs, hrhs] at h
    exact le_of_mul_le_mul_left h hsk
  have hconc := hlap t ht x hxB rho U hU hxU hrhoOn hr₁rho hvalue hupper hgradEq hhess
  have hconn : (flowG (I := I) (curvatureScaleSolution (I := I) S hK h0)).connection t' =
      (flowG (I := I) S).connection t := by
    have h1 : (flowG (I := I) (curvatureScaleSolution (I := I) S hK h0)).connection t' =
        leviCivitaConnectionOfMetric (I := I)
          ((curvatureScaleSolution (I := I) S hK h0).base.metric t') := rfl
    have h2 : (flowG (I := I) S).connection t =
        leviCivitaConnectionOfMetric (I := I) (S.base.metric t) := rfl
    rw [h1, h2, hmett, lcConn_scaleMetric]
  have hlapEq : laplacianAt (I := I)
        (flowG (I := I) (curvatureScaleSolution (I := I) S hK h0)) t' rho' x =
      sk⁻¹ * laplacianAt (I := I) (flowG (I := I) S) t rho x := by
    have hLdef : laplacianAt (I := I)
          (flowG (I := I) (curvatureScaleSolution (I := I) S hK h0)) t' rho' x =
        laplacian (I := I)
          ((flowG (I := I) (curvatureScaleSolution (I := I) S hK h0)).connection t')
          ((curvatureScaleSolution (I := I) S hK h0).base.metric t') rho' x := rfl
    have hRdef : laplacianAt (I := I) (flowG (I := I) S) t rho x =
        laplacian (I := I) ((flowG (I := I) S).connection t) (S.base.metric t) rho x :=
      rfl
    rw [hLdef, hRdef, hconn, hmett, hrho'_eq,
      laplacian_scaleMetric_const_smul_of_contMDiffOn (I := I) K hK
        ((flowG (I := I) S).connection t) (S.base.metric t) sk hU hxU hrhoOn,
      ← hskmul]
    field_simp
  have hwEq : nablaRmSupWeight (I := I)
        (curvatureScaleSolution (I := I) S hK h0) t' x =
      nablaRmSupWeight (I := I) S t x / sk := by
    rw [← hKt]
    exact nablaRmSupWeight_curvatureScaleSolution (I := I) S hK h0 t x
  rw [hlapEq, hwEq]
  calc sk⁻¹ * laplacianAt (I := I) (flowG (I := I) S) t rho x
      ≤ sk⁻¹ * (Clap + Cconn * nablaRmSupWeight (I := I) S t x) :=
        mul_le_mul_of_nonneg_left hconc hskinv.le
    _ = Clap / sk + Cconn * (nablaRmSupWeight (I := I) S t x / sk) := by
        field_simp

end LaplacianBound



section Corollary

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable [FiniteDimensional Real E] [NeZero (Module.finrank Real E)] [CompleteSpace E]
variable [I.Boundaryless]
variable [IsManifold I 1 M] [IsManifold I 2 M] [IsManifold I ∞ M]
variable [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M]
variable [VectorBundle Real E (TangentSpace I : M -> Type _)]

theorem shi_local_all_orders_curvature_scale_of_flowLaplacianInput
    {alpha omega : Real} {halphaomega : alpha < omega}
    (S : SolutionOn (I := I) (M := M)
      (DifferentialGeometry.Geometry.Curvature.RealTimeInterval.closedOpen alpha omega
        halphaomega))
    (hS : IsSolutionOn (I := I) S)
    {T K R Ksec Clap Cconn : Real} (p : M)
    (halpha : alpha < 0) (hK : 0 < K) (hT : 0 < T) (hTomega : T < omega) (hR : 0 < R)
    (h0 : (0 : Real) ∈
      (DifferentialGeometry.Geometry.Curvature.RealTimeInterval.closedOpen alpha omega
        halphaomega).carrier)
    (hball : IsCompact {y : M |
      riemannianEDistOf (I := I) (S.base.metric 0) p y ≤
        ENNReal.ofReal (R / Real.sqrt K)})
    (hKsec : Ksec ≤ 0)
    (hsec : ∀ y : M,
      riemannianEDistOf (I := I) (S.base.metric 0) p y ≤
          ENNReal.ofReal (R / Real.sqrt K) →
        Geometry.Riemannian.SectionalBoundedBelowAt (I := I) (S.base.metric 0) y Ksec)
    (hu : ∀ s ∈ Set.Icc (0 : Real) T, ∀ y : M,
      riemannianEDistOf (I := I) (S.base.metric 0) p y ≤
          ENNReal.ofReal (R / Real.sqrt K) →
        nablaKRm04NormSqIntrinsic (I := I) S 0 s y ≤ K ^ 2)
    (hClap : 0 ≤ Clap) (hCconn : 0 ≤ Cconn)
    (hlap : ∀ r ∈ Set.Ioc (R / (2 * Real.sqrt K)) (R / Real.sqrt K),
      InitialDistanceFlowLaplacianBound (I := I) S T p
        {y : M | riemannianEDistOf (I := I) (S.base.metric 0) p y ≤
          ENNReal.ofReal (R / Real.sqrt K)}
        r Ksec Clap Cconn (nablaRmSupWeight (I := I) S)) :
    ∀ m : ℕ, ∃ C : Real, 0 ≤ C ∧
      ∀ t ∈ Set.Ioc (0 : Real) T, ∀ x : M,
        riemannianEDistOf (I := I) (S.base.metric 0) p x ≤
            ENNReal.ofReal (R / (2 * Real.sqrt K)) →
          Real.sqrt (t ^ m * nablaKRm04NormSqIntrinsic (I := I) S m t x) ≤ C * K ∧
            Real.sqrt (nablaKRm04NormSqIntrinsic (I := I) S m t x) ≤
              C * K / Real.sqrt t ^ m := by
  have hsk : 0 < Real.sqrt K := Real.sqrt_pos.mpr hK
  have hskne : Real.sqrt K ≠ 0 := ne_of_gt hsk
  have hradius : Real.sqrt K * (R / Real.sqrt K) = R := by
    field_simp
  have hballEq : {y : M |
      riemannianEDistOf (I := I)
        ((curvatureScaleSolution (I := I) S hK h0).base.metric 0) p y ≤
          ENNReal.ofReal R} =
      {y : M | riemannianEDistOf (I := I) (S.base.metric 0) p y ≤
        ENNReal.ofReal (R / Real.sqrt K)} := by
    have h := closedBall_scaleMetric_eq (I := I) (S.base.metric 0) K hK p
      (R / Real.sqrt K)
    rw [hradius] at h
    rw [curvatureScaleSolution_metric_zero (I := I) S hK h0]
    exact h
  refine shi_local_all_orders_curvature_scale_of_laplacianInput (I := I) S hS
    (Clap := Clap / Real.sqrt K) p halpha hK hT hTomega hR h0 hball hKsec hsec hu
    (div_nonneg hClap hsk.le) hCconn ?_
  intro r hr
  have hrmem : r / Real.sqrt K ∈
      Set.Ioc (R / (2 * Real.sqrt K)) (R / Real.sqrt K) := by
    refine ⟨?_, ?_⟩
    · rw [div_mul_eq_div_div]
      have h := mul_lt_mul_of_pos_right hr.1 (inv_pos.mpr hsk)
      simpa [div_eq_mul_inv] using h
    · have h := mul_le_mul_of_nonneg_right hr.2 (inv_pos.mpr hsk).le
      simpa [div_eq_mul_inv] using h
  have hbase := initialDistanceFlowLaplacianBound_curvatureScaleSolution (I := I) S hK h0
    p (hlap (r / Real.sqrt K) hrmem)
  have hEq : Real.sqrt K * (r / Real.sqrt K) = r := by
    field_simp
  rw [hEq] at hbase
  rw [hballEq]
  exact hbase

end Corollary

end DifferentialGeometry.PDE.RicciFlow

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Estimates/Shi/LaplacianBoundScaling.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/WitnessNormContinuity.lean ======
section


namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

export DifferentialGeometry.CheegerGromovCompactness
  (tensor_norm_tendsto_of_smooth_chart_convergence
    tensor02_covariant_norm_tendsto_of_smooth_chart_convergence)

end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/WitnessNormContinuity.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/WitnessNormalizedNormConvergence.lean ======
section



set_option autoImplicit false
noncomputable section
open Bundle Filter Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure

section Calculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem mapCInf_sub_on_open {V : Set E} (hV : IsOpen V)
    {f g : ℕ → E → ℝ} {f₀ g₀ : E → ℝ}
    (hf : MapCInfConvergenceOnCompacts V f f₀) (hg : MapCInfConvergenceOnCompacts V g g₀)
    (hfc : ∀ n, ContDiffOn ℝ ∞ (f n) V) (hf₀c : ContDiffOn ℝ ∞ f₀ V)
    (hgc : ∀ n, ContDiffOn ℝ ∞ (g n) V) (hg₀c : ContDiffOn ℝ ∞ g₀ V) :
    MapCInfConvergenceOnCompacts V (fun n y => f n y - g n y) (fun y => f₀ y - g₀ y) := by
  have hp := mapCInfConvergence_prodMk hV hf hg hfc hf₀c hgc hg₀c
  have hsubc : ContDiffOn ℝ ∞ (fun z : ℝ × ℝ => z.1 - z.2) Set.univ :=
    contDiffOn_fst.sub contDiffOn_snd
  have hcomp := MapCInfConvergenceOnCompacts.comp hV isOpen_univ hp
    (mapCInfConvergence_const (U := (Set.univ : Set (ℝ × ℝ))) (fun z : ℝ × ℝ => z.1 - z.2))
    (fun n => (hfc n).prodMk (hgc n)) (hf₀c.prodMk hg₀c)
    (fun _ => hsubc) hsubc
    (mapsTo_univ _ _) (fun _ => mapsTo_univ _ _)
  exact hcomp

end Calculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

private local instance normalizedNormC1 : IsManifold I 1 M :=
  IsManifold.of_le (n := ∞) (by decide)


theorem weighted_error_covariant_norm_tendsto
    (g : ℝ → SmoothRiemannianMetric I M)
    (A B : ℝ → Tensor0SField (I := I) (M := M) (n := ∞) 2) (p : M)
    {V : Set E} (hV : IsOpen V) (hVt : V ⊆ (extChartAt I p).target)
    {J L : Set ℝ}
    (hgram : ∀ i j : Fin (Module.finrank ℝ E), ContDiffOn ℝ ∞
      (fun z : ℝ × E => chartGramOnE (I := I) (g z.1) p i j z.2) (L ×ˢ V))
    (hA : ∀ slots : Fin 2 → Fin (Module.finrank ℝ E), ContDiffOn ℝ ∞
      (fun z : ℝ × E => A z.1 ((extChartAt I p).symm z.2)
        (fun j => chartBasisVecFiber (I := I) p (slots j) ((extChartAt I p).symm z.2))) (J ×ˢ V))
    (hB : ∀ slots : Fin 2 → Fin (Module.finrank ℝ E), ContDiffOn ℝ ∞
      (fun z : ℝ × E => B z.1 ((extChartAt I p).symm z.2)
        (fun j => chartBasisVecFiber (I := I) p (slots j) ((extChartAt I p).symm z.2))) (L ×ˢ V))
    (tau upsilon : ℕ → ℝ) (htau : ∀ n, tau n ∈ J) (hupsilon : ∀ n, upsilon n ∈ L)
    {t u : ℝ} (ht : t ∈ J) (hu : u ∈ L)
    (htlim : Tendsto tau atTop (𝓝 t)) (hulim : Tendsto upsilon atTop (𝓝 u))
    (c alpha beta : ℕ → ℝ) (hc : ∀ n, 0 < c n)
    {c₀ alpha₀ beta₀ : ℝ} (hc₀ : 0 < c₀)
    (hclim : Tendsto c atTop (𝓝 c₀))
    (halim : Tendsto alpha atTop (𝓝 alpha₀)) (hblim : Tendsto beta atTop (𝓝 beta₀))
    {K : Set E} (hK : IsCompact K) (hKV : K ⊆ V)
    (z : ℕ → E) (hzK : ∀ n, z n ∈ K) {z₀ : E} (hz₀ : z₀ ∈ K)
    (hz : Tendsto z atTop (𝓝 z₀)) (a : ℕ) :
    Tendsto (fun n => tensor02CovDerivNormWith (I := I) a
      (alpha n • A (tau n) - beta n • B (upsilon n))
      (scaleMetric (c n) (hc n) (g (upsilon n)))
      (scaleMetric (c n) (hc n) (g (upsilon n))) ((extChartAt I p).symm (z n)))
      atTop (𝓝 (tensor02CovDerivNormWith (I := I) a
        (alpha₀ • A t - beta₀ • B u)
        (scaleMetric c₀ hc₀ (g u)) (scaleMetric c₀ hc₀ (g u)) ((extChartAt I p).symm z₀))) := by
  apply tensor02_covariant_norm_tendsto_of_smooth_chart_convergence
    (fun n => scaleMetric (c n) (hc n) (g (upsilon n))) (scaleMetric c₀ hc₀ (g u))
    (fun n => alpha n • A (tau n) - beta n • B (upsilon n))
    (alpha₀ • A t - beta₀ • B u) p hV hVt ?_ ?_ hK hKV z hzK hz₀ hz a
  · intro i j
    convert mapCInfConvergenceOnCompacts_smul_of_tendsto_parameter
      (G := fun s y => chartGramOnE (I := I) (g s) p i j y)
      hV (hgram i j) upsilon hupsilon hu hulim c hclim using 1
    · funext n y
      simp [chartGramOnE,
        DifferentialGeometry.Tensor.Coordinates.chartGramMatrix_apply, scaleMetric_inner]
    · funext y
      simp [chartGramOnE,
        DifferentialGeometry.Tensor.Coordinates.chartGramMatrix_apply, scaleMetric_inner]
  · intro slots
    let f (s : ℝ) (y : E) := A s ((extChartAt I p).symm y)
      (fun j => chartBasisVecFiber (I := I) p (slots j) ((extChartAt I p).symm y))
    let k (s : ℝ) (y : E) := B s ((extChartAt I p).symm y)
      (fun j => chartBasisVecFiber (I := I) p (slots j) ((extChartAt I p).symm y))
    have hfc (s : ℝ) (hs : s ∈ J) : ContDiffOn ℝ ∞ (f s) V :=
      (hA slots).comp (f := fun y => (s, y)) (contDiffOn_const.prodMk contDiffOn_id)
        (fun _ hy => ⟨hs, hy⟩)
    have hkc (s : ℝ) (hs : s ∈ L) : ContDiffOn ℝ ∞ (k s) V :=
      (hB slots).comp (f := fun y => (s, y)) (contDiffOn_const.prodMk contDiffOn_id)
        (fun _ hy => ⟨hs, hy⟩)
    have hh := mapCInf_sub_on_open hV
      (mapCInfConvergenceOnCompacts_smul_of_tendsto_parameter
        (G := f) hV (hA slots) tau htau ht htlim alpha halim)
      (mapCInfConvergenceOnCompacts_smul_of_tendsto_parameter
        (G := k) hV (hB slots) upsilon hupsilon hu hulim beta hblim)
      (fun n => contDiffOn_const.mul (hfc (tau n) (htau n)))
      (contDiffOn_const.mul (hfc t ht))
      (fun n => contDiffOn_const.mul (hkc (upsilon n) (hupsilon n)))
      (contDiffOn_const.mul (hkc u hu))
    simpa only [ContMDiffSection.coe_sub, ContMDiffSection.coe_smul, Pi.sub_apply,
      Pi.smul_apply, Tensor0SSpace.sub_apply, Tensor0SSpace.smul_apply, smul_eq_mul] using hh

end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/WitnessNormalizedNormConvergence.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/WitnessMovingNorm.lean ======
section



set_option autoImplicit false
noncomputable section
open Bundle Manifold Filter Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

private local instance movingNormC1 : IsManifold I 1 M :=
  IsManifold.of_le (n := ∞) (by decide)

omit [CompleteSpace E] [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] in
private theorem exists_compact_chart_sequence (p : M)
    {V : Set E} (hV : IsOpen V) (hpV : extChartAt I p p ∈ V)
    (y : ℕ → M) (hy : Tendsto y atTop (𝓝 p)) :
    ∃ (K : Set E) (z : ℕ → E), IsCompact K ∧ K ⊆ V ∧ extChartAt I p p ∈ K ∧
      (∀ n, z n ∈ K) ∧ Tendsto z atTop (𝓝 (extChartAt I p p)) ∧
      ∀ᶠ n in atTop, (extChartAt I p).symm (z n) = y n := by
  classical
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hV.mem_nhds hpV)
  let K := Metric.closedBall (extChartAt I p p) (r / 2)
  have hK : IsCompact K := isCompact_closedBall _ _
  have hKV : K ⊆ V := (Metric.closedBall_subset_ball (by linarith)).trans hball
  have hpK : extChartAt I p p ∈ K := Metric.mem_closedBall_self (by linarith)
  have hchart : Tendsto (fun n => extChartAt I p (y n)) atTop (𝓝 (extChartAt I p p)) :=
    (continuousAt_extChartAt (I := I) p).tendsto.comp hy
  have hnear : ∀ᶠ n in atTop, extChartAt I p (y n) ∈ K :=
    hchart (Metric.closedBall_mem_nhds _ (by linarith))
  let z (n : ℕ) := if extChartAt I p (y n) ∈ K then extChartAt I p (y n)
    else extChartAt I p p
  have hzK (n : ℕ) : z n ∈ K := by
    dsimp only [z]
    split_ifs with hn
    · exact hn
    · exact hpK
  have heq : z =ᶠ[atTop] (fun n => extChartAt I p (y n)) := by
    filter_upwards [hnear] with n hn
    exact ite_eq_left hn
  have hz := (tendsto_congr' heq).2 hchart
  refine ⟨K, z, hK, hKV, hpK, hzK, hz, ?_⟩
  filter_upwards [heq, hy (extChartAt_source_mem_nhds (I := I) p)] with n hn hsrc
  rw [hn, (extChartAt I p).left_inv hsrc]


theorem weighted_error_covariant_norm_tendsto_at_point
    (g : ℝ → SmoothRiemannianMetric I M)
    (A B : ℝ → Tensor0SField (I := I) (M := M) (n := ∞) 2) (p : M)
    {V : Set E} (hV : IsOpen V) (hpV : extChartAt I p p ∈ V)
    (hVt : V ⊆ (extChartAt I p).target)
    {J L : Set ℝ}
    (hgram : ∀ i j : Fin (Module.finrank ℝ E), ContDiffOn ℝ ∞
      (fun z : ℝ × E => chartGramOnE (I := I) (g z.1) p i j z.2) (L ×ˢ V))
    (hA : ∀ slots : Fin 2 → Fin (Module.finrank ℝ E), ContDiffOn ℝ ∞
      (fun z : ℝ × E => A z.1 ((extChartAt I p).symm z.2)
        (fun j => chartBasisVecFiber (I := I) p (slots j) ((extChartAt I p).symm z.2))) (J ×ˢ V))
    (hB : ∀ slots : Fin 2 → Fin (Module.finrank ℝ E), ContDiffOn ℝ ∞
      (fun z : ℝ × E => B z.1 ((extChartAt I p).symm z.2)
        (fun j => chartBasisVecFiber (I := I) p (slots j) ((extChartAt I p).symm z.2))) (L ×ˢ V))
    (tau upsilon : ℕ → ℝ) (htau : ∀ n, tau n ∈ J) (hupsilon : ∀ n, upsilon n ∈ L)
    {t u : ℝ} (ht : t ∈ J) (hu : u ∈ L)
    (htlim : Tendsto tau atTop (𝓝 t)) (hulim : Tendsto upsilon atTop (𝓝 u))
    (c alpha beta : ℕ → ℝ) (hc : ∀ n, 0 < c n)
    {c₀ alpha₀ beta₀ : ℝ} (hc₀ : 0 < c₀)
    (hclim : Tendsto c atTop (𝓝 c₀))
    (halim : Tendsto alpha atTop (𝓝 alpha₀)) (hblim : Tendsto beta atTop (𝓝 beta₀))
    (y : ℕ → M) (hy : Tendsto y atTop (𝓝 p)) (a : ℕ) :
    Tendsto (fun n => tensor02CovDerivNormWith (I := I) a
      (alpha n • A (tau n) - beta n • B (upsilon n))
      (scaleMetric (c n) (hc n) (g (upsilon n)))
      (scaleMetric (c n) (hc n) (g (upsilon n))) (y n))
      atTop (𝓝 (tensor02CovDerivNormWith (I := I) a
        (alpha₀ • A t - beta₀ • B u)
        (scaleMetric c₀ hc₀ (g u)) (scaleMetric c₀ hc₀ (g u)) p)) := by
  obtain ⟨K, z, hK, hKV, hpK, hzK, hz, heq⟩ := exists_compact_chart_sequence p hV hpV y hy
  have hn := weighted_error_covariant_norm_tendsto g A B p hV hVt hgram hA hB
    tau upsilon htau hupsilon ht hu htlim hulim c alpha beta hc hc₀ hclim halim hblim
    hK hKV z hzK hpK hz a
  rw [(extChartAt I p).left_inv (mem_extChartAt_source p)] at hn
  apply hn.congr'
  filter_upwards [heq] with n hn
  rw [hn]

end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/WitnessMovingNorm.lean ======
