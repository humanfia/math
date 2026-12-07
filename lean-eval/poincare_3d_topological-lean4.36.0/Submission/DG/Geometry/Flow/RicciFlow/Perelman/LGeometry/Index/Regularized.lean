-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Jacobi/Basic.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Variation/Second/Regularity.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Index/Basic.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Index/Regularized.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.LGeometry.Jacobi.Regularized
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.LGeometry.Geodesic.Basic
import Submission.DG.Geometry.Connection.ParallelTransport.Derivative.MFDerivAlongCurve

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Jacobi/Basic.lean ======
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
open MeasureTheory

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
  [InnerProductSpace Real E] [FiniteDimensional Real E]
  [NeZero (Module.finrank Real E)]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
variable {D : RealTimeInterval}

omit [InnerProductSpace Real E] [NeZero (Module.finrank Real E)]
  [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
private theorem cov_sq_smul
    (g : SmoothRiemannianMetric I M) (gamma : Real → M)
    (V : ∀ tau, TangentSpace I (gamma tau))
    (F : ∀ r, TangentSpace I (squareReparametrization gamma r)) (s : Real)
    (hgamma : MDifferentiableAt (modelWithCornersSelf Real Real) I
      gamma (s ^ 2))
    (hV : DifferentiableAt Real
      (chartRepAt (I := I) gamma V (s ^ 2)) (s ^ 2))
    (hF : F =ᶠ[nhds s]
      fun r : Real ↦ (2 * r) • V (r ^ 2)) :
    covDerivAlong (I := I) g (squareReparametrization gamma) F s =
      (2 : Real) • V (s ^ 2) +
        (2 * s) • ((2 * s) •
          covDerivAlong (I := I) g gamma V (s ^ 2)) := by
  let B : ∀ r, TangentSpace I (squareReparametrization gamma r) :=
    fun r ↦ V (r ^ 2)
  have hsqdiff : DifferentiableAt Real (fun r : Real ↦ r ^ 2) s :=
    differentiableAt_id.pow 2
  have hsqderiv : deriv (fun r : Real ↦ r ^ 2) s = 2 * s := by
    rw [deriv_pow_field]
    norm_num
  have hBdiff : DifferentiableAt Real
      (chartRepAt (I := I) (squareReparametrization gamma) B s) s := by
    change DifferentiableAt Real
      (chartRepAt (I := I) gamma V (s ^ 2) ∘ fun r : Real ↦ r ^ 2) s
    exact DifferentiableAt.comp (f := fun r : Real ↦ r ^ 2) s hV hsqdiff
  have hBcov :
      covDerivAlong (I := I) g (squareReparametrization gamma) B s =
        (2 * s) • covDerivAlong (I := I) g gamma V (s ^ 2) := by
    have hcomp := covDerivAlong_comp (I := I) g gamma V
      (fun r : Real ↦ r ^ 2) s hgamma hV hsqdiff
    rw [hsqderiv] at hcomp
    change covDerivAlong (I := I) g (fun r : Real ↦ gamma (r ^ 2))
      (fun r : Real ↦ V (r ^ 2)) s = _
    exact hcomp
  have hlin := (hasDerivAt_id (x := s)).const_mul (2 : Real)
  have hlinDiff : DifferentiableAt Real (fun r : Real ↦ 2 * r) s := by
    simpa only [id_eq] using hlin.differentiableAt
  have hlinDeriv : deriv (fun r : Real ↦ 2 * r) s = 2 := by
    simpa only [id_eq, mul_one] using hlin.deriv
  rw [covDerivAlong_congr_of_eventuallyEq (I := I) g
    (squareReparametrization gamma) hF]
  have hprod := covDerivAlong_smulFun (I := I) g (squareReparametrization gamma)
    (fun r : Real ↦ 2 * r) B s hlinDiff hBdiff
  rw [hlinDeriv, hBcov] at hprod
  change covDerivAlong (I := I) g (squareReparametrization gamma)
    (fun r : Real ↦ (2 * r) • V (r ^ 2)) s = _
  exact hprod

omit [InnerProductSpace Real E] [FiniteDimensional Real E]
  [NeZero (Module.finrank Real E)]
  [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private theorem lPair_test_field
    (beta : Real → M) (s : Real) (hbeta : ContinuousAt beta s)
    (W0 : TangentSpace I (beta s)) :
    ∃ W : (r : Real) → TangentSpace I (beta r),
      W s = W0 ∧
        DifferentiableAt Real (chartRepAt (I := I) beta W s) s := by
  let x : M := beta s
  let e := trivializationAt E (TangentSpace I : M → Type _) x
  let w : E := e.continuousLinearMapAt Real x W0
  let W : (r : Real) → TangentSpace I (beta r) :=
    fun r ↦ tangentConstInChart (I := I) x w (beta r)
  have hxbase : x ∈ e.baseSet :=
    FiberBundle.mem_baseSet_trivializationAt E
      (TangentSpace I : M → Type _) x
  have hWs : W s = W0 := by
    change tangentConstInChart (I := I) x
      (e.continuousLinearMapAt Real x W0) x = W0
    exact tangentConstInChart_self_continuousLinearMapAt (I := I) x W0
  have hpre : {r : Real | beta r ∈ e.baseSet} ∈ nhds s :=
    hbeta.preimage_mem_nhds
      (e.open_baseSet.mem_nhds (by simpa only [x] using hxbase))
  have hWrep : chartRepAt (I := I) beta W s =ᶠ[nhds s]
      fun _ : Real ↦ w := by
    filter_upwards [hpre] with r hr
    change e.continuousLinearMapAt Real (beta r)
      (e.symmL Real (beta r) w) = w
    exact e.continuousLinearMapAt_symmL (R := Real) hr w
  refine ⟨W, hWs, ?_⟩
  exact (differentiableAt_const (c := w)).congr_of_eventuallyEq hWrep

omit [InnerProductSpace Real E] [FiniteDimensional Real E]
  [NeZero (Module.finrank Real E)] [I.Boundaryless] [T2Space M]
  [SigmaCompactSpace M] in
theorem differentiableAt_chartRepAt_lVelocity
    (gamma : Real → M) (s : Real)
    (hgamma : ContMDiffAt 𝓘(Real, Real) I 2 gamma s) :
    DifferentiableAt Real
      (chartRepAt (I := I) gamma
        (fun r : Real ↦ lVelocity (I := I) gamma r) s) s := by
  change DifferentiableAt Real
    (fun u : Real ↦
      (trivializationAt E (TangentSpace I) (gamma s)).continuousLinearMapAt
        Real (gamma u) (mfderiv 𝓘(Real, Real) I gamma u (1 : Real))) s
  exact DifferentialGeometry.Geometry.Riemannian.MFDerivAlongCurve.velocity_coord_diff
    (I := I) gamma s hgamma

noncomputable def lJacobiVelocity
    (S : SolutionOn (I := I) (M := M) D) (T : Real)
    (gamma : Real → M) (Y : ∀ tau, TangentSpace I (gamma tau))
    (tau : Real) : TangentSpace I (gamma tau) :=
  covDerivAlong (I := I) (S.base.metric (T - tau)) gamma Y tau

noncomputable def lJacobiPair
    (S : SolutionOn (I := I) (M := M) D) (T : Real)
    (gamma : Real → M) (Y : ∀ tau, TangentSpace I (gamma tau))
    (tau : Real) (W : TangentSpace I (gamma tau)) : Real :=
  let t := T - tau
  let g := S.base.metric t
  let cov := S.base.connection t
  let X := lVelocity (I := I) gamma tau
  let DY := lJacobiVelocity S T gamma Y tau
  let D2Y := covDerivAlong (I := I) g gamma (lJacobiVelocity S T gamma Y) tau
  let dRic := totalNabla0SFun (𝕜 := Real) (I := I)
    2 cov (S.ricci t) (gamma tau)
  g.inner (gamma tau) D2Y W +
      S.base.rm04 t (gamma tau) (vec4 (Y tau) X X W) -
    (1 / 2 : Real) *
      hessianSec (I := I) cov (metricCov_smooth (I := I) g)
        (S.scalar t) (scalarSmoothOfSolution (I := I) S t) (gamma tau)
        (vec2 (Y tau) W) +
    (1 / (2 * tau)) * g.inner (gamma tau) DY W +
    2 * S.ricciAt t (gamma tau) (vec2 DY W) -
    dRic (vec3 X (Y tau) W) +
    dRic (vec3 (Y tau) X W) +
    dRic (vec3 W X (Y tau))

omit [InnerProductSpace Real E] [NeZero (Module.finrank Real E)]
  [SigmaCompactSpace M] in
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
private theorem lPair_second_eq
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S) (T : Real)
    (gamma : Real → M) (Y : ∀ tau, TangentSpace I (gamma tau))
    (s : Real) (ht : T - s ^ 2 ∈ D.regular)
    (hgamma_sq : ∀ᶠ r in nhds s,
      MDifferentiableAt (modelWithCornersSelf Real Real) I gamma (r ^ 2))
    (hY_sq : ∀ᶠ r in nhds s,
      DifferentiableAt Real
        (chartRepAt (I := I) gamma Y (r ^ 2)) (r ^ 2))
    (hA : DifferentiableAt Real
      (chartRepAt (I := I) (squareReparametrization gamma)
        (fun r : Real ↦ lVelocity (I := I) (squareReparametrization gamma) r) s) s)
    (hDY : DifferentiableAt Real
      (chartRepAt (I := I) gamma (lJacobiVelocity S T gamma Y)
        (s ^ 2)) (s ^ 2))
    (hZ : DifferentiableAt Real
      (chartRepAt (I := I) (squareReparametrization gamma)
        (fun r : Real ↦
          covDerivAlong (I := I) (S.base.metric (T - s ^ 2))
            (squareReparametrization gamma) (fun u : Real ↦ Y (u ^ 2)) r) s) s)
    (W : TangentSpace I (gamma (s ^ 2))) :
    (S.base.metric (T - s ^ 2)).inner (gamma (s ^ 2)) W
        (covDerivAlong (I := I) (S.base.metric (T - s ^ 2))
          (squareReparametrization gamma)
          (fun r : Real ↦
            covDerivAlong (I := I) (S.base.metric (T - s ^ 2))
              (squareReparametrization gamma) (fun u : Real ↦ Y (u ^ 2)) r) s) =
      2 * (S.base.metric (T - s ^ 2)).inner (gamma (s ^ 2))
          (lJacobiVelocity S T gamma Y (s ^ 2)) W +
        4 * s ^ 2 * (S.base.metric (T - s ^ 2)).inner (gamma (s ^ 2))
          (covDerivAlong (I := I) (S.base.metric (T - s ^ 2)) gamma
            (lJacobiVelocity S T gamma Y) (s ^ 2)) W -
        (2 * s) *
          (let N := totalNabla0SFun (𝕜 := Real) (I := I)
              2 (S.base.connection (T - s ^ 2))
                (S.ricci (T - s ^ 2)) (gamma (s ^ 2))
           N (vec3 (lVelocity (I := I) (squareReparametrization gamma) s)
                (Y (s ^ 2)) W) +
           N (vec3 (Y (s ^ 2))
                (lVelocity (I := I) (squareReparametrization gamma) s) W) -
           N (vec3 W (lVelocity (I := I) (squareReparametrization gamma) s)
                (Y (s ^ 2)))) := by
  classical
  let tau : Real := s ^ 2
  let alpha : Real → M := squareReparametrization gamma
  let Yb : ∀ r, TangentSpace I (alpha r) := fun r ↦ Y (r ^ 2)
  let q := S.base.metric (T - tau)
  let DY : ∀ u, TangentSpace I (gamma u) := lJacobiVelocity S T gamma Y
  let A : ∀ r, TangentSpace I (alpha r) :=
    fun r ↦ lVelocity (I := I) alpha r
  let P : ∀ r, TangentSpace I (alpha r) := fun r ↦
    covDerivAlong (I := I) (S.base.metric (T - r ^ 2)) alpha Yb r
  let Z : ∀ r, TangentSpace I (alpha r) := fun r ↦
    covDerivAlong (I := I) q alpha Yb r
  have hsqdiff (r : Real) : DifferentiableAt Real
      (fun u : Real ↦ u ^ 2) r := differentiableAt_id.pow 2
  have hsqderiv (r : Real) : deriv (fun u : Real ↦ u ^ 2) r = 2 * r := by
    rw [deriv_pow_field]
    norm_num
  have hgamma0 : MDifferentiableAt
      (modelWithCornersSelf Real Real) I gamma tau := by
    simpa only [tau] using hgamma_sq.self_of_nhds
  have hY0 : DifferentiableAt Real
      (chartRepAt (I := I) gamma Y tau) tau := by
    simpa only [tau] using hY_sq.self_of_nhds
  have halpha_ev : ∀ᶠ r in nhds s,
      MDifferentiableAt (modelWithCornersSelf Real Real) I alpha r := by
    filter_upwards [hgamma_sq] with r hgamma
    have hsquare : MDifferentiableAt
        (modelWithCornersSelf Real Real) (modelWithCornersSelf Real Real)
        (fun u : Real ↦ u ^ 2) r :=
      mdifferentiableAt_iff_differentiableAt.mpr (hsqdiff r)
    change MDifferentiableAt (modelWithCornersSelf Real Real) I
      (gamma ∘ fun u : Real ↦ u ^ 2) r
    exact hgamma.comp (f := fun u : Real ↦ u ^ 2) r hsquare
  have halpha := halpha_ev.self_of_nhds
  have hYb : DifferentiableAt Real
      (chartRepAt (I := I) alpha Yb s) s := by
    change DifferentiableAt Real
      (chartRepAt (I := I) gamma Y tau ∘ fun r : Real ↦ r ^ 2) s
    exact DifferentiableAt.comp (f := fun r : Real ↦ r ^ 2) s hY0
      (hsqdiff s)
  have hP_eq : P =ᶠ[nhds s]
      fun r : Real ↦ (2 * r) • DY (r ^ 2) := by
    filter_upwards [hgamma_sq, hY_sq] with r hgamma hYr
    have hcomp := covDerivAlong_comp (I := I)
      (S.base.metric (T - r ^ 2)) gamma Y
      (fun u : Real ↦ u ^ 2) r hgamma hYr (hsqdiff r)
    rw [hsqderiv r] at hcomp
    change (covDerivAlong (I := I) (S.base.metric (T - r ^ 2))
      (fun u : Real ↦ gamma (u ^ 2)) (fun u : Real ↦ Y (u ^ 2)) r : E) = _
    exact congrArg (fun v ↦ (v : E)) hcomp
  let B : ∀ r, TangentSpace I (alpha r) := fun r ↦ DY (r ^ 2)
  have hBdiff : DifferentiableAt Real
      (chartRepAt (I := I) alpha B s) s := by
    change DifferentiableAt Real
      (chartRepAt (I := I) gamma DY tau ∘ fun r : Real ↦ r ^ 2) s
    exact DifferentiableAt.comp (f := fun r : Real ↦ r ^ 2) s
      (by simpa only [DY, tau] using hDY) (hsqdiff s)
  have hlin := (hasDerivAt_id (x := s)).const_mul (2 : Real)
  have hprodDiff : DifferentiableAt Real
      (chartRepAt (I := I) alpha (fun r ↦ (2 * r) • B r) s) s := by
    rw [chartRepAt_smulFun]
    exact (hlin.smul hBdiff.hasDerivAt).differentiableAt
  have hPdiff : DifferentiableAt Real
      (chartRepAt (I := I) alpha P s) s := by
    have hPB : P =ᶠ[nhds s] fun r ↦ (2 * r) • B r := by
      filter_upwards [hP_eq] with r hr
      change P r = (2 * r) • DY (r ^ 2)
      exact hr
    exact hprodDiff.congr_of_eventuallyEq
      (chartRepAt_eventuallyEq_of_eventuallyEq (I := I) alpha hPB)
  have hPcov :
      covDerivAlong (I := I) q alpha P s =
        (2 : Real) • DY tau +
          (2 * s) • ((2 * s) •
            covDerivAlong (I := I) q gamma DY tau) := by
    change covDerivAlong (I := I) q (squareReparametrization gamma) P s =
      (2 : Real) • DY (s ^ 2) + (2 * s) • ((2 * s) •
        covDerivAlong (I := I) q gamma DY (s ^ 2))
    exact cov_sq_smul (I := I) q gamma DY P s hgamma0
      (by simpa only [DY, tau] using hDY) hP_eq
  have hPZ : P s = Z s := by
    rfl
  obtain ⟨Wb, hWs, hWdiff⟩ :=
    lPair_test_field (I := I) alpha s halpha.continuousAt W
  have hchart : DifferentiableAt Real
      (chartCurve (I := I) (alpha s) alpha) s := by
    change DifferentiableAt Real (extChartAt I (alpha s) ∘ alpha) s
    exact mdifferentiableAt_iff_differentiableAt.mp
      (mdifferentiableAt_iff_target.mp halpha).2
  have hmetricP :=
    metric_compat_hasDerivAt_inner_of_chartCurveDeriv
      (I := I) q alpha P Wb s halpha.continuousAt hchart hPdiff hWdiff
  have hZdiff : DifferentiableAt Real
      (chartRepAt (I := I) alpha Z s) s := by
    simpa only [alpha, Z, q, tau, Yb] using hZ
  have hmetricZ :=
    metric_compat_hasDerivAt_inner_of_chartCurveDeriv
      (I := I) q alpha Z Wb s halpha.continuousAt hchart hZdiff hWdiff
  let N := totalNabla0SFun (𝕜 := Real) (I := I)
    2 (S.base.connection (T - tau)) (S.ricci (T - tau)) (alpha s)
  let C : Real := (2 * s) *
    (N (vec3 (A s) (Yb s) (Wb s)) +
      N (vec3 (Yb s) (A s) (Wb s)) -
      N (vec3 (Wb s) (A s) (Yb s)))
  have hconn : HasDerivAt
      (fun r : Real ↦ q.inner (alpha r)
        (CovariantDerivative.difference
          (metricCov (I := I) (S.base.metric (T - r ^ 2)))
          (metricCov (I := I) q) (alpha r) (Yb r) (A r))
        (Wb r)) C s := by
    simpa only [q, tau, C, N, alpha, A, Yb] using
      connBack_along_sq (I := I) S hS T alpha A Yb Wb s ht
        halpha (by simpa only [A, alpha] using hA) hYb hWdiff
  have hscalar :
      (fun r : Real ↦ q.inner (alpha r)
        (CovariantDerivative.difference
          (metricCov (I := I) (S.base.metric (T - r ^ 2)))
          (metricCov (I := I) q) (alpha r) (Yb r) (A r))
        (Wb r)) =ᶠ[nhds s]
      fun r : Real ↦
        q.inner (alpha r) (P r) (Wb r) -
          q.inner (alpha r) (Z r) (Wb r) := by
    filter_upwards [halpha_ev] with r halpha_r
    have hdiff := covAlong_diff (I := I)
      (S.base.metric (T - r ^ 2)) q alpha Yb r halpha_r
    have hdiff' : P r - Z r =
        (CovariantDerivative.difference
          (metricCov (I := I) (S.base.metric (T - r ^ 2)))
          (metricCov (I := I) q) (alpha r) (Yb r) (A r)) := by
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
  have hPinner :
      q.inner (alpha s) (covDerivAlong (I := I) q alpha P s) (Wb s) =
        2 * q.inner (alpha s) (DY tau) (Wb s) +
          4 * s ^ 2 * q.inner (alpha s)
            (covDerivAlong (I := I) q gamma DY tau) (Wb s) := by
    rw [q.symm (alpha s)
      (covDerivAlong (I := I) q alpha P s) (Wb s), hPcov]
    let DYs : TangentSpace I (alpha s) := DY tau
    let D2 : TangentSpace I (alpha s) :=
      covDerivAlong (I := I) q gamma DY tau
    have hadd :
        q.inner (alpha s) (Wb s)
            ((2 : Real) • DYs + (2 * s) • ((2 * s) • D2)) =
          q.inner (alpha s) (Wb s) ((2 : Real) • DYs) +
            q.inner (alpha s) (Wb s) ((2 * s) • ((2 * s) • D2)) :=
      (q.inner (alpha s) (Wb s)).map_add _ _
    have htwo :
        q.inner (alpha s) (Wb s) ((2 : Real) • DYs) =
          2 * q.inner (alpha s) DYs (Wb s) := by
      rw [map_smul (q.inner (alpha s) (Wb s)), smul_eq_mul,
        q.symm (alpha s) (Wb s) DYs]
    have hnested :
        q.inner (alpha s) (Wb s) ((2 * s) • ((2 * s) • D2)) =
          (2 * s) * ((2 * s) * q.inner (alpha s) D2 (Wb s)) := by
      rw [map_smul (q.inner (alpha s) (Wb s)), smul_eq_mul]
      rw [map_smul (q.inner (alpha s) (Wb s)), smul_eq_mul,
        q.symm (alpha s) (Wb s) D2]
    change q.inner (alpha s) (Wb s)
      ((2 : Real) • DYs + (2 * s) • ((2 * s) • D2)) = _
    rw [hadd, htwo, hnested]
    dsimp only [DYs, D2]
    ring
  have hsecond :
      q.inner (alpha s) (Wb s)
          (covDerivAlong (I := I) q alpha Z s) =
        2 * q.inner (alpha s) (DY tau) (Wb s) +
          4 * s ^ 2 * q.inner (alpha s)
            (covDerivAlong (I := I) q gamma DY tau) (Wb s) - C := by
    rw [q.symm (alpha s) (Wb s)
      (covDerivAlong (I := I) q alpha Z s), hD2, hPinner]
  rw [← hWs]
  change q.inner (alpha s) (Wb s)
      (covDerivAlong (I := I) q alpha Z s) =
    2 * q.inner (alpha s) (DY tau) (Wb s) +
      4 * s ^ 2 * q.inner (alpha s)
        (covDerivAlong (I := I) q gamma DY tau) (Wb s) - C
  exact hsecond

omit [InnerProductSpace Real E] [NeZero (Module.finrank Real E)]
  [SigmaCompactSpace M] in
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem lJacobiPair_squareReparametrization
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S) (T : Real)
    (gamma : Real → M) (Y : ∀ tau, TangentSpace I (gamma tau))
    (s : Real) (hs : 0 < s) (ht : T - s ^ 2 ∈ D.regular)
    (hgamma_sq : ∀ᶠ r in nhds s,
      MDifferentiableAt (modelWithCornersSelf Real Real) I gamma (r ^ 2))
    (hY_sq : ∀ᶠ r in nhds s,
      DifferentiableAt Real
        (chartRepAt (I := I) gamma Y (r ^ 2)) (r ^ 2))
    (hA : DifferentiableAt Real
      (chartRepAt (I := I) (squareReparametrization gamma)
        (fun r : Real ↦ lVelocity (I := I) (squareReparametrization gamma) r) s) s)
    (hDY : DifferentiableAt Real
      (chartRepAt (I := I) gamma (lJacobiVelocity S T gamma Y)
        (s ^ 2)) (s ^ 2))
    (hZ : DifferentiableAt Real
      (chartRepAt (I := I) (squareReparametrization gamma)
        (fun r : Real ↦
          covDerivAlong (I := I) (S.base.metric (T - s ^ 2))
            (squareReparametrization gamma) (fun u : Real ↦ Y (u ^ 2)) r) s) s)
    (W : TangentSpace I (gamma (s ^ 2))) :
    4 * s ^ 2 * lJacobiPair S T gamma Y (s ^ 2) W =
      lRegularizedJacobiPair S T (squareReparametrization gamma)
        (fun r : Real ↦ Y (r ^ 2)) s W := by
  classical
  let tau : Real := s ^ 2
  let alpha : Real → M := squareReparametrization gamma
  let Yb : ∀ r, TangentSpace I (alpha r) := fun r ↦ Y (r ^ 2)
  let q := S.base.metric (T - tau)
  let X := lVelocity (I := I) gamma tau
  let DY : ∀ u, TangentSpace I (gamma u) := lJacobiVelocity S T gamma Y
  let N := totalNabla0SFun (𝕜 := Real) (I := I)
    2 (S.base.connection (T - tau)) (S.ricci (T - tau)) (gamma tau)
  let Rm := S.base.rm04 (T - tau) (gamma tau)
  let Ric := S.ricciAt (T - tau) (gamma tau)
  let c : Real := 2 * s
  have hgamma0 : MDifferentiableAt
      (modelWithCornersSelf Real Real) I gamma tau := by
    simpa only [tau] using hgamma_sq.self_of_nhds
  have hY0 : DifferentiableAt Real
      (chartRepAt (I := I) gamma Y tau) tau := by
    simpa only [tau] using hY_sq.self_of_nhds
  have hsecond := lPair_second_eq (I := I) S hS T gamma Y s ht
    hgamma_sq hY_sq hA hDY hZ W
  let Dreg : Real :=
    (S.base.metric (T - s ^ 2)).inner (squareReparametrization gamma s) W
      (covDerivAlong (I := I) (S.base.metric (T - s ^ 2))
        (squareReparametrization gamma)
        (fun r : Real ↦
          covDerivAlong (I := I) (S.base.metric (T - s ^ 2))
            (squareReparametrization gamma) (fun u : Real ↦ Y (u ^ 2)) r) s)
  let D2 : Real := q.inner (gamma tau)
    (covDerivAlong (I := I) q gamma DY tau) W
  let U : Real := q.inner (gamma tau) (DY tau) W
  let Hess : Real :=
    hessianSec (I := I) (S.base.connection (T - tau))
      (metricCov_smooth (I := I) q)
      (S.scalar (T - tau)) (scalarSmoothOfSolution (I := I) S (T - tau))
      (gamma tau) (vec2 (Y tau) W)
  let R : Real := Rm (vec4 (Y tau) X X W)
  let RicD : Real := Ric (vec2 (DY tau) W)
  let N0 : Real := N (vec3 X (Y tau) W)
  let N1 : Real := N (vec3 (Y tau) X W)
  let N2 : Real := N (vec3 W X (Y tau))
  let Rreg : Real := Rm
    (vec4 (Y tau) (lVelocity (I := I) alpha s)
      (lVelocity (I := I) alpha s) W)
  let Ricreg : Real := Ric
    (vec2 (covDerivAlong (I := I) q alpha Yb s) W)
  let Nreg0 : Real := N
    (vec3 (lVelocity (I := I) alpha s) (Y tau) W)
  let Nreg1 : Real := N
    (vec3 (Y tau) (lVelocity (I := I) alpha s) W)
  let Nreg2 : Real := N
    (vec3 W (lVelocity (I := I) alpha s) (Y tau))
  change Dreg = 2 * U + 4 * s ^ 2 * D2 -
    (2 * s) * (Nreg0 + Nreg1 - Nreg2) at hsecond
  have hAs : lVelocity (I := I) alpha s = c • X := by
    simpa only [alpha, c, X, tau] using
      lVelocity_squareReparametrization_of_pos (I := I) gamma s hs
  have hZs :
      covDerivAlong (I := I) q alpha Yb s = c • DY tau := by
    have hcomp := covDerivAlong_comp (I := I) q gamma Y
      (fun r : Real ↦ r ^ 2) s hgamma0 hY0
        (differentiableAt_id.pow 2)
    have hsqderiv : deriv (fun r : Real ↦ r ^ 2) s = c := by
      rw [deriv_pow_field]
      simp only [c]
      norm_num
    rw [hsqderiv] at hcomp
    change covDerivAlong (I := I) q (fun r : Real ↦ gamma (r ^ 2))
      (fun r : Real ↦ Y (r ^ 2)) s = _
    exact hcomp
  have slot_scale : ∀ {n : Nat} {x : M}
      (L : Tensor0SSpace n I x) (v : Fin n → TangentSpace I x)
      (i : Fin n) (a : Real) (z : TangentSpace I x),
      L (Function.update v i (a • z)) =
        a * L (Function.update v i z) := by
    intro n x L v i a z
    simpa only [smul_eq_mul] using L.map_update_smul v i a z
  have hN0 : Nreg0 = c * N0 := by
    change N (vec3 (lVelocity (I := I) alpha s) (Y tau) W) =
      c * N (vec3 X (Y tau) W)
    rw [hAs]
    have h := slot_scale N (vec3 X (Y tau) W) (0 : Fin 3) c X
    have hl : Function.update (vec3 X (Y tau) W) (0 : Fin 3) (c • X) =
        vec3 (c • X) (Y tau) W := by
      funext i
      fin_cases i <;> simp [vec3]
    have hr : Function.update (vec3 X (Y tau) W) (0 : Fin 3) X =
        vec3 X (Y tau) W := by
      funext i
      fin_cases i <;> simp [vec3]
    simpa only [hl, hr] using h
  have hN1 : Nreg1 = c * N1 := by
    change N (vec3 (Y tau) (lVelocity (I := I) alpha s) W) =
      c * N (vec3 (Y tau) X W)
    rw [hAs]
    have h := slot_scale N (vec3 (Y tau) X W) (1 : Fin 3) c X
    have hl : Function.update (vec3 (Y tau) X W) (1 : Fin 3) (c • X) =
        vec3 (Y tau) (c • X) W := by
      funext i
      fin_cases i <;> simp [vec3]
    have hr : Function.update (vec3 (Y tau) X W) (1 : Fin 3) X =
        vec3 (Y tau) X W := by
      funext i
      fin_cases i <;> simp [vec3]
    simpa only [hl, hr] using h
  have hN2 : Nreg2 = c * N2 := by
    change N (vec3 W (lVelocity (I := I) alpha s) (Y tau)) =
      c * N (vec3 W X (Y tau))
    rw [hAs]
    have h := slot_scale N (vec3 W X (Y tau)) (1 : Fin 3) c X
    have hl : Function.update (vec3 W X (Y tau)) (1 : Fin 3) (c • X) =
        vec3 W (c • X) (Y tau) := by
      funext i
      fin_cases i <;> simp [vec3]
    have hr : Function.update (vec3 W X (Y tau)) (1 : Fin 3) X =
        vec3 W X (Y tau) := by
      funext i
      fin_cases i <;> simp [vec3]
    simpa only [hl, hr] using h
  have hRic : Ricreg = c * RicD := by
    change Ric (vec2 (covDerivAlong (I := I) q alpha Yb s) W) =
      c * Ric (vec2 (DY tau) W)
    rw [hZs]
    have h := slot_scale Ric (vec2 (DY tau) W) (0 : Fin 2) c (DY tau)
    have hl : Function.update (vec2 (DY tau) W) (0 : Fin 2) (c • DY tau) =
        vec2 (c • DY tau) W := by
      funext i
      fin_cases i <;> simp [vec2]
    have hr : Function.update (vec2 (DY tau) W) (0 : Fin 2) (DY tau) =
        vec2 (DY tau) W := by
      funext i
      fin_cases i <;> simp [vec2]
    simpa only [hl, hr] using h
  have hRm1 :
      Rm (vec4 (Y tau) (c • X) X W) =
        c * Rm (vec4 (Y tau) X X W) := by
    have h := slot_scale Rm (vec4 (Y tau) X X W) (1 : Fin 4) c X
    have hl : Function.update (vec4 (Y tau) X X W) (1 : Fin 4) (c • X) =
        vec4 (Y tau) (c • X) X W := by
      funext i
      fin_cases i <;> simp [vec4]
    have hr : Function.update (vec4 (Y tau) X X W) (1 : Fin 4) X =
        vec4 (Y tau) X X W := by
      funext i
      fin_cases i <;> simp [vec4]
    simpa only [hl, hr] using h
  have hRm2 :
      Rm (vec4 (Y tau) (c • X) (c • X) W) =
        c * Rm (vec4 (Y tau) (c • X) X W) := by
    have h := slot_scale Rm (vec4 (Y tau) (c • X) X W)
      (2 : Fin 4) c X
    have hl : Function.update (vec4 (Y tau) (c • X) X W)
        (2 : Fin 4) (c • X) = vec4 (Y tau) (c • X) (c • X) W := by
      funext i
      fin_cases i <;> simp [vec4]
    have hr : Function.update (vec4 (Y tau) (c • X) X W)
        (2 : Fin 4) X = vec4 (Y tau) (c • X) X W := by
      funext i
      fin_cases i <;> simp [vec4]
    simpa only [hl, hr] using h
  have hRm : Rreg = 4 * s ^ 2 * R := by
    change Rm (vec4 (Y tau) (lVelocity (I := I) alpha s)
      (lVelocity (I := I) alpha s) W) =
        4 * s ^ 2 * Rm (vec4 (Y tau) X X W)
    rw [hAs, hRm2, hRm1]
    simp only [c]
    ring
  simp only [lJacobiPair, lRegularizedJacobiPair]
  change 4 * s ^ 2 *
      (D2 + R - (1 / 2 : Real) * Hess +
        (1 / (2 * s ^ 2)) * U + 2 * RicD - N0 + N1 + N2) =
    Dreg + Rreg - 2 * s ^ 2 * Hess + 4 * s * Nreg1 + 4 * s * Ricreg
  rw [hsecond]
  rw [hRm, hN0, hN1, hN2, hRic]
  simp only [c]
  field_simp [ne_of_gt hs]
  ring

def HasLJacobiAt
    (S : SolutionOn (I := I) (M := M) D) (T : Real)
    (gamma : Real → M) (Y : ∀ tau, TangentSpace I (gamma tau))
    (tau : Real) : Prop :=
  MDifferentiableAt (modelWithCornersSelf Real Real) I gamma tau ∧
    DifferentiableAt Real (chartRepAt (I := I) gamma Y tau) tau ∧
    DifferentiableAt Real
      (chartRepAt (I := I) gamma (lJacobiVelocity S T gamma Y) tau) tau ∧
    ∀ W : TangentSpace I (gamma tau), lJacobiPair S T gamma Y tau W = 0

def IsLJacobi
    (S : SolutionOn (I := I) (M := M) D) (T : Real)
    (gamma : Real → M) (Y : ∀ tau, TangentSpace I (gamma tau))
    (J : Set Real) : Prop :=
  ∀ tau ∈ J, HasLJacobiAt S T gamma Y tau

omit [InnerProductSpace Real E] [NeZero (Module.finrank Real E)]
  [SigmaCompactSpace M] in
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem differentiableAt_chartRepAt_lJacobiVelocity_of_squareReparametrization
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S) (T : Real)
    (gamma : Real → M) (Y : ∀ tau, TangentSpace I (gamma tau))
    (s : Real) (hs : 0 < s) (ht : T - s ^ 2 ∈ D.regular)
    (hgamma_sq : ∀ᶠ r in nhds s,
      MDifferentiableAt (modelWithCornersSelf Real Real) I gamma (r ^ 2))
    (hY_sq : ∀ᶠ r in nhds s,
      DifferentiableAt Real
        (chartRepAt (I := I) gamma Y (r ^ 2)) (r ^ 2))
    (hA : DifferentiableAt Real
      (chartRepAt (I := I) (squareReparametrization gamma)
        (fun r : Real ↦ lVelocity (I := I) (squareReparametrization gamma) r) s) s)
    (hZ : DifferentiableAt Real
      (chartRepAt (I := I) (squareReparametrization gamma)
        (fun r : Real ↦
          covDerivAlong (I := I) (S.base.metric (T - s ^ 2))
            (squareReparametrization gamma) (fun u : Real ↦ Y (u ^ 2)) r) s) s) :
    DifferentiableAt Real
      (chartRepAt (I := I) gamma (lJacobiVelocity S T gamma Y)
        (s ^ 2)) (s ^ 2) := by
  let tau : Real := s ^ 2
  let alpha : Real → M := squareReparametrization gamma
  let Yb : ∀ r, TangentSpace I (alpha r) := fun r ↦ Y (r ^ 2)
  let q := S.base.metric (T - tau)
  let DY : ∀ u, TangentSpace I (gamma u) := lJacobiVelocity S T gamma Y
  let A : ∀ r, TangentSpace I (alpha r) :=
    fun r ↦ lVelocity (I := I) alpha r
  let P : ∀ r, TangentSpace I (alpha r) := fun r ↦
    covDerivAlong (I := I) (S.base.metric (T - r ^ 2)) alpha Yb r
  let Z : ∀ r, TangentSpace I (alpha r) := fun r ↦
    covDerivAlong (I := I) q alpha Yb r
  let C : ∀ r, TangentSpace I (alpha r) := fun r ↦
    CovariantDerivative.difference
      (metricCov (I := I) (S.base.metric (T - r ^ 2)))
      (metricCov (I := I) q) (alpha r) (Yb r) (A r)
  have hsqdiff (r : Real) : DifferentiableAt Real
      (fun u : Real ↦ u ^ 2) r := differentiableAt_id.pow 2
  have hsqderiv (r : Real) : deriv (fun u : Real ↦ u ^ 2) r = 2 * r := by
    rw [deriv_pow_field]
    norm_num
  have halpha_ev : ∀ᶠ r in nhds s,
      MDifferentiableAt (modelWithCornersSelf Real Real) I alpha r := by
    filter_upwards [hgamma_sq] with r hgamma
    have hsquare : MDifferentiableAt
        (modelWithCornersSelf Real Real) (modelWithCornersSelf Real Real)
        (fun u : Real ↦ u ^ 2) r :=
      mdifferentiableAt_iff_differentiableAt.mpr (hsqdiff r)
    change MDifferentiableAt (modelWithCornersSelf Real Real) I
      (gamma ∘ fun u : Real ↦ u ^ 2) r
    exact hgamma.comp (f := fun u : Real ↦ u ^ 2) r hsquare
  have halpha := halpha_ev.self_of_nhds
  have hY0 : DifferentiableAt Real
      (chartRepAt (I := I) gamma Y tau) tau := by
    simpa only [tau] using hY_sq.self_of_nhds
  have hYb : DifferentiableAt Real
      (chartRepAt (I := I) alpha Yb s) s := by
    change DifferentiableAt Real
      (chartRepAt (I := I) gamma Y tau ∘ fun r : Real ↦ r ^ 2) s
    exact DifferentiableAt.comp (f := fun r : Real ↦ r ^ 2) s hY0
      (hsqdiff s)
  have hC : DifferentiableAt Real
      (chartRepAt (I := I) alpha C s) s := by
    simpa only [C, q, tau, alpha, Yb, A] using
      connBack_vec_sq (I := I) S hS T alpha A Yb s ht halpha
        (by simpa only [A, alpha] using hA) hYb
  have hPZ : P =ᶠ[nhds s] fun r ↦ Z r + C r := by
    filter_upwards [halpha_ev] with r halpha_r
    have hdiff := covAlong_diff (I := I)
      (S.base.metric (T - r ^ 2)) q alpha Yb r halpha_r
    have hdiff' : P r - Z r = C r := by
      simpa only [P, Z, C, A, lVelocity] using hdiff
    exact (sub_eq_iff_eq_add.mp hdiff').trans (add_comm _ _)
  have hPdiff : DifferentiableAt Real
      (chartRepAt (I := I) alpha P s) s := by
    have hsum : DifferentiableAt Real
        (chartRepAt (I := I) alpha (fun r ↦ Z r + C r) s) s := by
      rw [chartRepAt_add]
      have hZ' : DifferentiableAt Real
          (chartRepAt (I := I) alpha Z s) s := by
        simpa only [Z, q, tau, alpha, Yb] using hZ
      exact hZ'.add hC
    exact hsum.congr_of_eventuallyEq
      (chartRepAt_eventuallyEq_of_eventuallyEq (I := I) alpha hPZ)
  have hPB : P =ᶠ[nhds s]
      fun r : Real ↦ (2 * r) • DY (r ^ 2) := by
    filter_upwards [hgamma_sq, hY_sq] with r hgamma hYr
    have hcomp := covDerivAlong_comp (I := I)
      (S.base.metric (T - r ^ 2)) gamma Y
      (fun u : Real ↦ u ^ 2) r hgamma hYr (hsqdiff r)
    rw [hsqderiv r] at hcomp
    change (covDerivAlong (I := I) (S.base.metric (T - r ^ 2))
      (fun u : Real ↦ gamma (u ^ 2)) (fun u : Real ↦ Y (u ^ 2)) r : E) = _
    exact congrArg (fun v ↦ (v : E)) hcomp
  let B : ∀ r, TangentSpace I (alpha r) := fun r ↦ DY (r ^ 2)
  have hlin : DifferentiableAt Real (fun r : Real ↦ 2 * r) s :=
    (differentiableAt_const (c := (2 : Real))).mul differentiableAt_id
  have hlin0 : 2 * s ≠ 0 :=
    mul_ne_zero (by norm_num) (ne_of_gt hs)
  have hinv : DifferentiableAt Real (fun r : Real ↦ (2 * r)⁻¹) s :=
    hlin.inv hlin0
  have hscaled : DifferentiableAt Real
      (chartRepAt (I := I) alpha
        (fun r ↦ (2 * r)⁻¹ • P r) s) s := by
    rw [chartRepAt_smulFun]
    exact hinv.smul hPdiff
  have hB_eq : B =ᶠ[nhds s] fun r ↦ (2 * r)⁻¹ • P r := by
    filter_upwards [hPB, Ioi_mem_nhds hs] with r hPr hr
    change DY (r ^ 2) = (2 * r)⁻¹ • P r
    rw [hPr]
    exact (inv_smul_smul₀
      (mul_ne_zero (by norm_num) (ne_of_gt hr)) (DY (r ^ 2))).symm
  have hBdiff : DifferentiableAt Real
      (chartRepAt (I := I) alpha B s) s :=
    hscaled.congr_of_eventuallyEq
      (chartRepAt_eventuallyEq_of_eventuallyEq (I := I) alpha hB_eq)
  have htau_pos : 0 < tau := by
    simpa only [tau] using sq_pos_of_pos hs
  have hsqrt : DifferentiableAt Real Real.sqrt tau :=
    differentiableAt_id.sqrt htau_pos.ne'
  have hsqrt_eq : Real.sqrt tau = s := by
    simpa only [tau] using Real.sqrt_sq hs.le
  have hBroot : DifferentiableAt Real
      (chartRepAt (I := I) alpha B s) (Real.sqrt tau) := by
    simpa only [hsqrt_eq] using hBdiff
  have hcomp := hBroot.comp tau hsqrt
  have hroot_eq :
      (chartRepAt (I := I) alpha B s ∘ Real.sqrt) =ᶠ[nhds tau]
        chartRepAt (I := I) gamma DY tau := by
    filter_upwards [Ioi_mem_nhds htau_pos] with u hu
    change
      (trivializationAt E (TangentSpace I) (gamma (s ^ 2))).continuousLinearMapAt
          Real (gamma (Real.sqrt u ^ 2)) (DY (Real.sqrt u ^ 2)) =
        (trivializationAt E (TangentSpace I) (gamma (s ^ 2))).continuousLinearMapAt
          Real (gamma u) (DY u)
    rw [Real.sq_sqrt hu.le]
  simpa only [DY, tau, Function.comp_def] using
    hcomp.congr_of_eventuallyEq hroot_eq.symm

omit [InnerProductSpace Real E] [NeZero (Module.finrank Real E)]
  [SigmaCompactSpace M] in
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem hasLJacobiAt_of_squareReparametrization
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S) (T : Real)
    (gamma : Real → M) (Y : ∀ tau, TangentSpace I (gamma tau))
    (s : Real) (hs : 0 < s) (ht : T - s ^ 2 ∈ D.regular)
    (hgamma_sq : ∀ᶠ r in nhds s,
      MDifferentiableAt (modelWithCornersSelf Real Real) I gamma (r ^ 2))
    (hY_sq : ∀ᶠ r in nhds s,
      DifferentiableAt Real
        (chartRepAt (I := I) gamma Y (r ^ 2)) (r ^ 2))
    (hA : DifferentiableAt Real
      (chartRepAt (I := I) (squareReparametrization gamma)
        (fun r : Real ↦ lVelocity (I := I) (squareReparametrization gamma) r) s) s)
    (hreg : HasLRegularizedJacobiAt S T (squareReparametrization gamma)
      (fun r : Real ↦ Y (r ^ 2)) s) :
    HasLJacobiAt S T gamma Y (s ^ 2) := by
  rcases hreg with ⟨_, _, hZ, hzero⟩
  have hDY := differentiableAt_chartRepAt_lJacobiVelocity_of_squareReparametrization (I := I) S hS T gamma Y s hs ht
    hgamma_sq hY_sq hA hZ
  refine ⟨hgamma_sq.self_of_nhds, hY_sq.self_of_nhds, hDY, ?_⟩
  intro W
  have hscale := lJacobiPair_squareReparametrization (I := I) S hS T gamma Y s hs ht
    hgamma_sq hY_sq hA hDY hZ W
  rw [hzero W] at hscale
  have hfac : 4 * s ^ 2 ≠ 0 :=
    mul_ne_zero (by norm_num) (pow_ne_zero 2 (ne_of_gt hs))
  exact (mul_eq_zero.mp hscale).resolve_left hfac

end normedSpaceCompatibility

end DifferentialGeometry.PDE.RicciFlow.Perelman
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Jacobi/Basic.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Variation/Second/Regularity.lean ======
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
open MeasureTheory

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
  [InnerProductSpace Real E] [FiniteDimensional Real E]
  [NeZero (Module.finrank Real E)]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
variable {D : RealTimeInterval}

omit [InnerProductSpace Real E] in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
private theorem hasDerivAt_lEulerPair_variation_at_sq
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S) (T : Real)
    (f : Real → Real → M) (hf : IsSmoothVariation (I := I) f)
    (s : Real) (hs : 0 < s) (ht : T - s ^ 2 ∈ D.regular)
    (W : (u : Real) → TangentSpace I (f u (s ^ 2)))
    (hW : DifferentiableAt Real
      (chartRepAt (I := I) (fun u ↦ f u (s ^ 2)) W 0) 0) :
    HasDerivAt
      (fun u : Real ↦ lEulerPair S T (f u) (s ^ 2) (W u))
      (lJacobiPair S T (f 0)
          (fun tau ↦ lVelocity (I := I) (fun u ↦ f u tau) 0)
          (s ^ 2) (W 0) +
        lEulerPair S T (f 0) (s ^ 2)
          (covDerivAlong (I := I) (S.base.metric (T - s ^ 2))
            (fun u ↦ f u (s ^ 2)) W 0))
      0 := by
  classical
  let F : Real → Real → M := fun u r ↦ f u (r ^ 2)
  let gamma : Real → M := fun tau ↦ f 0 tau
  let Y : (tau : Real) → TangentSpace I (gamma tau) :=
    fun tau ↦ lVelocity (I := I) (fun u ↦ f u tau) 0
  let c : Real := 4 * s ^ 2
  have hF : IsSmoothVariation (I := I) F := by
    exact (hf : ContMDiff _ _ _ _).comp
      (contMDiff_fst.prodMk (contMDiff_snd.pow 2))
  have hFat : ContMDiffAt
      (𝓘(Real, Real).prod 𝓘(Real, Real)) I 3
      (fun q : Real × Real ↦ F q.1 q.2) (0, s) :=
    (hF : ContMDiff _ _ _ _).contMDiffAt.of_le (by norm_num)
  have hWreg : DifferentiableAt Real
      (chartRepAt (I := I) (fun u ↦ F u s) W 0) 0 := by
    simpa only [F] using hW
  have hreg := lRegularizedEuler_deriv (I := I) S T s F W hFat hWreg
  let DW : TangentSpace I (f 0 (s ^ 2)) :=
    covDerivAlong (I := I) (S.base.metric (T - s ^ 2))
      (fun u ↦ f u (s ^ 2)) W 0
  have hgamma : ContMDiff 𝓘(Real, Real) I (8 : Nat) gamma := by
    exact (hf : ContMDiff _ _ _ _).comp
      (contMDiff_const.prodMk contMDiff_id)
  have hgamma_sq : ∀ᶠ r in nhds s,
      MDifferentiableAt 𝓘(Real, Real) I gamma (r ^ 2) :=
    Filter.Eventually.of_forall (fun _ ↦
      hgamma.mdifferentiableAt (by norm_num))
  have hY_sq : ∀ᶠ r in nhds s,
      DifferentiableAt Real
        (chartRepAt (I := I) gamma Y (r ^ 2)) (r ^ 2) := by
    apply Filter.Eventually.of_forall
    intro r
    simpa only [gamma, Y, lVelocity, varFst] using
      variationField_chartRep_differentiableAt
        (I := I) f hf (r ^ 2)
  have hF0 : ContMDiff 𝓘(Real, Real) I (8 : Nat) (F 0) := by
    exact (hF : ContMDiff _ _ _ _).comp
      (contMDiff_const.prodMk contMDiff_id)
  have hF02 : ContMDiffAt 𝓘(Real, Real) I 2 (F 0) s :=
    hF0.contMDiffAt.of_le (by norm_num)
  have hA : DifferentiableAt Real
      (chartRepAt (I := I) (F 0)
        (fun r : Real ↦ lVelocity (I := I) (F 0) r) s) s := by
    exact differentiableAt_chartRepAt_lVelocity (I := I) (F 0) s hF02
  have hA_sq : DifferentiableAt Real
      (chartRepAt (I := I) (squareReparametrization gamma)
        (fun r : Real ↦ lVelocity (I := I) (squareReparametrization gamma) r) s) s := by
    change DifferentiableAt Real
      (chartRepAt (I := I) (F 0)
        (fun r : Real ↦ lVelocity (I := I) (F 0) r) s) s
    exact hA
  rcases lRegularizedVar_regularity (I := I) S T s F hF with
    ⟨_, _, hZraw⟩
  have hZ : DifferentiableAt Real
      (chartRepAt (I := I) (squareReparametrization gamma)
        (fun r : Real ↦
          covDerivAlong (I := I) (S.base.metric (T - s ^ 2))
            (squareReparametrization gamma) (fun u : Real ↦ Y (u ^ 2)) r) s) s := by
    change DifferentiableAt Real
      (chartRepAt (I := I) (F 0)
        (fun r : Real ↦ covDerivAlong (I := I)
          (S.base.metric (T - s ^ 2)) (F 0)
          (fun u : Real ↦ lVelocity (I := I) (fun v : Real ↦ F v u) 0) r)
        s) s
    exact hZraw
  have hDY := differentiableAt_chartRepAt_lJacobiVelocity_of_squareReparametrization (I := I) S hS T gamma Y s hs ht
    hgamma_sq hY_sq hA_sq hZ
  have hpairRaw := lJacobiPair_squareReparametrization (I := I) S hS T gamma Y s hs ht
    hgamma_sq hY_sq hA_sq hDY hZ (W 0)
  have hpair :
      c * lJacobiPair S T gamma Y (s ^ 2) (W 0) =
        lRegularizedJacobiPair S T (F 0)
          (fun r ↦ lVelocity (I := I) (fun u ↦ F u r) 0) s (W 0) := by
    change c * lJacobiPair S T gamma Y (s ^ 2) (W 0) =
      lRegularizedJacobiPair S T (squareReparametrization gamma)
        (fun r ↦ lVelocity (I := I) (fun u ↦ F u r) 0) s (W 0)
    simpa only [c, F, gamma, Y] using hpairRaw
  have hcurve (u : Real) :
      ContMDiff 𝓘(Real, Real) I (8 : Nat) (f u) := by
    exact (hf : ContMDiff _ _ _ _).comp
      (contMDiff_const.prodMk contMDiff_id)
  have htail :
      c * lEulerPair S T gamma (s ^ 2) DW =
        lRegularizedEulerPair S T (F 0) s
          (covDerivAlong (I := I) (S.base.metric (T - s ^ 2))
            (fun u ↦ F u s) W 0) := by
    change c * lEulerPair S T gamma (s ^ 2) DW =
      lRegularizedEulerPair S T (squareReparametrization gamma) s
        (covDerivAlong (I := I) (S.base.metric (T - s ^ 2))
          (fun u ↦ F u s) W 0)
    simpa only [c] using
      lRegularizedEuler_sq (I := I) S T gamma s DW hs
        (hgamma.mdifferentiableAt (by norm_num))
        (differentiableAt_chartRepAt_lVelocity (I := I) gamma (s ^ 2)
          (hgamma.contMDiffAt.of_le (by norm_num)))
  have hscale (u : Real) :
      c * lEulerPair S T (f u) (s ^ 2) (W u) =
        lRegularizedEulerPair S T (F u) s (W u) := by
    change c * lEulerPair S T (f u) (s ^ 2) (W u) =
      lRegularizedEulerPair S T (squareReparametrization (f u)) s (W u)
    simpa only [c] using
      lRegularizedEuler_sq (I := I) S T (f u) s (W u) hs
        ((hcurve u).mdifferentiableAt (by norm_num))
        (differentiableAt_chartRepAt_lVelocity (I := I) (f u) (s ^ 2)
          ((hcurve u).contMDiffAt.of_le (by norm_num)))
  have hfun :
      (fun u : Real ↦ lRegularizedEulerPair S T (F u) s (W u)) =
        fun u : Real ↦ c * lEulerPair S T (f u) (s ^ 2) (W u) := by
    funext u
    exact (hscale u).symm
  have hscaled : HasDerivAt
      (fun u : Real ↦ c * lEulerPair S T (f u) (s ^ 2) (W u))
      (c * (lJacobiPair S T gamma Y (s ^ 2) (W 0) +
        lEulerPair S T gamma (s ^ 2) DW)) 0 := by
    rw [← hfun]
    simpa only [mul_add, hpair, htail] using hreg
  have hc : c ≠ 0 := by
    exact mul_ne_zero (by norm_num) (pow_ne_zero 2 hs.ne')
  simpa only [← mul_assoc, inv_mul_cancel₀ hc, one_mul, gamma, Y, DW] using
    hscaled.const_mul c⁻¹

omit [InnerProductSpace Real E] in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
theorem hasDerivAt_lEulerPair_variation
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S) (T : Real)
    (f : Real → Real → M) (hf : IsSmoothVariation (I := I) f)
    (tau : Real) (hpos : 0 < tau) (ht : T - tau ∈ D.regular)
    (W : (u : Real) → TangentSpace I (f u tau))
    (hW : DifferentiableAt Real
      (chartRepAt (I := I) (fun u ↦ f u tau) W 0) 0) :
    HasDerivAt
      (fun u : Real ↦ lEulerPair S T (f u) tau (W u))
      (lJacobiPair S T (f 0)
          (fun r ↦ lVelocity (I := I) (fun u ↦ f u r) 0)
          tau (W 0) +
        lEulerPair S T (f 0) tau
          (covDerivAlong (I := I) (S.base.metric (T - tau))
            (fun u ↦ f u tau) W 0))
      0 := by
  generalize hsdef : Real.sqrt tau = s
  have hs : 0 < s := by
    rw [← hsdef]
    exact Real.sqrt_pos.2 hpos
  have hsq : s ^ 2 = tau := by
    rw [← hsdef]
    exact Real.sq_sqrt hpos.le
  cases hsq
  exact hasDerivAt_lEulerPair_variation_at_sq (I := I) S hS T f hf s hs ht W hW

omit [InnerProductSpace Real E] in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
theorem hasDerivAt_lEulerPair_variation_of_hasLEquationAt
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S) (T : Real)
    (f : Real → Real → M) (hf : IsSmoothVariation (I := I) f)
    (tau : Real) (hpos : 0 < tau) (ht : T - tau ∈ D.regular)
    (W : (u : Real) → TangentSpace I (f u tau))
    (hW : DifferentiableAt Real
      (chartRepAt (I := I) (fun u ↦ f u tau) W 0) 0)
    (hgeo : HasLEquationAt S T (f 0) tau) :
    HasDerivAt
      (fun u : Real ↦ lEulerPair S T (f u) tau (W u))
      (lJacobiPair S T (f 0)
        (fun r ↦ lVelocity (I := I) (fun u ↦ f u r) 0)
        tau (W 0))
      0 := by
  have hfull := hasDerivAt_lEulerPair_variation (I := I)
    S hS T f hf tau hpos ht W hW
  have hzero :
      lEulerPair S T (f 0) tau
        (covDerivAlong (I := I) (S.base.metric (T - tau))
          (fun u ↦ f u tau) W 0) = 0 :=
    hgeo.2.2 _
  simpa only [hzero, add_zero] using hfull

omit [InnerProductSpace Real E] in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
theorem hasDerivAt_integral_lEulerPair_variation
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S) (T : Real)
    (f : Real → Real → M) (hf : IsSmoothVariation (I := I) f)
    (a b : Real)
    (hgeo : IsLGeodesic S T (f 0) (Set.uIcc a b)) :
    HasDerivAt
      (fun u : Real =>
        ∫ tau in a..b,
          (-2 * Real.sqrt tau) *
            lEulerPair S T (f u) tau
              (lVelocity (I := I) (fun v : Real => f v tau) u))
      (∫ tau in a..b,
        (-2 * Real.sqrt tau) *
          lJacobiPair S T (f 0)
            (fun r : Real =>
              lVelocity (I := I) (fun u : Real => f u r) 0)
            tau
            (lVelocity (I := I) (fun u : Real => f u tau) 0))
      0 := by
  let U : Set (Real × Real) :=
    {p : Real × Real | 0 < p.2 ∧ T - p.2 ∈ D.regular}
  let F : Real → Real → Real := fun u tau =>
    (-2 * Real.sqrt tau) *
      lEulerPair S T (f u) tau
        (lVelocity (I := I) (fun v : Real => f v tau) u)
  let dF : Real → Real → Real := fun u tau =>
    fderiv Real (fun p : Real × Real => F p.1 p.2) (u, tau) (1, 0)
  let J : Real → Real := fun tau =>
    (-2 * Real.sqrt tau) *
      lJacobiPair S T (f 0)
        (fun r : Real =>
          lVelocity (I := I) (fun u : Real => f u r) 0)
        tau (lVelocity (I := I) (fun u : Real => f u tau) 0)
  have hpos : 0 < min a b :=
    lt_min (hgeo.pos Set.left_mem_uIcc) (hgeo.pos Set.right_mem_uIcc)
  have ht : ∀ tau ∈ Set.uIcc a b, T - tau ∈ D.regular :=
    fun tau htau => hgeo.regular htau
  have hUopen : IsOpen U := by
    change IsOpen
      ({p : Real × Real | 0 < p.2} ∩
        {p : Real × Real | T - p.2 ∈ D.regular})
    exact (isOpen_lt continuous_const continuous_snd).inter
      (D.regular_isOpen.preimage (continuous_const.sub continuous_snd))
  have hFJoint : ContDiffOn Real 1
      (fun p : Real × Real => F p.1 p.2) U := by
    simpa only [F, U] using lEuler_var_c1 S hS T f hf
  have hFContJoint : ContinuousOn
      (fun p : Real × Real => F p.1 p.2) U :=
    hFJoint.continuousOn
  have hfdCont : ContinuousOn
      (fderiv Real (fun p : Real × Real => F p.1 p.2)) U :=
    hFJoint.continuousOn_fderiv_of_isOpen hUopen (by norm_num)
  have hdFJoint : ContinuousOn
      (fun p : Real × Real => dF p.1 p.2) U := by
    simpa only [dF] using hfdCont.clm_apply continuousOn_const
  have hFCont (u : Real) : ContinuousOn (F u) (Set.uIcc a b) := by
    have hmap : ContinuousOn (fun tau : Real => (u, tau))
        (Set.uIcc a b) := continuousOn_const.prodMk continuousOn_id
    apply hFContJoint.comp hmap
    intro tau htau
    exact ⟨lt_of_lt_of_le hpos htau.1, ht tau htau⟩
  have hdFCont (u : Real) : ContinuousOn (dF u) (Set.uIcc a b) := by
    have hmap : ContinuousOn (fun tau : Real => (u, tau))
        (Set.uIcc a b) := continuousOn_const.prodMk continuousOn_id
    apply hdFJoint.comp hmap
    intro tau htau
    exact ⟨lt_of_lt_of_le hpos htau.1, ht tau htau⟩
  have hFDiff : DifferentiableOn Real
      (fun p : Real × Real => F p.1 p.2) U :=
    hFJoint.differentiableOn (by norm_num)
  have hFDeriv (u tau : Real) (htau : tau ∈ Set.uIcc a b) :
      HasDerivAt (fun z : Real => F z tau) (dF u tau) u := by
    have hpU : (u, tau) ∈ U :=
      ⟨lt_of_lt_of_le hpos htau.1, ht tau htau⟩
    have hFAt : DifferentiableAt Real
        (fun p : Real × Real => F p.1 p.2) (u, tau) :=
      (hFDiff (u, tau) hpU).differentiableAt (hUopen.mem_nhds hpU)
    simpa only [dF] using TwoParameterDerivative.hasDerivAt_slice_fst
      (fun z s : Real => F z s) u tau hFAt
  let K : Set (Real × Real) :=
    Set.Icc (-1 : Real) 1 ×ˢ Set.uIcc a b
  have hKcompact : IsCompact K := by
    simpa only [K] using isCompact_Icc.prod isCompact_uIcc
  have hKsub : K ⊆ U := by
    intro p hp
    exact ⟨lt_of_lt_of_le hpos hp.2.1, ht p.2 hp.2⟩
  obtain ⟨C, hC⟩ :=
    hKcompact.bddAbove_image (hdFJoint.mono hKsub).norm
  let C₀ : Real := max C 0
  have hC₀ : ∀ p ∈ K, ‖dF p.1 p.2‖ ≤ C₀ := by
    intro p hp
    exact (hC ⟨p, hp, rfl⟩).trans (le_max_left C 0)
  have hs : Set.Icc (-1 : Real) 1 ∈ 𝓝 (0 : Real) :=
    Icc_mem_nhds (by norm_num) (by norm_num)
  have hFmeas : ∀ᶠ u in 𝓝 (0 : Real),
      AEStronglyMeasurable (F u)
        (MeasureTheory.volume.restrict (Set.uIoc a b)) :=
    Filter.Eventually.of_forall fun u =>
      (hFCont u).aestronglyMeasurable_of_subset_isCompact
        isCompact_uIcc measurableSet_uIoc Set.uIoc_subset_uIcc
  have hFint : IntervalIntegrable (F 0) MeasureTheory.volume a b :=
    (hFCont 0).intervalIntegrable
  have hF'meas : AEStronglyMeasurable (dF 0)
      (MeasureTheory.volume.restrict (Set.uIoc a b)) :=
    (hdFCont 0).aestronglyMeasurable_of_subset_isCompact
      isCompact_uIcc measurableSet_uIoc Set.uIoc_subset_uIcc
  have hbound : ∀ᵐ tau ∂MeasureTheory.volume,
      tau ∈ Set.uIoc a b → ∀ u ∈ Set.Icc (-1 : Real) 1,
        ‖dF u tau‖ ≤ (fun _ : Real => C₀) tau :=
    Filter.Eventually.of_forall fun tau htau u hu =>
      hC₀ (u, tau) ⟨hu, Set.uIoc_subset_uIcc htau⟩
  have hboundInt : IntervalIntegrable (fun _ : Real => C₀)
      MeasureTheory.volume a b :=
    continuousOn_const.intervalIntegrable
  have hdiff : ∀ᵐ tau ∂MeasureTheory.volume,
      tau ∈ Set.uIoc a b → ∀ u ∈ Set.Icc (-1 : Real) 1,
        HasDerivAt (fun z : Real => F z tau) (dF u tau) u :=
    Filter.Eventually.of_forall fun tau htau u _ =>
      hFDeriv u tau (Set.uIoc_subset_uIcc htau)
  have hparam :=
    intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := F) (F' := dF) (x₀ := (0 : Real))
      (s := Set.Icc (-1 : Real) 1) (a := a) (b := b)
      (bound := fun _ : Real => C₀) hs hFmeas hFint hF'meas
      hbound hboundInt hdiff
  have hJEq : Set.EqOn (dF 0) J (Set.uIcc a b) := by
    intro tau htau
    let W : (u : Real) → TangentSpace I (f u tau) := fun u =>
      lVelocity (I := I) (fun v : Real => f v tau) u
    have hslice : ContMDiffAt 𝓘(Real, Real) I 2
        (fun u : Real => f u tau) 0 := by
      have hincl : ContMDiff 𝓘(Real, Real)
          (𝓘(Real, Real).prod 𝓘(Real, Real)) (8 : ℕ)
          (fun u : Real => (u, tau)) :=
        contMDiff_id.prodMk contMDiff_const
      have hcomp := (hf : ContMDiff _ _ (8 : ℕ) _).comp hincl
      exact hcomp.contMDiffAt.of_le (by norm_num)
    have hW : DifferentiableAt Real
        (chartRepAt (I := I) (fun u : Real => f u tau) W 0) 0 := by
      change DifferentiableAt Real
        (chartRepAt (I := I) (fun u : Real ↦ f u tau)
          (fun u : Real ↦ lVelocity (I := I) (fun v : Real ↦ f v tau) u) 0) 0
      exact differentiableAt_chartRepAt_lVelocity (I := I) (fun u : Real ↦ f u tau) 0 hslice
    have hpoint := hasDerivAt_lEulerPair_variation_of_hasLEquationAt (I := I)
      S hS T f hf tau (hgeo.pos htau) (ht tau htau)
      W hW (hgeo.at htau)
    have hweighted : HasDerivAt (fun u : Real => F u tau) (J tau) 0 := by
      simpa only [F, J, W] using
        hpoint.const_mul (-2 * Real.sqrt tau)
    exact (hFDeriv 0 tau htau).unique hweighted
  have hint : (∫ tau in a..b, dF 0 tau) =
      ∫ tau in a..b, J tau :=
    intervalIntegral.integral_congr hJEq
  rw [hint] at hparam
  simpa only [F, J] using hparam.2

omit [InnerProductSpace Real E] in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
theorem lLength_second_variation_eq_integral_lJacobiPair
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S) (T : Real)
    (f : Real → Real → M) (hf : IsSmoothVariation (I := I) f)
    (a b : Real)
    (hgeo : IsLGeodesic S T (f 0) (Set.uIcc a b))
    (hfixa : ∀ u : Real, f u a = f 0 a)
    (hfixb : ∀ u : Real, f u b = f 0 b) :
    HasDerivAt
      (fun u : Real =>
        deriv (fun v : Real =>
          lLength S T (fun tau : Real => f v tau) a b) u)
      (∫ tau in a..b,
        (-2 * Real.sqrt tau) *
          lJacobiPair S T (f 0)
            (fun r : Real =>
              lVelocity (I := I) (fun u : Real => f u r) 0)
            tau
            (lVelocity (I := I) (fun u : Real => f u tau) 0))
      0 := by
  let L : Real → Real := fun u =>
    lLength S T (fun tau : Real => f u tau) a b
  let Eul : Real → Real := fun u =>
    ∫ tau in a..b,
      (-2 * Real.sqrt tau) *
        lEulerPair S T (f u) tau
          (lVelocity (I := I) (fun v : Real => f v tau) u)
  have hpos : 0 < min a b :=
    lt_min (hgeo.pos Set.left_mem_uIcc) (hgeo.pos Set.right_mem_uIcc)
  have ht : ∀ tau ∈ Set.uIcc a b, T - tau ∈ D.regular :=
    fun tau htau => hgeo.regular htau
  have hderivEq (u : Real) : deriv L u = Eul u := by
    let forwardUniqueness : Real → Real → M := fun v tau => f (u + v) tau
    have hfu : IsSmoothVariation (I := I) forwardUniqueness := by
      exact (hf : ContMDiff _ _ (8 : ℕ) _).comp
        ((contMDiff_const.add contMDiff_fst).prodMk contMDiff_snd)
    have hfu0 : forwardUniqueness 0 = f u := by
      funext tau
      simp only [forwardUniqueness, add_zero]
    have hYshift (tau : Real) :
        lVelocity (I := I) (fun v : Real => forwardUniqueness v tau) 0 =
          lVelocity (I := I) (fun v : Real => f v tau) u := by
      simpa only [forwardUniqueness, lVelocity, varFst] using
        varFst_shift (I := I) f hf u tau
    have hYa :
        lVelocity (I := I) (fun v : Real => forwardUniqueness v a) 0 = 0 := by
      have hconst : (fun v : Real => forwardUniqueness v a) = fun _ : Real => f 0 a := by
        funext v
        exact hfixa (u + v)
      rw [hconst]
      simp only [lVelocity, mfderiv_const]
      rfl
    have hYb :
        lVelocity (I := I) (fun v : Real => forwardUniqueness v b) 0 = 0 := by
      have hconst : (fun v : Real => forwardUniqueness v b) = fun _ : Real => f 0 b := by
        funext v
        exact hfixb (u + v)
      rw [hconst]
      simp only [lVelocity, mfderiv_const]
      rfl
    have hshift := lLength_euler S hS T forwardUniqueness hfu a b hpos ht
    rw [hYa, hYb] at hshift
    rw [hfu0] at hshift
    have hshift' : HasDerivAt (fun v : Real => L (u + v)) (Eul u) 0 := by
      simpa [L, Eul, forwardUniqueness, hYshift] using hshift
    have hderiv := hshift'.deriv
    rw [deriv_comp_const_add L u 0, add_zero] at hderiv
    exact hderiv
  have hEul := hasDerivAt_integral_lEulerPair_variation (I := I) S hS T f hf a b hgeo
  have hfun : (fun u : Real => deriv L u) = Eul :=
    funext hderivEq
  rw [hfun]
  simpa only [L, Eul] using hEul

omit [InnerProductSpace Real E] [NeZero (Module.finrank Real E)]
  [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
theorem contDiffOn_two_metric_inner_variation_field
    (S : SolutionOn (I := I) (M := M) D) (T : Real)
    (f : Real → Real → M)
    (hG : MetricFamilySmoothOn (I := I) (M := M) D S.family.metric)
    (hf : IsSmoothVariation (I := I) f) (u : Real) :
    ContDiffOn Real 2
      (fun p : Real × Real =>
        (S.base.metric (T - p.1)).inner (f u p.2)
          (lVelocity (I := I) (fun v : Real => f v p.2) u)
          (lVelocity (I := I) (fun v : Real => f v p.2) u))
      {p : Real × Real | T - p.1 ∈ D.regular} := by
  have hswap : IsSmoothVariation (I := I)
      (fun a b : Real => f b a) := by
    exact (hf : ContMDiff _ _ _ _).comp
      (contMDiff_snd.prodMk contMDiff_fst)
  have hYone : ContMDiff 𝓘(Real, Real) (I.prod 𝓘(Real, E)) (7 : ℕ)
      (fun tau : Real =>
        (TotalSpace.mk' E (E := TangentSpace I) (f u tau)
          (lVelocity (I := I) (fun v : Real => f v tau) u) :
            TangentBundle I M)) := by
    have hbase := velocity_totalSpace_contMDiff
      (I := I) (M := M) (fun a b : Real => f b a) hswap
    have hcomp := hbase.comp
      (contMDiff_id.prodMk contMDiff_const : ContMDiff 𝓘(Real, Real)
        (𝓘(Real, Real).prod 𝓘(Real, Real)) (7 : ℕ)
        (fun tau : Real => (tau, u)))
    simpa only [lVelocity, Function.comp_def, id_eq] using hcomp
  have hYall : ContMDiff
      (𝓘(Real, Real).prod 𝓘(Real, Real)) (I.prod 𝓘(Real, E)) (7 : ℕ)
      (fun p : Real × Real =>
        (TotalSpace.mk' E (E := TangentSpace I) (f u p.2)
          (lVelocity (I := I) (fun v : Real => f v p.2) u) :
            TangentBundle I M)) := by
    have hcomp := hYone.comp
      (contMDiff_snd : ContMDiff
        (𝓘(Real, Real).prod 𝓘(Real, Real)) 𝓘(Real, Real) (7 : ℕ)
        (fun p : Real × Real => p.2))
    simpa only [Function.comp_def] using hcomp
  have hbaseAll : ContMDiff
      (𝓘(Real, Real).prod 𝓘(Real, Real)) I (8 : ℕ)
      (fun p : Real × Real => f u p.2) := by
    exact (hf : ContMDiff _ _ (8 : ℕ) _).comp
      (contMDiff_const.prodMk contMDiff_snd)
  intro p hp
  have hbaseAt : ContMDiffAt
      (𝓘(Real, Real).prod 𝓘(Real, Real)) I (2 : WithTop ℕ∞)
      (fun q : Real × Real => f u q.2) p :=
    hbaseAll.contMDiffAt.of_le (by norm_num)
  have harg : ContMDiffAt
      (𝓘(Real, Real).prod 𝓘(Real, Real))
      (𝓘(Real, Real).prod I) (2 : WithTop ℕ∞)
      (fun q : Real × Real => (T - q.1, f u q.2)) p :=
    (contMDiffAt_const.sub contMDiffAt_fst).prodMk hbaseAt
  have hmetric₀ := hG.metricCLMSmoothAt
    (t := T - p.1) (x := f u p.2) (D.regular_isOpen.mem_nhds hp)
  have hmetric : ContMDiffAt
      (𝓘(Real, Real).prod 𝓘(Real, Real))
      (I.prod 𝓘(Real, E →L[Real] E →L[Real] Real)) (2 : WithTop ℕ∞)
      (fun q : Real × Real =>
        TotalSpace.mk' (E →L[Real] E →L[Real] Real)
          (E := fun y => TangentSpace I y →L[Real]
            TangentSpace I y →L[Real] Real)
          (f u q.2) ((S.base.metric (T - q.1)).inner (f u q.2))) p := by
    simpa only [SolutionOn.family_metric, Function.comp_def] using
      (hmetric₀.of_le (by
        change (↑(2 : ENat) : WithTop ENat) ≤ ↑(⊤ : ENat)
        exact WithTop.coe_le_coe.mpr le_top)).comp p harg
  have hY : ContMDiffAt
      (𝓘(Real, Real).prod 𝓘(Real, Real)) (I.prod 𝓘(Real, E))
      (2 : WithTop ℕ∞)
      (fun q : Real × Real =>
        (TotalSpace.mk' E (E := TangentSpace I) (f u q.2)
          (lVelocity (I := I) (fun v : Real => f v q.2) u) :
            TangentBundle I M)) p :=
    hYall.contMDiffAt.of_le (by norm_num)
  have htotal := ContMDiffAt.clm_bundle_apply₂
    (E₁ := fun y : M => TangentSpace I y)
    (E₂ := fun y : M => TangentSpace I y)
    (E₃ := fun _ : M => Real) hmetric hY hY
  have hscalar : ContMDiffAt
      (𝓘(Real, Real).prod 𝓘(Real, Real)) 𝓘(Real, Real)
      (2 : WithTop ℕ∞)
      (fun q : Real × Real =>
        (S.base.metric (T - q.1)).inner (f u q.2)
          (lVelocity (I := I) (fun v : Real => f v q.2) u)
          (lVelocity (I := I) (fun v : Real => f v q.2) u)) p := by
    rw [Bundle.contMDiffAt_totalSpace] at htotal
    convert htotal.2 using 1 ; rfl
  have hcd : ContDiffAt Real 2
      (fun q : Real × Real =>
        (S.base.metric (T - q.1)).inner (f u q.2)
          (lVelocity (I := I) (fun v : Real => f v q.2) u)
          (lVelocity (I := I) (fun v : Real => f v q.2) u)) p := by
    rw [← contMDiffAt_iff_contDiffAt, modelWithCornersSelf_prod,
      ← chartedSpaceSelf_prod]
    exact hscalar
  exact hcd.contDiffWithinAt

omit [InnerProductSpace Real E] [NeZero (Module.finrank Real E)]
  [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private theorem lVarNorm_c2
    (S : SolutionOn (I := I) (M := M) D) (T : Real)
    (f : Real → Real → M)
    (hG : MetricFamilySmoothOn (I := I) (M := M) D S.family.metric)
    (hf : IsSmoothVariation (I := I) f) (u : Real) :
    ContDiffOn Real 2
      (fun tau : Real =>
        (S.base.metric (T - tau)).inner (f u tau)
          (lVelocity (I := I) (fun v : Real => f v tau) u)
          (lVelocity (I := I) (fun v : Real => f v tau) u))
      {tau : Real | T - tau ∈ D.regular} := by
  let V : Set Real := {tau : Real | T - tau ∈ D.regular}
  let Q : Real × Real → Real := fun p =>
    (S.base.metric (T - p.1)).inner (f u p.2)
      (lVelocity (I := I) (fun v : Real => f v p.2) u)
      (lVelocity (I := I) (fun v : Real => f v p.2) u)
  have hQ : ContDiffOn Real 2 Q
      {p : Real × Real | T - p.1 ∈ D.regular} := by
    simpa only [Q] using contDiffOn_two_metric_inner_variation_field S T f hG hf u
  have hdiag : ContDiffOn Real 2
      (fun tau : Real => (tau, tau)) V :=
    contDiffOn_id.prodMk contDiffOn_id
  have hout := hQ.comp hdiag (fun tau htau => htau)
  simpa only [Q, V, Function.comp_def] using hout

omit [InnerProductSpace Real E] [NeZero (Module.finrank Real E)]
  [I.Boundaryless] [SigmaCompactSpace M] in
private theorem lVarRicci_c1
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S) (T : Real)
    (f : Real → Real → M) (hf : IsSmoothVariation (I := I) f)
    (u : Real) :
    ContDiffOn Real 1
      (fun tau : Real =>
        S.ricciAt (T - tau) (f u tau)
          (vec2
            (lVelocity (I := I) (fun v : Real => f v tau) u)
            (lVelocity (I := I) (fun v : Real => f v tau) u)))
      {tau : Real | T - tau ∈ D.regular} := by
  let V : Set Real := {tau : Real | T - tau ∈ D.regular}
  let W : Set (Real × Real) :=
    {p : Real × Real | T - p.1 ∈ D.regular}
  let Q : Real × Real → Real := fun p =>
    (S.base.metric (T - p.1)).inner (f u p.2)
      (lVelocity (I := I) (fun v : Real => f v p.2) u)
      (lVelocity (I := I) (fun v : Real => f v p.2) u)
  let dQ : Real × Real → Real := fun p =>
    fderiv Real Q p (1, 0)
  let raw : Real → Real := fun tau => dQ (tau, tau) / 2
  let ric : Real → Real := fun tau =>
    S.ricciAt (T - tau) (f u tau)
      (vec2
        (lVelocity (I := I) (fun v : Real => f v tau) u)
        (lVelocity (I := I) (fun v : Real => f v tau) u))
  have hWopen : IsOpen W :=
    D.regular_isOpen.preimage (continuous_const.sub continuous_fst)
  have hQ2 : ContDiffOn Real 2 Q W := by
    simpa only [Q, W] using
      contDiffOn_two_metric_inner_variation_field S T f hS.smoothMetric hf u
  have hdQ : ContDiffOn Real 1 dQ W := by
    have hfd : ContDiffOn Real 1 (fderiv Real Q) W :=
      hQ2.fderiv_of_isOpen hWopen (by norm_num)
    simpa only [dQ] using hfd.clm_apply contDiffOn_const
  have hdiag : ContDiffOn Real 1 (fun tau : Real => (tau, tau)) V :=
    contDiffOn_id.prodMk contDiffOn_id
  have hdDiag : ContDiffOn Real 1 (fun tau : Real => dQ (tau, tau)) V :=
    hdQ.comp hdiag (fun tau htau => htau)
  have hraw : ContDiffOn Real 1 raw V := by
    simpa only [raw] using hdDiag.div_const 2
  have hQDiff : DifferentiableOn Real Q W :=
    hQ2.differentiableOn (by norm_num)
  have heq : Set.EqOn ric raw V := by
    intro tau htau
    have hpW : (tau, tau) ∈ W := htau
    have hQAt : DifferentiableAt Real Q (tau, tau) :=
      (hQDiff (tau, tau) hpW).differentiableAt
        (hWopen.mem_nhds hpW)
    have hslice : HasDerivAt
        (fun s : Real => Q (s, tau)) (dQ (tau, tau)) tau := by
      simpa only [dQ] using TwoParameterDerivative.hasDerivAt_slice_fst
        (fun s r : Real => Q (s, r)) tau tau hQAt
    let Y : TangentSpace I (f u tau) :=
      lVelocity (I := I) (fun v : Real => f v tau) u
    have hmetric := metricDerivAt (I := I) S hS
      (⟨T - tau, htau⟩ :
        DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D)
      (f u tau) Y Y
    have hsub := (hasDerivAt_id (x := tau)).const_sub T
    have htime := hmetric.comp tau hsub
    have htimeQ : HasDerivAt (fun s : Real => Q (s, tau))
        (2 * S.ricciAt (T - tau) (f u tau) (vec2 Y Y)) tau := by
      simpa only [Q, Y, SolutionOn.family_metric, Function.comp_def,
        id_eq, mul_neg, neg_mul, neg_neg, mul_one] using htime
    have hdQEq :
        dQ (tau, tau) =
          2 * S.ricciAt (T - tau) (f u tau) (vec2 Y Y) :=
      hslice.unique htimeQ
    dsimp only [ric, raw]
    rw [hdQEq]
    ring
  have hout : ContDiffOn Real 1 ric V :=
    hraw.congr (fun tau htau => heq htau)
  simpa only [ric, V] using hout

omit [InnerProductSpace Real E] in
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
theorem differentiableAt_chartRepAt_lJacobiVelocity_variation_field
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S) (T : Real)
    (f : Real → Real → M) (hf : IsSmoothVariation (I := I) f)
    (tau : Real) (hpos : 0 < tau) (ht : T - tau ∈ D.regular) :
    DifferentiableAt Real
      (chartRepAt (I := I) (f 0)
        (lJacobiVelocity S T (f 0)
          (fun r : Real =>
            lVelocity (I := I) (fun u : Real => f u r) 0)) tau) tau := by
  let s : Real := Real.sqrt tau
  let F : Real → Real → M := fun u r => f u (r ^ 2)
  let gamma : Real → M := f 0
  let Y : (r : Real) → TangentSpace I (gamma r) := fun r =>
    lVelocity (I := I) (fun u : Real => f u r) 0
  have hs : 0 < s := Real.sqrt_pos.2 hpos
  have hsq : s ^ 2 = tau := Real.sq_sqrt hpos.le
  have ht_sq : T - s ^ 2 ∈ D.regular := by
    simpa only [hsq] using ht
  have hF : IsSmoothVariation (I := I) F := by
    exact (hf : ContMDiff _ _ (8 : ℕ) _).comp
      (contMDiff_fst.prodMk (contMDiff_snd.pow 2))
  have hgamma : ContMDiff 𝓘(Real, Real) I (8 : ℕ) gamma := by
    exact (hf : ContMDiff _ _ (8 : ℕ) _).comp
      (contMDiff_const.prodMk contMDiff_id)
  have hgamma_sq : ∀ᶠ r in nhds s,
      MDifferentiableAt 𝓘(Real, Real) I gamma (r ^ 2) :=
    Filter.Eventually.of_forall (fun _ =>
      hgamma.mdifferentiableAt (by norm_num))
  have hY_sq : ∀ᶠ r in nhds s,
      DifferentiableAt Real
        (chartRepAt (I := I) gamma Y (r ^ 2)) (r ^ 2) := by
    apply Filter.Eventually.of_forall
    intro r
    simpa only [gamma, Y, lVelocity, varFst] using
      variationField_chartRep_differentiableAt
        (I := I) f hf (r ^ 2)
  have hF0 : ContMDiff 𝓘(Real, Real) I (8 : ℕ) (F 0) := by
    exact (hF : ContMDiff _ _ (8 : ℕ) _).comp
      (contMDiff_const.prodMk contMDiff_id)
  have hF02 : ContMDiffAt 𝓘(Real, Real) I 2 (F 0) s :=
    hF0.contMDiffAt.of_le (by norm_num)
  have hA : DifferentiableAt Real
      (chartRepAt (I := I) (F 0)
        (fun r : Real => lVelocity (I := I) (F 0) r) s) s := by
    exact differentiableAt_chartRepAt_lVelocity (I := I) (F 0) s hF02
  have hA_sq : DifferentiableAt Real
      (chartRepAt (I := I) (squareReparametrization gamma)
        (fun r : Real ↦ lVelocity (I := I) (squareReparametrization gamma) r) s) s := by
    change DifferentiableAt Real
      (chartRepAt (I := I) (F 0)
        (fun r : Real ↦ lVelocity (I := I) (F 0) r) s) s
    exact hA
  rcases lRegularizedVar_regularity (I := I) S T s F hF with ⟨_, _, hZraw⟩
  have hZ : DifferentiableAt Real
      (chartRepAt (I := I) (squareReparametrization gamma)
        (fun r : Real =>
          covDerivAlong (I := I) (S.base.metric (T - s ^ 2))
            (squareReparametrization gamma) (fun u : Real => Y (u ^ 2)) r) s) s := by
    change DifferentiableAt Real
      (chartRepAt (I := I) (F 0)
        (fun r : Real ↦ covDerivAlong (I := I)
          (S.base.metric (T - s ^ 2)) (F 0)
          (fun u : Real ↦ lVelocity (I := I) (fun v : Real ↦ F v u) 0) r)
        s) s
    exact hZraw
  have hout := differentiableAt_chartRepAt_lJacobiVelocity_of_squareReparametrization (I := I) S hS T gamma Y s hs ht_sq
    hgamma_sq hY_sq hA_sq hZ
  simpa only [gamma, Y, hsq] using hout

omit [InnerProductSpace Real E] [NeZero (Module.finrank Real E)]
  [SigmaCompactSpace M] in
theorem contDiffOn_one_metric_inner_lJacobiVelocity_variation_field
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S) (T : Real)
    (f : Real → Real → M) (hf : IsSmoothVariation (I := I) f)
    (u : Real) :
    ContDiffOn Real 1
      (fun tau : Real =>
        (S.base.metric (T - tau)).inner (f u tau)
          (lJacobiVelocity S T (f u)
            (fun r : Real =>
              lVelocity (I := I) (fun v : Real => f v r) u) tau)
          (lVelocity (I := I) (fun v : Real => f v tau) u))
      {tau : Real | T - tau ∈ D.regular} := by
  let V : Set Real := {tau : Real | T - tau ∈ D.regular}
  let gamma : Real → M := f u
  let Y : ∀ tau, TangentSpace I (gamma tau) := fun tau =>
    lVelocity (I := I) (fun v : Real => f v tau) u
  let N : Real → Real := fun tau =>
    (S.base.metric (T - tau)).inner (gamma tau) (Y tau) (Y tau)
  let dN : Real → Real := fun tau => fderiv Real N tau 1
  let R : Real → Real := fun tau =>
    S.ricciAt (T - tau) (gamma tau) (vec2 (Y tau) (Y tau))
  let raw : Real → Real := fun tau => (dN tau - 2 * R tau) / 2
  let inner : Real → Real := fun tau =>
    (S.base.metric (T - tau)).inner (gamma tau)
      (lJacobiVelocity S T gamma Y tau) (Y tau)
  have hVopen : IsOpen V :=
    D.regular_isOpen.preimage (continuous_const.sub continuous_id)
  have hN2 : ContDiffOn Real 2 N V := by
    simpa only [N, gamma, Y, V] using
      lVarNorm_c2 S T f hS.smoothMetric hf u
  have hdN : ContDiffOn Real 1 dN V := by
    have hfd : ContDiffOn Real 1 (fderiv Real N) V :=
      hN2.fderiv_of_isOpen hVopen (by norm_num)
    simpa only [dN] using hfd.clm_apply contDiffOn_const
  have hR : ContDiffOn Real 1 R V := by
    simpa only [R, gamma, Y, V] using lVarRicci_c1 S hS T f hf u
  have hraw : ContDiffOn Real 1 raw V := by
    simpa only [raw] using (hdN.sub (contDiffOn_const.mul hR)).div_const 2
  have hNDiff : DifferentiableOn Real N V :=
    hN2.differentiableOn (by norm_num)
  have heq : Set.EqOn inner raw V := by
    intro tau htau
    have hNAt : DifferentiableAt Real N tau :=
      (hNDiff tau htau).differentiableAt (hVopen.mem_nhds htau)
    have hNderiv : HasDerivAt N (dN tau) tau := by
      simpa only [dN] using hNAt.hasFDerivAt.hasDerivAt
    have hgamma : MDifferentiableAt 𝓘(Real, Real) I gamma tau := by
      have hcurve : ContMDiff 𝓘(Real, Real) I (8 : ℕ) gamma := by
        exact (hf : ContMDiff _ _ (8 : ℕ) _).comp
          (contMDiff_const.prodMk contMDiff_id)
      exact hcurve.mdifferentiableAt (by norm_num)
    let forwardUniqueness : Real → Real → M := fun a r => f (u + a) r
    have hfu : IsSmoothVariation (I := I) forwardUniqueness := by
      exact (hf : ContMDiff _ _ (8 : ℕ) _).comp
        ((contMDiff_const.add contMDiff_fst).prodMk contMDiff_snd)
    have hfu0 : forwardUniqueness 0 = gamma := by
      funext r
      simp only [forwardUniqueness, gamma, add_zero]
    have hYshift (r : Real) :
        lVelocity (I := I) (fun a : Real => forwardUniqueness a r) 0 = Y r := by
      simpa only [forwardUniqueness, Y, lVelocity, varFst] using
        varFst_shift (I := I) f hf u r
    have hYfun :
        (fun r : Real =>
          lVelocity (I := I) (fun a : Real => forwardUniqueness a r) 0) = Y :=
      funext hYshift
    have hY : DifferentiableAt Real
        (chartRepAt (I := I) gamma Y tau) tau := by
      have hout : DifferentiableAt Real
          (chartRepAt (I := I) (forwardUniqueness 0)
            (fun r : Real =>
              lVelocity (I := I) (fun a : Real => forwardUniqueness a r) 0) tau) tau := by
        simpa only [lVelocity, chartRepAt_apply] using
          variationField_chartRep_differentiableAt
            (I := I) forwardUniqueness hfu tau
      rw [hfu0, hYfun] at hout
      exact hout
    have hinner := lInner_deriv S hS T gamma Y Y tau htau
      hgamma hY hY
    have hdNEq :
        dN tau =
          ((S.base.metric (T - tau)).inner (gamma tau)
              (lJacobiVelocity S T gamma Y tau) (Y tau) +
            (S.base.metric (T - tau)).inner (gamma tau)
              (Y tau) (lJacobiVelocity S T gamma Y tau)) +
            2 * R tau := by
      exact hNderiv.unique (by
        simpa only [N, R, lJacobiVelocity] using hinner)
    have hsymm :
        (S.base.metric (T - tau)).inner (gamma tau)
            (Y tau) (lJacobiVelocity S T gamma Y tau) =
          (S.base.metric (T - tau)).inner (gamma tau)
            (lJacobiVelocity S T gamma Y tau) (Y tau) :=
      (S.base.metric (T - tau)).symm _ _ _
    dsimp only [inner, raw]
    rw [hdNEq, hsymm]
    ring
  have hout : ContDiffOn Real 1 inner V :=
    hraw.congr (fun tau htau => heq htau)
  simpa only [inner, gamma, Y, V] using hout

end normedSpaceCompatibility

end DifferentialGeometry.PDE.RicciFlow.Perelman
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Variation/Second/Regularity.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Index/Basic.lean ======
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
open MeasureTheory

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
  [InnerProductSpace Real E] [FiniteDimensional Real E]
  [NeZero (Module.finrank Real E)]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
variable {D : RealTimeInterval}

noncomputable def lIndexIntegrand
    (S : SolutionOn (I := I) (M := M) D) (T : Real)
    (gamma : Real → M)
    (Y W : ∀ tau, TangentSpace I (gamma tau)) (tau : Real) : Real :=
  let t := T - tau
  let g := S.base.metric t
  let cov := S.base.connection t
  let X := lVelocity (I := I) gamma tau
  let DY := lJacobiVelocity S T gamma Y tau
  let DW := lJacobiVelocity S T gamma W tau
  let dRic := totalNabla0SFun (𝕜 := Real) (I := I)
    2 cov (S.ricci t) (gamma tau)
  Real.sqrt tau *
    (g.inner (gamma tau) DY DW -
      S.base.rm04 t (gamma tau) (vec4 (Y tau) X X (W tau)) +
      (1 / 2 : Real) *
        hessianSec (I := I) cov (metricCov_smooth (I := I) g)
          (S.scalar t) (scalarSmoothOfSolution (I := I) S t) (gamma tau)
          (vec2 (Y tau) (W tau)) +
      dRic (vec3 X (Y tau) (W tau)) -
      dRic (vec3 (Y tau) X (W tau)) -
      dRic (vec3 (W tau) X (Y tau)))

omit [InnerProductSpace Real E] [NeZero (Module.finrank Real E)]
  [I.Boundaryless] in
omit [SigmaCompactSpace M] in
theorem lIndexIntegrand_symm
    (S : SolutionOn (I := I) (M := M) D) (T : Real)
    (gamma : Real → M)
    (Y W : ∀ tau, TangentSpace I (gamma tau)) (tau : Real) :
    lIndexIntegrand S T gamma Y W tau =
      lIndexIntegrand S T gamma W Y tau := by
  let t := T - tau
  let g := S.base.metric t
  let x := gamma tau
  let X := lVelocity (I := I) gamma tau
  let DY := lJacobiVelocity S T gamma Y tau
  let DW := lJacobiVelocity S T gamma W tau
  let dRic := totalNabla0SFun (𝕜 := Real) (I := I)
    2 (S.base.connection t) (S.ricci t) x
  have hinner : g.inner x DY DW = g.inner x DW DY :=
    g.symm x DY DW
  have hreal : rm04RealizesConnection (I := I) g
      (leviCivitaConnectionOfMetric (I := I) g) (S.base.rm04 t) := by
    change rm04RealizesConnection (I := I) g
      (leviCivitaConnectionOfMetric (I := I) g)
      (metricRm04 (I := I) (M := M) g)
    rw [show metricRm04 (I := I) (M := M) g =
      (metricCurvatureSections (I := I) (M := M) g).rm04 by rfl]
    exact (metricCurvatureSections (I := I) (M := M) g).rm04Realizes
  have hpair :=
    rm04PairSymmAt_of_leviCivita_realizes
      (I := I) g (S.base.rm04 t) hreal (x := x)
  have hinput :=
    rm04InputSkewAt_of_leviCivita_realizes
      (I := I) g (S.base.rm04 t) hreal (x := x)
  have houtput :=
    rm04OutputSkewAt_of_leviCivita_realizes
      (I := I) g (S.base.rm04 t) hreal (x := x)
  have hcurv :
      S.base.rm04 t x (vec4 (Y tau) X X (W tau)) =
        S.base.rm04 t x (vec4 (W tau) X X (Y tau)) := by
    linarith [hpair (Y tau) X X (W tau),
      hinput (W tau) X (Y tau) X,
      houtput (W tau) X (Y tau) X]
  have hhess :
      hessianSec (I := I) (S.base.connection t)
          (metricCov_smooth (I := I) g)
          (S.scalar t) (scalarSmoothOfSolution (I := I) S t) x
          (vec2 (Y tau) (W tau)) =
        hessianSec (I := I) (S.base.connection t)
          (metricCov_smooth (I := I) g)
          (S.scalar t) (scalarSmoothOfSolution (I := I) S t) x
          (vec2 (W tau) (Y tau)) := by
    simpa only [g, t, SolutionFamily.connection] using
      DifferentialGeometry.Geometry.Connection.hessSymm
        (I := I) (M := M) g (S.scalar t)
        (scalarSmoothOfSolution (I := I) S t) (Y tau) (W tau)
  have hdRic :
      dRic (vec3 X (Y tau) (W tau)) =
        dRic (vec3 X (W tau) (Y tau)) := by
    simpa only [dRic, g, t, x, SolutionFamily.connection,
      SolutionFamily.ricci, SolutionOn.ricci, metricCov] using
      DifferentialGeometry.Geometry.Curvature.metricNablaSymm
        (I := I) (M := M) g x X (Y tau) (W tau)
  simp only [lIndexIntegrand]
  rw [hinner, hcurv, hhess, hdRic]
  ring

omit [InnerProductSpace Real E] [NeZero (Module.finrank Real E)]
  [I.Boundaryless]
  [SigmaCompactSpace M] in
theorem lIndexIntegrand_self
    (S : SolutionOn (I := I) (M := M) D) (T : Real)
    (gamma : Real → M) (Y : ∀ tau, TangentSpace I (gamma tau))
    (tau : Real) :
    lIndexIntegrand S T gamma Y Y tau =
      let t := T - tau
      let g := S.base.metric t
      let cov := S.base.connection t
      let X := lVelocity (I := I) gamma tau
      let DY := lJacobiVelocity S T gamma Y tau
      let dRic := totalNabla0SFun (𝕜 := Real) (I := I)
        2 cov (S.ricci t) (gamma tau)
      Real.sqrt tau *
        (g.inner (gamma tau) DY DY -
          S.base.rm04 t (gamma tau) (vec4 (Y tau) X X (Y tau)) +
          (1 / 2 : Real) *
            hessianSec (I := I) cov (metricCov_smooth (I := I) g)
              (S.scalar t) (scalarSmoothOfSolution (I := I) S t) (gamma tau)
              (vec2 (Y tau) (Y tau)) +
          dRic (vec3 X (Y tau) (Y tau)) -
          2 * dRic (vec3 (Y tau) X (Y tau))) := by
  simp only [lIndexIntegrand]
  ring

omit [InnerProductSpace Real E] [NeZero (Module.finrank Real E)]
  [I.Boundaryless] [SigmaCompactSpace M] in
theorem lIndex_balance
    (S : SolutionOn (I := I) (M := M) D) (T : Real)
    (gamma : Real → M) (Y W : ∀ tau, TangentSpace I (gamma tau))
    (tau : Real) (hpos : 0 < tau) :
    2 * lIndexIntegrand S T gamma Y W tau +
        2 * (Real.sqrt tau * lJacobiPair S T gamma Y tau (W tau)) =
      (2 * Real.sqrt tau) *
          (((S.base.metric (T - tau)).inner (gamma tau)
              (covDerivAlong (I := I) (S.base.metric (T - tau)) gamma
                (lJacobiVelocity S T gamma Y) tau) (W tau) +
            (S.base.metric (T - tau)).inner (gamma tau)
              (lJacobiVelocity S T gamma Y tau)
              (lJacobiVelocity S T gamma W tau)) +
            2 * S.ricciAt (T - tau) (gamma tau)
              (vec2 (lJacobiVelocity S T gamma Y tau) (W tau))) +
        (1 / Real.sqrt tau) *
          (S.base.metric (T - tau)).inner (gamma tau)
            (lJacobiVelocity S T gamma Y tau) (W tau) := by
  have hsqrt_ne : Real.sqrt tau ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.2 hpos)
  simp only [lIndexIntegrand, lJacobiPair, lJacobiVelocity]
  field_simp [hsqrt_ne, ne_of_gt hpos]
  rw [Real.sq_sqrt hpos.le]
  ring

noncomputable def lIndex
    (S : SolutionOn (I := I) (M := M) D) (T : Real)
    (gamma : Real → M) (Y W : ∀ tau, TangentSpace I (gamma tau))
    (a b : Real) : Real :=
  ∫ tau in a..b, lIndexIntegrand S T gamma Y W tau

omit [InnerProductSpace Real E] [NeZero (Module.finrank Real E)]
  [I.Boundaryless] in
omit [SigmaCompactSpace M] in
theorem lIndex_symm
    (S : SolutionOn (I := I) (M := M) D) (T : Real)
    (gamma : Real → M)
    (Y W : ∀ tau, TangentSpace I (gamma tau)) (a b : Real) :
    lIndex S T gamma Y W a b =
      lIndex S T gamma W Y a b := by
  apply intervalIntegral.integral_congr
  intro tau _
  exact lIndexIntegrand_symm (I := I) S T gamma Y W tau

omit [InnerProductSpace Real E] [NeZero (Module.finrank Real E)]
  [I.Boundaryless]
  [SigmaCompactSpace M] in
@[simp] theorem lIndex_self
    (S : SolutionOn (I := I) (M := M) D) (T : Real)
    (gamma : Real → M) (Y W : ∀ tau, TangentSpace I (gamma tau))
    (a : Real) :
    lIndex S T gamma Y W a a = 0 := by
  simp [lIndex]

omit [InnerProductSpace Real E] [NeZero (Module.finrank Real E)]
  [I.Boundaryless]
  [SigmaCompactSpace M] in
theorem lIndex_add_adjacent
    (S : SolutionOn (I := I) (M := M) D) (T : Real)
    (gamma : Real → M) (Y W : ∀ tau, TangentSpace I (gamma tau))
    (a b c : Real)
    (hab : IntervalIntegrable (lIndexIntegrand S T gamma Y W)
      MeasureTheory.volume a b)
    (hbc : IntervalIntegrable (lIndexIntegrand S T gamma Y W)
      MeasureTheory.volume b c) :
    lIndex S T gamma Y W a b + lIndex S T gamma Y W b c =
      lIndex S T gamma Y W a c := by
  simpa [lIndex] using intervalIntegral.integral_add_adjacent_intervals hab hbc

omit [InnerProductSpace Real E] [NeZero (Module.finrank Real E)]
  [SigmaCompactSpace M] in
theorem lIndex_green
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn (I := I) S)
    (T : Real) (gamma : Real → M)
    (Y W : ∀ tau, TangentSpace I (gamma tau)) (a b : Real)
    (hpos : 0 < min a b)
    (ht : ∀ tau ∈ Set.uIcc a b, T - tau ∈ D.regular)
    (hgamma : ∀ tau ∈ Set.uIcc a b,
      MDifferentiableAt 𝓘(Real, Real) I gamma tau)
    (hDY : ∀ tau ∈ Set.uIcc a b,
      DifferentiableAt Real
        (chartRepAt (I := I) gamma (lJacobiVelocity S T gamma Y) tau) tau)
    (hW : ∀ tau ∈ Set.uIcc a b,
      DifferentiableAt Real (chartRepAt (I := I) gamma W tau) tau)
    (hPint : IntervalIntegrable
      (fun tau : Real ↦
        ((S.base.metric (T - tau)).inner (gamma tau)
            (covDerivAlong (I := I) (S.base.metric (T - tau)) gamma
              (lJacobiVelocity S T gamma Y) tau) (W tau) +
          (S.base.metric (T - tau)).inner (gamma tau)
            (lJacobiVelocity S T gamma Y tau)
            (lJacobiVelocity S T gamma W tau)) +
          2 * S.ricciAt (T - tau) (gamma tau)
            (vec2 (lJacobiVelocity S T gamma Y tau) (W tau)))
      MeasureTheory.volume a b)
    (hJint : IntervalIntegrable
      (fun tau : Real ↦ Real.sqrt tau * lJacobiPair S T gamma Y tau (W tau))
      MeasureTheory.volume a b)
    (hIint : IntervalIntegrable (lIndexIntegrand S T gamma Y W)
      MeasureTheory.volume a b) :
    lIndex S T gamma Y W a b =
      Real.sqrt b * (S.base.metric (T - b)).inner (gamma b)
          (lJacobiVelocity S T gamma Y b) (W b) -
        Real.sqrt a * (S.base.metric (T - a)).inner (gamma a)
          (lJacobiVelocity S T gamma Y a) (W a) -
        ∫ tau in a..b,
          Real.sqrt tau * lJacobiPair S T gamma Y tau (W tau) := by
  let DY : ∀ tau, TangentSpace I (gamma tau) := lJacobiVelocity S T gamma Y
  let U : Real → Real := fun tau ↦
    (S.base.metric (T - tau)).inner (gamma tau) (DY tau) (W tau)
  let P : Real → Real := fun tau ↦
    ((S.base.metric (T - tau)).inner (gamma tau)
        (covDerivAlong (I := I) (S.base.metric (T - tau)) gamma DY tau)
        (W tau) +
      (S.base.metric (T - tau)).inner (gamma tau) (DY tau)
        (lJacobiVelocity S T gamma W tau)) +
      2 * S.ricciAt (T - tau) (gamma tau) (vec2 (DY tau) (W tau))
  let Q : Real → Real := fun tau ↦ (1 / Real.sqrt tau) * U tau
  let J : Real → Real := fun tau ↦
    Real.sqrt tau * lJacobiPair S T gamma Y tau (W tau)
  let G : Real → Real := lIndexIntegrand S T gamma Y W
  let B : Real :=
    Real.sqrt b * U b - Real.sqrt a * U a
  have hP : IntervalIntegrable P MeasureTheory.volume a b := by
    simpa only [P, DY, lJacobiVelocity] using hPint
  have hPw : IntervalIntegrable
      (fun tau : Real ↦ (2 * Real.sqrt tau) * P tau)
      MeasureTheory.volume a b :=
    hP.continuousOn_mul (continuousOn_const.mul continuousOn_id.sqrt)
  have hUcont : ContinuousOn U (Set.uIcc a b) := by
    intro tau htau
    simpa only [U, DY] using
      (lInner_deriv S hS T gamma DY W tau (ht tau htau)
        (hgamma tau htau) (hDY tau htau) (hW tau htau)).continuousAt.continuousWithinAt
  have hInvcont : ContinuousOn (fun tau : Real ↦ 1 / Real.sqrt tau)
      (Set.uIcc a b) :=
    continuousOn_const.div continuousOn_id.sqrt (fun tau htau ↦
      ne_of_gt (Real.sqrt_pos.2 (lt_of_lt_of_le hpos htau.1)))
  have hQ : IntervalIntegrable Q MeasureTheory.volume a b := by
    exact (hInvcont.mul hUcont).intervalIntegrable
  have hG : IntervalIntegrable G MeasureTheory.volume a b := by
    simpa only [G] using hIint
  have hJ : IntervalIntegrable J MeasureTheory.volume a b := by
    simpa only [J] using hJint
  have hparts :
      (∫ tau in a..b, (2 * Real.sqrt tau) * P tau) =
        2 * B - ∫ tau in a..b, Q tau := by
    have hraw := lInner_parts S hS T gamma DY W a b hpos ht hgamma hDY hW hP
    simp only [P, Q, U, B, DY, lJacobiVelocity] at hraw ⊢
    linarith
  have hpoint : ∀ tau ∈ Set.uIcc a b,
      2 * G tau + 2 * J tau =
        (2 * Real.sqrt tau) * P tau + Q tau := by
    intro tau htau
    simpa only [G, J, P, Q, U, DY] using
      lIndex_balance (I := I) S T gamma Y W tau
        (lt_of_lt_of_le hpos htau.1)
  have hint :
      (∫ tau in a..b, (2 * G tau + 2 * J tau)) =
        ∫ tau in a..b, ((2 * Real.sqrt tau) * P tau + Q tau) :=
    intervalIntegral.integral_congr hpoint
  rw [intervalIntegral.integral_add (hG.const_mul 2) (hJ.const_mul 2),
    intervalIntegral.integral_add hPw hQ] at hint
  simp only [intervalIntegral.integral_const_mul] at hint
  rw [hparts] at hint
  unfold lIndex
  simpa only [G, J, B, U, DY] using (by linarith :
    (∫ tau in a..b, G tau) = B - ∫ tau in a..b, J tau)

omit [InnerProductSpace Real E] [NeZero (Module.finrank Real E)]
  [SigmaCompactSpace M] in
theorem lIndex_eq_neg_integral_lJacobiPair_of_boundary_eq_zero
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn (I := I) S)
    (T : Real) (gamma : Real → M)
    (Y W : ∀ tau, TangentSpace I (gamma tau)) (a b : Real)
    (hpos : 0 < min a b)
    (ht : ∀ tau ∈ Set.uIcc a b, T - tau ∈ D.regular)
    (hgamma : ∀ tau ∈ Set.uIcc a b,
      MDifferentiableAt 𝓘(Real, Real) I gamma tau)
    (hDY : ∀ tau ∈ Set.uIcc a b,
      DifferentiableAt Real
        (chartRepAt (I := I) gamma (lJacobiVelocity S T gamma Y) tau) tau)
    (hW : ∀ tau ∈ Set.uIcc a b,
      DifferentiableAt Real (chartRepAt (I := I) gamma W tau) tau)
    (hPint : IntervalIntegrable
      (fun tau : Real ↦
        ((S.base.metric (T - tau)).inner (gamma tau)
            (covDerivAlong (I := I) (S.base.metric (T - tau)) gamma
              (lJacobiVelocity S T gamma Y) tau) (W tau) +
          (S.base.metric (T - tau)).inner (gamma tau)
            (lJacobiVelocity S T gamma Y tau)
            (lJacobiVelocity S T gamma W tau)) +
          2 * S.ricciAt (T - tau) (gamma tau)
            (vec2 (lJacobiVelocity S T gamma Y tau) (W tau)))
      MeasureTheory.volume a b)
    (hJint : IntervalIntegrable
      (fun tau : Real ↦ Real.sqrt tau * lJacobiPair S T gamma Y tau (W tau))
      MeasureTheory.volume a b)
    (hIint : IntervalIntegrable (lIndexIntegrand S T gamma Y W)
      MeasureTheory.volume a b)
    (hWa : W a = 0) (hWb : W b = 0) :
    lIndex S T gamma Y W a b =
      -∫ tau in a..b,
        Real.sqrt tau * lJacobiPair S T gamma Y tau (W tau) := by
  have hgreen := lIndex_green (I := I) S hS T gamma Y W a b hpos ht
    hgamma hDY hW hPint hJint hIint
  rw [hWa, hWb] at hgreen
  simpa only [map_zero, mul_zero, neg_zero, zero_sub] using hgreen

omit [InnerProductSpace Real E] [NeZero (Module.finrank Real E)]
  [SigmaCompactSpace M] in
theorem lIndex_eq_boundary_of_isLJacobi
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn (I := I) S)
    (T : Real) (gamma : Real → M)
    (Y W : ∀ tau, TangentSpace I (gamma tau)) (a b : Real)
    (hpos : 0 < min a b)
    (ht : ∀ tau ∈ Set.uIcc a b, T - tau ∈ D.regular)
    (hjac : IsLJacobi S T gamma Y (Set.uIcc a b))
    (hW : ∀ tau ∈ Set.uIcc a b,
      DifferentiableAt Real (chartRepAt (I := I) gamma W tau) tau)
    (hPint : IntervalIntegrable
      (fun tau : Real ↦
        ((S.base.metric (T - tau)).inner (gamma tau)
            (covDerivAlong (I := I) (S.base.metric (T - tau)) gamma
              (lJacobiVelocity S T gamma Y) tau) (W tau) +
          (S.base.metric (T - tau)).inner (gamma tau)
            (lJacobiVelocity S T gamma Y tau)
            (lJacobiVelocity S T gamma W tau)) +
          2 * S.ricciAt (T - tau) (gamma tau)
            (vec2 (lJacobiVelocity S T gamma Y tau) (W tau)))
      MeasureTheory.volume a b)
    (hIint : IntervalIntegrable (lIndexIntegrand S T gamma Y W)
      MeasureTheory.volume a b) :
    lIndex S T gamma Y W a b =
      Real.sqrt b * (S.base.metric (T - b)).inner (gamma b)
          (lJacobiVelocity S T gamma Y b) (W b) -
        Real.sqrt a * (S.base.metric (T - a)).inner (gamma a)
          (lJacobiVelocity S T gamma Y a) (W a) := by
  have hJzero : ∀ tau ∈ Set.uIcc a b,
      Real.sqrt tau * lJacobiPair S T gamma Y tau (W tau) = 0 := by
    intro tau htau
    rw [(hjac tau htau).2.2.2 (W tau), mul_zero]
  have hJint : IntervalIntegrable
      (fun tau : Real ↦ Real.sqrt tau *
        lJacobiPair S T gamma Y tau (W tau))
      MeasureTheory.volume a b := by
    rw [intervalIntegrable_congr
      (f := fun tau : Real ↦ Real.sqrt tau *
        lJacobiPair S T gamma Y tau (W tau))
      (g := fun _ : Real ↦ (0 : Real)) (by
        intro tau htau
        exact hJzero tau (Set.uIoc_subset_uIcc htau))]
    exact intervalIntegrable_const
  have hgreen := lIndex_green (I := I) S hS T gamma Y W a b hpos ht
    (fun tau htau ↦ (hjac tau htau).1)
    (fun tau htau ↦ (hjac tau htau).2.2.1)
    hW hPint hJint hIint
  have hJintegral :
      (∫ tau in a..b,
        Real.sqrt tau * lJacobiPair S T gamma Y tau (W tau)) = 0 := by
    calc
      _ = ∫ _tau in a..b, (0 : Real) :=
        intervalIntegral.integral_congr hJzero
      _ = 0 := by simp
  rw [hJintegral] at hgreen
  simpa only [sub_zero] using hgreen

end normedSpaceCompatibility

end DifferentialGeometry.PDE.RicciFlow.Perelman
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Index/Basic.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Index/Regularized.lean ======
section


set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman

open Bundle Filter Set
open scoped Manifold ContDiff Topology

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Riemannian.AlongCurve
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
open DifferentialGeometry.Tensor0SBundle
open MeasureTheory

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E]
  [NeZero (Module.finrank Real E)]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
variable {D : RealTimeInterval}

noncomputable def lRegularizedIndexIntegrand
    (S : SolutionOn (I := I) (M := M) D) (T : Real)
    (alpha : Real → M)
    (Y W : ∀ s, TangentSpace I (alpha s)) (s : Real) : Real :=
  let t := T - s ^ 2
  let g := S.base.metric t
  let cov := S.base.connection t
  let A := lVelocity (I := I) alpha s
  let DY := covDerivAlong (I := I) g alpha Y s
  let DW := covDerivAlong (I := I) g alpha W s
  let dRic := totalNabla0SFun (𝕜 := Real) (I := I)
    2 cov (S.ricci t) (alpha s)
  (1 / 2 : Real) *
      (g.inner (alpha s) DY DW -
        S.base.rm04 t (alpha s) (vec4 (Y s) A A (W s))) +
    s ^ 2 *
      hessianSec (I := I) cov (metricCov_smooth (I := I) g)
        (S.scalar t) (scalarSmoothOfSolution (I := I) S t) (alpha s)
        (vec2 (Y s) (W s)) +
    s * (dRic (vec3 A (Y s) (W s)) -
      dRic (vec3 (Y s) A (W s)) -
      dRic (vec3 (W s) A (Y s)))

omit [NeZero (Module.finrank Real E)] [I.Boundaryless]
  [SigmaCompactSpace M] in
theorem lRegularizedIndexIntegrand_symm
    (S : SolutionOn (I := I) (M := M) D) (T : Real)
    (alpha : Real → M)
    (Y W : ∀ s, TangentSpace I (alpha s)) (s : Real) :
    lRegularizedIndexIntegrand S T alpha Y W s =
      lRegularizedIndexIntegrand S T alpha W Y s := by
  let t := T - s ^ 2
  let g := S.base.metric t
  let x := alpha s
  let A := lVelocity (I := I) alpha s
  let DY := covDerivAlong (I := I) g alpha Y s
  let DW := covDerivAlong (I := I) g alpha W s
  let dRic := totalNabla0SFun (𝕜 := Real) (I := I)
    2 (S.base.connection t) (S.ricci t) x
  have hinner : g.inner x DY DW = g.inner x DW DY :=
    g.symm x DY DW
  have hreal : rm04RealizesConnection (I := I) g
      (leviCivitaConnectionOfMetric (I := I) g) (S.base.rm04 t) := by
    change rm04RealizesConnection (I := I) g
      (leviCivitaConnectionOfMetric (I := I) g)
      (metricRm04 (I := I) (M := M) g)
    rw [show metricRm04 (I := I) (M := M) g =
      (metricCurvatureSections (I := I) (M := M) g).rm04 by rfl]
    exact (metricCurvatureSections (I := I) (M := M) g).rm04Realizes
  have hpair := rm04PairSymmAt_of_leviCivita_realizes
    (I := I) g (S.base.rm04 t) hreal (x := x)
  have hinput := rm04InputSkewAt_of_leviCivita_realizes
    (I := I) g (S.base.rm04 t) hreal (x := x)
  have houtput := rm04OutputSkewAt_of_leviCivita_realizes
    (I := I) g (S.base.rm04 t) hreal (x := x)
  have hcurv :
      S.base.rm04 t x (vec4 (Y s) A A (W s)) =
        S.base.rm04 t x (vec4 (W s) A A (Y s)) := by
    linarith [hpair (Y s) A A (W s),
      hinput (W s) A (Y s) A, houtput (W s) A (Y s) A]
  have hhess :
      hessianSec (I := I) (S.base.connection t)
          (metricCov_smooth (I := I) g)
          (S.scalar t) (scalarSmoothOfSolution (I := I) S t) x
          (vec2 (Y s) (W s)) =
        hessianSec (I := I) (S.base.connection t)
          (metricCov_smooth (I := I) g)
          (S.scalar t) (scalarSmoothOfSolution (I := I) S t) x
          (vec2 (W s) (Y s)) := by
    simpa only [g, t, SolutionFamily.connection] using
      DifferentialGeometry.Geometry.Connection.hessSymm
        (I := I) (M := M) g (S.scalar t)
        (scalarSmoothOfSolution (I := I) S t) (Y s) (W s)
  have hdRic :
      dRic (vec3 A (Y s) (W s)) =
        dRic (vec3 A (W s) (Y s)) := by
    simpa only [dRic, g, t, x, SolutionFamily.connection,
      SolutionFamily.ricci, SolutionOn.ricci, metricCov] using
      DifferentialGeometry.Geometry.Curvature.metricNablaSymm
        (I := I) (M := M) g x A (Y s) (W s)
  simp only [lRegularizedIndexIntegrand]
  rw [hinner, hcurv, hhess, hdRic]
  ring

noncomputable def lRegularizedIndex
    (S : SolutionOn (I := I) (M := M) D) (T : Real)
    (alpha : Real → M) (Y W : ∀ s, TangentSpace I (alpha s))
    (a b : Real) : Real :=
  ∫ s in a..b, lRegularizedIndexIntegrand S T alpha Y W s

omit [NeZero (Module.finrank Real E)] [I.Boundaryless]
  [SigmaCompactSpace M] in
theorem lRegularizedIndex_symm
    (S : SolutionOn (I := I) (M := M) D) (T : Real)
    (alpha : Real → M) (Y W : ∀ s, TangentSpace I (alpha s))
    (a b : Real) :
    lRegularizedIndex S T alpha Y W a b = lRegularizedIndex S T alpha W Y a b := by
  apply intervalIntegral.integral_congr
  intro s _
  exact lRegularizedIndexIntegrand_symm (I := I) S T alpha Y W s

omit [NeZero (Module.finrank Real E)]
  [I.Boundaryless] [SigmaCompactSpace M] in
theorem lRegularizedIndex_congr_of_eqOn
    (S : SolutionOn (I := I) (M := M) D) (T : Real)
    (alpha : Real → M)
    (Y₁ W₁ Y₂ W₂ : ∀ s, TangentSpace I (alpha s))
    (a b : Real)
    (hY : Set.EqOn Y₁ Y₂ (Set.uIoo a b))
    (hW : Set.EqOn W₁ W₂ (Set.uIoo a b)) :
    lRegularizedIndex S T alpha Y₁ W₁ a b =
      lRegularizedIndex S T alpha Y₂ W₂ a b := by
  unfold lRegularizedIndex
  apply intervalIntegral.integral_congr_ae
  filter_upwards
    [MeasureTheory.Measure.ae_ne MeasureTheory.volume (max a b)]
      with s hsmax hs
  change s ∈ Set.Ioc (min a b) (max a b) at hs
  have hsIoo : s ∈ Set.Ioo (min a b) (max a b) :=
    ⟨hs.1, lt_of_le_of_ne hs.2 hsmax⟩
  have hYev : ∀ᶠ r in 𝓝 s, Y₁ r = Y₂ r := by
    filter_upwards [Ioo_mem_nhds hsIoo.1 hsIoo.2] with r hr
    exact hY (by simpa only [Set.uIoo] using hr)
  have hWev : ∀ᶠ r in 𝓝 s, W₁ r = W₂ r := by
    filter_upwards [Ioo_mem_nhds hsIoo.1 hsIoo.2] with r hr
    exact hW (by simpa only [Set.uIoo] using hr)
  have hYval : Y₁ s = Y₂ s := hYev.self_of_nhds
  have hWval : W₁ s = W₂ s := hWev.self_of_nhds
  have hYcov :=
    DifferentialGeometry.Geometry.Riemannian.Variation.covDerivAlong_congr_of_eventuallyEq
      (I := I)
      (S.base.metric (T - s ^ 2)) alpha hYev
  have hWcov :=
    DifferentialGeometry.Geometry.Riemannian.Variation.covDerivAlong_congr_of_eventuallyEq
      (I := I)
      (S.base.metric (T - s ^ 2)) alpha hWev
  simp only [lRegularizedIndexIntegrand, hYval, hWval, hYcov, hWcov]

omit [FiniteDimensional Real E] [NeZero (Module.finrank Real E)]
  [I.Boundaryless] [T2Space M]
  [SigmaCompactSpace M] in
private theorem tensor_slot_smul
    {n : Nat} {x : M} (L : Tensor0SSpace n I x)
    (v : Fin n → TangentSpace I x) (i : Fin n)
    (c : Real) (z : TangentSpace I x) :
    L (Function.update v i (c • z)) =
      c * L (Function.update v i z) := by
  simpa only [smul_eq_mul] using L.map_update_smul v i c z

omit [NeZero (Module.finrank Real E)]
  [I.Boundaryless] [SigmaCompactSpace M] in
theorem lRegularizedIndexIntegrand_squareReparametrization
    (S : SolutionOn (I := I) (M := M) D) (T : Real)
    (gamma : Real → M)
    (Y W : ∀ tau, TangentSpace I (gamma tau))
    (s : Real) (hs : 0 < s)
    (hgamma : MDifferentiableAt 𝓘(Real, Real) I gamma (s ^ 2))
    (hY : DifferentiableAt Real
      (chartRepAt (I := I) gamma Y (s ^ 2)) (s ^ 2))
    (hW : DifferentiableAt Real
      (chartRepAt (I := I) gamma W (s ^ 2)) (s ^ 2)) :
    lIndexIntegrand S T gamma Y W (s ^ 2) * (2 * s) =
      lRegularizedIndexIntegrand S T (squareReparametrization gamma)
        (fun r ↦ Y (r ^ 2)) (fun r ↦ W (r ^ 2)) s := by
  classical
  let tau : Real := s ^ 2
  let alpha : Real → M := squareReparametrization gamma
  let Yb : ∀ r, TangentSpace I (alpha r) := fun r ↦ Y (r ^ 2)
  let Wb : ∀ r, TangentSpace I (alpha r) := fun r ↦ W (r ^ 2)
  let q := S.base.metric (T - tau)
  let X := lVelocity (I := I) gamma tau
  let DY := covDerivAlong (I := I) q gamma Y tau
  let DW := covDerivAlong (I := I) q gamma W tau
  let N := totalNabla0SFun (𝕜 := Real) (I := I)
    2 (S.base.connection (T - tau)) (S.ricci (T - tau)) (gamma tau)
  let Rm := S.base.rm04 (T - tau) (gamma tau)
  let c : Real := 2 * s
  let Inn : Real := q.inner (gamma tau) DY DW
  let R : Real := Rm (vec4 (Y tau) X X (W tau))
  let Hess : Real :=
    hessianSec (I := I) (S.base.connection (T - tau))
      (metricCov_smooth (I := I) q) (S.scalar (T - tau))
      (scalarSmoothOfSolution (I := I) S (T - tau)) (gamma tau)
      (vec2 (Y tau) (W tau))
  let N0 : Real := N (vec3 X (Y tau) (W tau))
  let N1 : Real := N (vec3 (Y tau) X (W tau))
  let N2 : Real := N (vec3 (W tau) X (Y tau))
  let InnRegularity : Real := q.inner (gamma tau)
    (covDerivAlong (I := I) q alpha Yb s)
    (covDerivAlong (I := I) q alpha Wb s)
  let Rreg : Real := Rm
    (vec4 (Y tau) (lVelocity (I := I) alpha s)
      (lVelocity (I := I) alpha s) (W tau))
  let Nreg0 : Real := N
    (vec3 (lVelocity (I := I) alpha s) (Y tau) (W tau))
  let Nreg1 : Real := N
    (vec3 (Y tau) (lVelocity (I := I) alpha s) (W tau))
  let Nreg2 : Real := N
    (vec3 (W tau) (lVelocity (I := I) alpha s) (Y tau))
  have hAs : lVelocity (I := I) alpha s = c • X := by
    simpa only [alpha, c, X, tau] using
      lVelocity_squareReparametrization_of_pos (I := I) gamma s hs
  have hDY : covDerivAlong (I := I) q alpha Yb s = c • DY := by
    have hcomp := covDerivAlong_comp (I := I) q gamma Y
      (fun r : Real ↦ r ^ 2) s hgamma hY
        (differentiableAt_id.pow 2)
    have hsqderiv : deriv (fun r : Real ↦ r ^ 2) s = c := by
      rw [deriv_pow_field]
      simp only [c]
      norm_num
    rw [hsqderiv] at hcomp
    change covDerivAlong (I := I) q alpha Yb s = c • DY
    exact hcomp
  have hDW : covDerivAlong (I := I) q alpha Wb s = c • DW := by
    have hcomp := covDerivAlong_comp (I := I) q gamma W
      (fun r : Real ↦ r ^ 2) s hgamma hW
        (differentiableAt_id.pow 2)
    have hsqderiv : deriv (fun r : Real ↦ r ^ 2) s = c := by
      rw [deriv_pow_field]
      simp only [c]
      norm_num
    rw [hsqderiv] at hcomp
    change covDerivAlong (I := I) q alpha Wb s = c • DW
    exact hcomp
  have hinner :
      q.inner (gamma tau) (c • DY) (c • DW) =
        c ^ 2 * q.inner (gamma tau) DY DW := by
    rw [(q.inner (gamma tau)).map_smul,
      smul_apply,
      (q.inner (gamma tau) DY).map_smul]
    simp only [smul_eq_mul]
    ring
  have hN0 :
      N (vec3 (c • X) (Y tau) (W tau)) =
        c * N (vec3 X (Y tau) (W tau)) := by
    have h := tensor_slot_smul (I := I) N (vec3 X (Y tau) (W tau))
      (0 : Fin 3) c X
    have hl : Function.update (vec3 X (Y tau) (W tau))
        (0 : Fin 3) (c • X) = vec3 (c • X) (Y tau) (W tau) := by
      funext i
      fin_cases i <;> simp [vec3]
    have hr : Function.update (vec3 X (Y tau) (W tau))
        (0 : Fin 3) X = vec3 X (Y tau) (W tau) := by
      funext i
      fin_cases i <;> simp [vec3]
    simpa only [hl, hr] using h
  have hN1 :
      N (vec3 (Y tau) (c • X) (W tau)) =
        c * N (vec3 (Y tau) X (W tau)) := by
    have h := tensor_slot_smul (I := I) N (vec3 (Y tau) X (W tau))
      (1 : Fin 3) c X
    have hl : Function.update (vec3 (Y tau) X (W tau))
        (1 : Fin 3) (c • X) = vec3 (Y tau) (c • X) (W tau) := by
      funext i
      fin_cases i <;> simp [vec3]
    have hr : Function.update (vec3 (Y tau) X (W tau))
        (1 : Fin 3) X = vec3 (Y tau) X (W tau) := by
      funext i
      fin_cases i <;> simp [vec3]
    simpa only [hl, hr] using h
  have hN2 :
      N (vec3 (W tau) (c • X) (Y tau)) =
        c * N (vec3 (W tau) X (Y tau)) := by
    have h := tensor_slot_smul (I := I) N (vec3 (W tau) X (Y tau))
      (1 : Fin 3) c X
    have hl : Function.update (vec3 (W tau) X (Y tau))
        (1 : Fin 3) (c • X) = vec3 (W tau) (c • X) (Y tau) := by
      funext i
      fin_cases i <;> simp [vec3]
    have hr : Function.update (vec3 (W tau) X (Y tau))
        (1 : Fin 3) X = vec3 (W tau) X (Y tau) := by
      funext i
      fin_cases i <;> simp [vec3]
    simpa only [hl, hr] using h
  have hRm1 :
      Rm (vec4 (Y tau) (c • X) X (W tau)) =
        c * Rm (vec4 (Y tau) X X (W tau)) := by
    have h := tensor_slot_smul (I := I) Rm
      (vec4 (Y tau) X X (W tau)) (1 : Fin 4) c X
    have hl : Function.update (vec4 (Y tau) X X (W tau))
        (1 : Fin 4) (c • X) = vec4 (Y tau) (c • X) X (W tau) := by
      funext i
      fin_cases i <;> simp [vec4]
    have hr : Function.update (vec4 (Y tau) X X (W tau))
        (1 : Fin 4) X = vec4 (Y tau) X X (W tau) := by
      funext i
      fin_cases i <;> simp [vec4]
    simpa only [hl, hr] using h
  have hRm2 :
      Rm (vec4 (Y tau) (c • X) (c • X) (W tau)) =
        c * Rm (vec4 (Y tau) (c • X) X (W tau)) := by
    have h := tensor_slot_smul (I := I) Rm
      (vec4 (Y tau) (c • X) X (W tau)) (2 : Fin 4) c X
    have hl : Function.update (vec4 (Y tau) (c • X) X (W tau))
        (2 : Fin 4) (c • X) =
          vec4 (Y tau) (c • X) (c • X) (W tau) := by
      funext i
      fin_cases i <;> simp [vec4]
    have hr : Function.update (vec4 (Y tau) (c • X) X (W tau))
        (2 : Fin 4) X = vec4 (Y tau) (c • X) X (W tau) := by
      funext i
      fin_cases i <;> simp [vec4]
    simpa only [hl, hr] using h
  have hInnRegularity : InnRegularity = c ^ 2 * Inn := by
    dsimp only [InnRegularity]
    rw [hDY, hDW]
    simpa only [Inn] using hinner
  have hRreg : Rreg = c ^ 2 * R := by
    dsimp only [Rreg]
    rw [hAs, hRm2, hRm1]
    simp only [R]
    ring
  have hNreg0 : Nreg0 = c * N0 := by
    dsimp only [Nreg0]
    rw [hAs, hN0]
  have hNreg1 : Nreg1 = c * N1 := by
    dsimp only [Nreg1]
    rw [hAs, hN1]
  have hNreg2 : Nreg2 = c * N2 := by
    dsimp only [Nreg2]
    rw [hAs, hN2]
  simp only [lIndexIntegrand, lRegularizedIndexIntegrand]
  change Real.sqrt tau *
      (Inn - R + (1 / 2 : Real) * Hess + N0 - N1 - N2) * (2 * s) =
    (1 / 2 : Real) * (InnRegularity - Rreg) + s ^ 2 * Hess +
      s * (Nreg0 - Nreg1 - Nreg2)
  rw [Real.sqrt_sq hs.le, hInnRegularity, hRreg, hNreg0, hNreg1, hNreg2]
  simp only [c]
  ring

omit [NeZero (Module.finrank Real E)]
  [I.Boundaryless] [SigmaCompactSpace M] in
theorem lIndex_squareReparametrization
    (S : SolutionOn (I := I) (M := M) D) (T : Real)
    (gamma : Real → M) (Y W : ∀ tau, TangentSpace I (gamma tau))
    (tau1 tau2 : Real) (htau1 : 0 ≤ tau1) (htau2 : 0 ≤ tau2)
    (hgamma : ∀ s ∈ Set.uIcc (Real.sqrt tau1) (Real.sqrt tau2),
      0 < s → MDifferentiableAt 𝓘(Real, Real) I gamma (s ^ 2))
    (hY : ∀ s ∈ Set.uIcc (Real.sqrt tau1) (Real.sqrt tau2),
      0 < s → DifferentiableAt Real
        (chartRepAt (I := I) gamma Y (s ^ 2)) (s ^ 2))
    (hW : ∀ s ∈ Set.uIcc (Real.sqrt tau1) (Real.sqrt tau2),
      0 < s → DifferentiableAt Real
        (chartRepAt (I := I) gamma W (s ^ 2)) (s ^ 2)) :
    lIndex S T gamma Y W tau1 tau2 =
      lRegularizedIndex S T (squareReparametrization gamma)
        (fun s ↦ Y (s ^ 2)) (fun s ↦ W (s ^ 2))
        (Real.sqrt tau1) (Real.sqrt tau2) := by
  have hsub :=
    intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
      (g := lIndexIntegrand S T gamma Y W) (f := fun s : Real ↦ s ^ 2)
      (f' := fun s : Real ↦ 2 * s)
      (a := Real.sqrt tau1) (b := Real.sqrt tau2)
      (continuous_id.fun_pow 2).continuousOn
      (by
        intro s _
        simpa using hasDerivAt_pow 2 s)
      (by
        intro s hs
        have hmin : 0 ≤ min (Real.sqrt tau1) (Real.sqrt tau2) :=
          le_min (Real.sqrt_nonneg tau1) (Real.sqrt_nonneg tau2)
        exact mul_nonneg (by norm_num) (hmin.trans hs.1.le))
  have hsub' :
      (∫ s in Real.sqrt tau1..Real.sqrt tau2,
        (lIndexIntegrand S T gamma Y W ∘ fun r : Real ↦ r ^ 2) s *
          (2 * s)) =
        ∫ tau in tau1..tau2, lIndexIntegrand S T gamma Y W tau := by
    simpa only [Real.sq_sqrt htau1, Real.sq_sqrt htau2] using hsub
  have hcongr :
      (∫ s in Real.sqrt tau1..Real.sqrt tau2,
        (lIndexIntegrand S T gamma Y W ∘ fun r : Real ↦ r ^ 2) s *
          (2 * s)) =
        ∫ s in Real.sqrt tau1..Real.sqrt tau2,
          lRegularizedIndexIntegrand S T (squareReparametrization gamma)
            (fun r ↦ Y (r ^ 2)) (fun r ↦ W (r ^ 2)) s := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards
      [MeasureTheory.Measure.ae_ne MeasureTheory.volume (0 : Real)]
        with s hs0 hsmem
    have hsu := Set.uIoc_subset_uIcc hsmem
    have hsnonneg : 0 ≤ s := by
      rcases Set.mem_uIcc.mp hsu with hs | hs
      · exact (Real.sqrt_nonneg tau1).trans hs.1
      · exact (Real.sqrt_nonneg tau2).trans hs.1
    have hspos : 0 < s := lt_of_le_of_ne hsnonneg hs0.symm
    simpa only [Function.comp_apply] using
      lRegularizedIndexIntegrand_squareReparametrization (I := I) S T gamma Y W s hspos
        (hgamma s hsu hspos) (hY s hsu hspos) (hW s hsu hspos)
  simpa only [lIndex, lRegularizedIndex] using hsub'.symm.trans hcongr

omit [NeZero (Module.finrank Real E)] [SigmaCompactSpace M] in
theorem lRegularizedIndex_balance
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S) (T : Real)
    (alpha : Real → M) (Y W : ∀ r, TangentSpace I (alpha r))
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
    (hW : DifferentiableAt Real
      (chartRepAt (I := I) alpha W s) s) :
    HasDerivAt
      (fun r : Real ↦
        (S.base.metric (T - r ^ 2)).inner (alpha r)
          (covDerivAlong (I := I)
            (S.base.metric (T - r ^ 2)) alpha Y r) (W r))
      (2 * lRegularizedIndexIntegrand S T alpha Y W s +
        lRegularizedJacobiPair S T alpha Y s (W s)) s := by
  let q := S.base.metric (T - s ^ 2)
  let P : ∀ r, TangentSpace I (alpha r) := fun r ↦
    covDerivAlong (I := I) (S.base.metric (T - r ^ 2)) alpha Y r
  have halpha_s := halpha.self_of_nhds
  have hP : DifferentiableAt Real
      (chartRepAt (I := I) alpha P s) s := by
    simpa only [P] using
      lRegularizedJacobiVelocity_diff (I := I) S hS T alpha Y s ht
        halpha hY hA hZ
  have hinner := lRegularizedInner_deriv (I := I) S hS T alpha P W s ht
    halpha_s hP hW
  have hdyn := lRegularizedJacobi_dyn_eq (I := I) S hS T alpha Y s ht
    halpha hA hY hZ (W s)
  apply hinner.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun r ↦ rfl) |>.congr_deriv
  rw [hdyn]
  simp only [lRegularizedIndexIntegrand]
  dsimp only [q, P]
  ring

omit [NeZero (Module.finrank Real E)] [SigmaCompactSpace M] in
theorem lRegularizedIndex_green
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S) (T : Real)
    (alpha : Real → M) (Y W : ∀ r, TangentSpace I (alpha r))
    (a b : Real)
    (ht : ∀ s ∈ Set.uIcc a b, T - s ^ 2 ∈ D.regular)
    (halpha : ∀ s ∈ Set.uIcc a b, ∀ᶠ r in nhds s,
      MDifferentiableAt (modelWithCornersSelf Real Real) I alpha r)
    (hA : ∀ s ∈ Set.uIcc a b, DifferentiableAt Real
      (chartRepAt (I := I) alpha
        (fun r ↦ lVelocity (I := I) alpha r) s) s)
    (hY : ∀ s ∈ Set.uIcc a b, DifferentiableAt Real
      (chartRepAt (I := I) alpha Y s) s)
    (hZ : ∀ s ∈ Set.uIcc a b, DifferentiableAt Real
      (chartRepAt (I := I) alpha
        (fun r ↦ covDerivAlong (I := I)
          (S.base.metric (T - s ^ 2)) alpha Y r) s) s)
    (hW : ∀ s ∈ Set.uIcc a b, DifferentiableAt Real
      (chartRepAt (I := I) alpha W s) s)
    (hIint : IntervalIntegrable (lRegularizedIndexIntegrand S T alpha Y W)
      MeasureTheory.volume a b)
    (hJint : IntervalIntegrable
      (fun s ↦ lRegularizedJacobiPair S T alpha Y s (W s))
      MeasureTheory.volume a b) :
    lRegularizedIndex S T alpha Y W a b =
      (1 / 2 : Real) *
        ((S.base.metric (T - b ^ 2)).inner (alpha b)
            (covDerivAlong (I := I)
              (S.base.metric (T - b ^ 2)) alpha Y b) (W b) -
          (S.base.metric (T - a ^ 2)).inner (alpha a)
            (covDerivAlong (I := I)
              (S.base.metric (T - a ^ 2)) alpha Y a) (W a) -
          ∫ s in a..b, lRegularizedJacobiPair S T alpha Y s (W s)) := by
  let B : Real → Real := fun s ↦
    (S.base.metric (T - s ^ 2)).inner (alpha s)
      (covDerivAlong (I := I)
        (S.base.metric (T - s ^ 2)) alpha Y s) (W s)
  let K : Real → Real := lRegularizedIndexIntegrand S T alpha Y W
  let J : Real → Real := fun s ↦ lRegularizedJacobiPair S T alpha Y s (W s)
  have hbal : ∀ s ∈ Set.uIcc a b,
      HasDerivAt B (2 * K s + J s) s := by
    intro s hs
    simpa only [B, K, J] using
      lRegularizedIndex_balance (I := I) S hS T alpha Y W s (ht s hs)
        (halpha s hs) (hA s hs) (hY s hs) (hZ s hs) (hW s hs)
  have hsum : IntervalIntegrable (fun s ↦ 2 * K s + J s)
      MeasureTheory.volume a b := by
    exact (hIint.const_mul 2).add hJint
  have hderiv : IntervalIntegrable (deriv B)
      MeasureTheory.volume a b := by
    exact hsum.congr (fun s hs ↦
      (hbal s (Set.uIoc_subset_uIcc hs)).deriv.symm)
  have hftc := intervalIntegral.integral_deriv_eq_sub
    (fun s hs ↦ (hbal s hs).differentiableAt) hderiv
  have heq :
      (∫ s in a..b, deriv B s) =
        ∫ s in a..b, (2 * K s + J s) := by
    apply intervalIntegral.integral_congr
    intro s hs
    exact (hbal s hs).deriv
  rw [heq] at hftc
  rw [intervalIntegral.integral_add (hIint.const_mul 2) hJint,
    intervalIntegral.integral_const_mul] at hftc
  unfold lRegularizedIndex
  simpa only [B, K, J] using (by linarith :
    (∫ s in a..b, K s) =
      (1 / 2 : Real) * (B b - B a - ∫ s in a..b, J s))

omit [NeZero (Module.finrank Real E)] [SigmaCompactSpace M] in
theorem lRegularizedIndex_eq_neg_half_integral_lRegularizedJacobiPair_of_boundary_eq_zero
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S) (T : Real)
    (alpha : Real → M) (Y W : ∀ r, TangentSpace I (alpha r))
    (a b : Real)
    (ht : ∀ s ∈ Set.uIcc a b, T - s ^ 2 ∈ D.regular)
    (halpha : ∀ s ∈ Set.uIcc a b, ∀ᶠ r in nhds s,
      MDifferentiableAt (modelWithCornersSelf Real Real) I alpha r)
    (hA : ∀ s ∈ Set.uIcc a b, DifferentiableAt Real
      (chartRepAt (I := I) alpha
        (fun r ↦ lVelocity (I := I) alpha r) s) s)
    (hY : ∀ s ∈ Set.uIcc a b, DifferentiableAt Real
      (chartRepAt (I := I) alpha Y s) s)
    (hZ : ∀ s ∈ Set.uIcc a b, DifferentiableAt Real
      (chartRepAt (I := I) alpha
        (fun r ↦ covDerivAlong (I := I)
          (S.base.metric (T - s ^ 2)) alpha Y r) s) s)
    (hW : ∀ s ∈ Set.uIcc a b, DifferentiableAt Real
      (chartRepAt (I := I) alpha W s) s)
    (hIint : IntervalIntegrable (lRegularizedIndexIntegrand S T alpha Y W)
      MeasureTheory.volume a b)
    (hJint : IntervalIntegrable
      (fun s ↦ lRegularizedJacobiPair S T alpha Y s (W s))
      MeasureTheory.volume a b)
    (hWa : W a = 0) (hWb : W b = 0) :
    lRegularizedIndex S T alpha Y W a b =
      -(1 / 2 : Real) *
        ∫ s in a..b, lRegularizedJacobiPair S T alpha Y s (W s) := by
  have hgreen := lRegularizedIndex_green (I := I) S hS T alpha Y W a b ht
    halpha hA hY hZ hW hIint hJint
  rw [hWa, hWb] at hgreen
  simp only [map_zero, sub_zero, zero_sub] at hgreen
  rw [hgreen]
  ring

omit [NeZero (Module.finrank Real E)] [SigmaCompactSpace M] in
theorem lRegularizedIndex_eq_half_boundary_of_isLRegularizedJacobi
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S) (T : Real)
    (alpha : Real → M) (Y W : ∀ r, TangentSpace I (alpha r))
    (a b : Real)
    (ht : ∀ s ∈ Set.uIcc a b, T - s ^ 2 ∈ D.regular)
    (halpha : ∀ s ∈ Set.uIcc a b, ∀ᶠ r in nhds s,
      MDifferentiableAt (modelWithCornersSelf Real Real) I alpha r)
    (hA : ∀ s ∈ Set.uIcc a b, DifferentiableAt Real
      (chartRepAt (I := I) alpha
        (fun r ↦ lVelocity (I := I) alpha r) s) s)
    (hjac : IsLRegularizedJacobi S T alpha Y (Set.uIcc a b))
    (hW : ∀ s ∈ Set.uIcc a b, DifferentiableAt Real
      (chartRepAt (I := I) alpha W s) s)
    (hIint : IntervalIntegrable (lRegularizedIndexIntegrand S T alpha Y W)
      MeasureTheory.volume a b) :
    lRegularizedIndex S T alpha Y W a b =
      (1 / 2 : Real) *
        ((S.base.metric (T - b ^ 2)).inner (alpha b)
            (covDerivAlong (I := I)
              (S.base.metric (T - b ^ 2)) alpha Y b) (W b) -
          (S.base.metric (T - a ^ 2)).inner (alpha a)
            (covDerivAlong (I := I)
              (S.base.metric (T - a ^ 2)) alpha Y a) (W a)) := by
  have hJzero : ∀ s ∈ Set.uIcc a b,
      lRegularizedJacobiPair S T alpha Y s (W s) = 0 := by
    intro s hs
    exact (hjac s hs).2.2.2 (W s)
  have hJint : IntervalIntegrable
      (fun s ↦ lRegularizedJacobiPair S T alpha Y s (W s))
      MeasureTheory.volume a b := by
    rw [intervalIntegrable_congr
      (f := fun s ↦ lRegularizedJacobiPair S T alpha Y s (W s))
      (g := fun _ : Real ↦ (0 : Real)) (by
        intro s hs
        exact hJzero s (Set.uIoc_subset_uIcc hs))]
    exact intervalIntegrable_const
  have hgreen := lRegularizedIndex_green (I := I) S hS T alpha Y W a b ht
    halpha hA (fun s hs ↦ (hjac s hs).2.1)
    (fun s hs ↦ (hjac s hs).2.2.1) hW hIint hJint
  have hJintegral :
      (∫ s in a..b, lRegularizedJacobiPair S T alpha Y s (W s)) = 0 := by
    calc
      _ = ∫ _s in a..b, (0 : Real) :=
        intervalIntegral.integral_congr hJzero
      _ = 0 := by simp
  rw [hJintegral] at hgreen
  simpa only [sub_zero] using hgreen

end DifferentialGeometry.PDE.RicciFlow.Perelman
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Index/Regularized.lean ======
