-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Comparison/Variation/Curve/LocalVelocity.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Index/JacobiCrossTerm.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Jacobi/Uniqueness.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Index/NegativeDirection.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.LGeometry.Index.Regularized
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.LGeometry.Jacobi.Regularized
import Submission.DG.Geometry.Flow.RicciFlow.Evolution.Scalar.JointRegularity
import Submission.DG.Geometry.Flow.RicciFlow.Evolution.Ricci.Regularity.Joint
import Submission.DG.Geometry.Metric.TensorInner.FiberMetric.Tensor0SInnerSectionContinuity
import Submission.DG.Analysis.ODE.Flow.LinearODE.Solution
import Submission.DG.Geometry.Connection.ParallelTransport.Construction.Existence
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.LGeometry.Geodesic.ConjugatePoint
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.LGeometry.Ray.SmoothExtension
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.LGeometry.Index.Algebra
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.LGeometry.Index.Integrability
import Submission.DG.Geometry.Metric.VectorField.SmoothGlobalExtension

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Comparison/Variation/Curve/LocalVelocity.lean ======
section


set_option autoImplicit false

noncomputable section

open Manifold
open scoped Manifold ContDiff

namespace DifferentialGeometry
namespace Geometry
namespace Riemannian
namespace Variation

open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

theorem velocity_rep_diffAt
    (gamma : ℝ → M) (t : ℝ)
    (hgamma : ContMDiffAt (modelWithCornersSelf ℝ ℝ) I ∞ gamma t) :
    DifferentiableAt ℝ
      (chartRepAt (I := I) gamma
        (fun s ↦ (mfderiv (modelWithCornersSelf ℝ ℝ) I gamma s :
          ℝ →L[ℝ] TangentSpace I (gamma s)) (1 : ℝ)) t) t := by
  have hgamma2 : ContMDiffAt (modelWithCornersSelf ℝ ℝ) I 2 gamma t :=
    hgamma.of_le
      (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))
  change DifferentiableAt ℝ
    (fun u : ℝ =>
      ((trivializationAt E (TangentSpace I) (gamma t)).continuousLinearMapAt
        ℝ (gamma u)) (mfderiv 𝓘(ℝ, ℝ) I gamma u (1 : ℝ))) t
  exact MFDerivAlongCurve.velocity_coord_diff (I := I) gamma t hgamma2

end Variation
end Riemannian
end Geometry
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Geometry/Comparison/Variation/Curve/LocalVelocity.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Index/JacobiCrossTerm.lean ======
section


set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman

open Bundle Filter Set
open scoped Manifold ContDiff Topology

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong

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
  [SigmaCompactSpace M] in
theorem lRegularizedIndex_cross_pos_of_isLRegularizedJacobi
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S) (T : Real)
    (alpha : Real → M) (Y W : ∀ r, TangentSpace I (alpha r))
    (c b : Real) (hc0 : 0 < c) (hcb : c < b)
    (ht : ∀ s ∈ Set.uIcc (0 : Real) c, T - s ^ 2 ∈ D.regular)
    (halpha : ∀ s ∈ Set.uIcc (0 : Real) c, ∀ᶠ r in nhds s,
      MDifferentiableAt (modelWithCornersSelf Real Real) I alpha r)
    (hA : ∀ s ∈ Set.uIcc (0 : Real) c, DifferentiableAt Real
      (chartRepAt (I := I) alpha
        (fun r ↦ lVelocity (I := I) alpha r) s) s)
    (hjac : IsLRegularizedJacobi S T alpha Y (Set.uIcc (0 : Real) c))
    (hW : ∀ s ∈ Set.uIcc (0 : Real) c, DifferentiableAt Real
      (chartRepAt (I := I) alpha W s) s)
    (hIint : IntervalIntegrable (lRegularizedIndexIntegrand S T alpha Y W)
      MeasureTheory.volume 0 c)
    (hW0 : W 0 = 0)
    (hWc : W c = (c * (b - c)) •
      covDerivAlong (I := I) (S.base.metric (T - c ^ 2)) alpha Y c)
    (hDne : covDerivAlong (I := I)
      (S.base.metric (T - c ^ 2)) alpha Y c ≠ 0) :
    0 < lRegularizedIndex S T alpha Y W 0 c := by
  let P : TangentSpace I (alpha c) :=
    covDerivAlong (I := I) (S.base.metric (T - c ^ 2)) alpha Y c
  have hPc : 0 < (S.base.metric (T - c ^ 2)).inner (alpha c) P P :=
    (S.base.metric (T - c ^ 2)).pos (alpha c) P (by
      simpa only [P] using hDne)
  have hscale : 0 < c * (b - c) := mul_pos hc0 (sub_pos.mpr hcb)
  have hgreen := lRegularizedIndex_eq_half_boundary_of_isLRegularizedJacobi (I := I) S hS T alpha Y W 0 c ht
    halpha hA hjac hW hIint
  rw [hgreen, hW0, hWc]
  simp only [map_zero, sub_zero]
  change 0 < (1 / 2 : Real) *
    ((S.base.metric (T - c ^ 2)).inner (alpha c) P
      ((c * (b - c)) • P))
  rw [((S.base.metric (T - c ^ 2)).inner (alpha c) P).map_smul]
  positivity

omit [InnerProductSpace Real E] [NeZero (Module.finrank Real E)]
  [SigmaCompactSpace M] in
theorem lRegularizedIndex_cross_neg_of_isLRegularizedJacobi
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S) (T : Real)
    (alpha : Real → M) (Y W : ∀ r, TangentSpace I (alpha r))
    (c b : Real) (hc0 : 0 < c) (hcb : c < b)
    (ht : ∀ s ∈ uIcc c b, T - s ^ 2 ∈ D.regular)
    (halpha : ∀ s ∈ uIcc c b, ∀ᶠ r in nhds s,
      MDifferentiableAt (modelWithCornersSelf Real Real) I alpha r)
    (hA : ∀ s ∈ uIcc c b, DifferentiableAt Real
      (chartRepAt (I := I) alpha
        (fun r ↦ lVelocity (I := I) alpha r) s) s)
    (hjac : IsLRegularizedJacobi S T alpha Y (uIcc c b))
    (hW : ∀ s ∈ uIcc c b, DifferentiableAt Real
      (chartRepAt (I := I) alpha W s) s)
    (hIint : IntervalIntegrable (lRegularizedIndexIntegrand S T alpha Y W)
      MeasureTheory.volume c b)
    (hWb : W b = 0)
    (hWc : W c = (c * (b - c)) •
      covDerivAlong (I := I) (S.base.metric (T - c ^ 2)) alpha Y c)
    (hDne : covDerivAlong (I := I)
      (S.base.metric (T - c ^ 2)) alpha Y c ≠ 0) :
    lRegularizedIndex S T alpha Y W c b < 0 := by
  let P : TangentSpace I (alpha c) :=
    covDerivAlong (I := I) (S.base.metric (T - c ^ 2)) alpha Y c
  have hPc : 0 < (S.base.metric (T - c ^ 2)).inner (alpha c) P P :=
    (S.base.metric (T - c ^ 2)).pos (alpha c) P (by
      simpa only [P] using hDne)
  have hscale : 0 < c * (b - c) := mul_pos hc0 (sub_pos.mpr hcb)
  have hgreen := lRegularizedIndex_eq_half_boundary_of_isLRegularizedJacobi (I := I) S hS T alpha Y W c b ht
    halpha hA hjac hW hIint
  rw [hWb, hWc] at hgreen
  simp only [map_zero, zero_sub] at hgreen
  rw [hgreen]
  change (1 / 2 : Real) *
    (-((S.base.metric (T - c ^ 2)).inner (alpha c) P
      ((c * (b - c)) • P))) < 0
  rw [((S.base.metric (T - c ^ 2)).inner (alpha c) P).map_smul]
  rw [smul_eq_mul]
  have hprod : 0 < (c * (b - c)) *
      (S.base.metric (T - c ^ 2)).inner (alpha c) P P :=
    mul_pos hscale hPc
  nlinarith [hprod]

end DifferentialGeometry.PDE.RicciFlow.Perelman
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Index/JacobiCrossTerm.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Jacobi/Uniqueness.lean ======
section


set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman

open Bundle Set Filter
open scoped Manifold ContDiff Topology

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.ODE.Flow
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Riemannian.AlongCurve
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Riemannian.Variation
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Tensor0SBundle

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
  [SigmaCompactSpace M] in
private theorem lRegularizedJacobianCLM_cont
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S) (T : Real) (x0 : M)
    (K : Set Real) (alpha : Real → M) (a : Real → E)
    (halpha : Continuous (fun z : {s : Real // s ∈ K} ↦ alpha z))
    (ha : Continuous (fun z : {s : Real // s ∈ K} ↦ a z))
    (hsrc : ∀ s ∈ K, alpha s ∈ (chartAt H x0).source)
    (hreg : ∀ s ∈ K, T - s ^ 2 ∈ D.regular) :
    Continuous (fun z : {s : Real // s ∈ K} ↦
      lRegularizedJacobiCLM S T z x0 (alpha z)
        (trivFromE (I := I) x0 (alpha z) (a z)) (a z)
        (chartCurve (I := I) x0 alpha z)) := by
  classical
  let P := {s : Real // s ∈ K}
  let tau : P → Real := fun z ↦ T - (z : Real) ^ 2
  let b : P → M := fun z ↦ alpha z
  let u : P → E := fun z ↦ chartCurve (I := I) x0 alpha z
  let e := trivializationAt E (TangentSpace I : M → Type _) x0
  have hz : Continuous (fun z : P ↦ (z : Real)) := continuous_subtype_val
  have htau : Continuous tau := by
    have hraw : Continuous
        ((fun _ : P ↦ T) - (fun z : P ↦ (z : Real)) ^ 2) :=
      continuous_const.sub (hz.pow 2)
    have hfun : (fun _ : P ↦ T) - (fun z : P ↦ (z : Real)) ^ 2 = tau := by
      funext z
      rfl
    rw [hfun] at hraw
    exact hraw
  have hb : Continuous b := by
    simpa only [b, P] using halpha
  have hbase (z : P) : b z ∈ e.baseSet := by
    rw [show e.baseSet = (chartAt H x0).source by
      simpa only [e] using
        trivializationAt_baseSet_eq_chartAt_source (I := I) x0]
    exact hsrc z z.2
  have hbext (z : P) : b z ∈ (extChartAt I x0).source := by
    rw [extChartAt_source_eq_chartAt_source (I := I)]
    exact hsrc z z.2
  have hu : Continuous u := by
    have h := (continuousOn_extChartAt (I := I) x0).comp_continuous hb
      (fun z ↦ hbext z)
    have hfun : (extChartAt I x0) ∘ b = u := by
      funext z
      rfl
    rw [hfun] at h
    exact h
  have hu_mem (z : P) : u z ∈ interior (extChartAt I x0).target := by
    apply extChartAt_target_subset_interior_of_boundaryless (I := I) x0
    simpa only [u, b, chartCurve] using (extChartAt I x0).map_source (hbext z)
  have hcoord (z : P) : (extChartAt I x0).symm (u z) = b z := by
    simpa only [u, b, chartCurve] using (extChartAt I x0).left_inv (hbext z)
  have hsec (v : P → E) (hv : Continuous v) :
      Continuous (fun z : P ↦
        (TotalSpace.mk' E (b z) (trivFromE (I := I) x0 (b z) (v z)) :
          TangentBundle I M)) := by
    have hp : Continuous (fun z : P ↦ (b z, v z)) := hb.prodMk hv
    have hm : MapsTo (fun z : P ↦ (b z, v z)) Set.univ
        (e.baseSet ×ˢ (Set.univ : Set E)) := by
      intro z _
      exact ⟨hbase z, Set.mem_univ _⟩
    have htot := e.continuousOn_symm.comp hp.continuousOn hm
    have htot' := continuousOn_univ.mp htot
    have hfun :
        (fun z : M × E ↦
          (e.symm z.1 z.2 : TotalSpace E (TangentSpace I : M → Type _))) ∘
            (fun z : P ↦ (b z, v z)) =
          (fun z : P ↦
            (TotalSpace.mk' E (b z) (trivFromE (I := I) x0 (b z) (v z)) :
              TangentBundle I M)) := by
      funext z
      change (TotalSpace.mk' E (b z) (e.symm (b z) (v z)) :
          TangentBundle I M) =
        TotalSpace.mk' E (b z) (trivFromE (I := I) x0 (b z) (v z))
      change (TotalSpace.mk' E (b z) (e.symm (b z) (v z)) :
          TangentBundle I M) =
        TotalSpace.mk' E (b z) (e.symmL Real (b z) (v z))
      rw [e.symmL_apply (hbase z)]
    rw [hfun] at htot'
    exact htot'
  let A : (z : P) → TangentSpace I (b z) := fun z ↦
    trivFromE (I := I) x0 (b z) (a z)
  let Yv : (E × E) → ((z : P) → TangentSpace I (b z)) := fun Z z ↦
    trivFromE (I := I) x0 (b z) Z.1
  let Pv : (E × E) → ((z : P) → TangentSpace I (b z)) := fun Z z ↦
    trivFromE (I := I) x0 (b z) Z.2
  let Wv : Fin (Module.finrank Real E) →
      ((z : P) → TangentSpace I (b z)) := fun j z ↦
    trivFromE (I := I) x0 (b z) (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E j)
  have hAsec : Continuous (fun z : P ↦
      (TotalSpace.mk' E (b z) (A z) : TangentBundle I M)) := by
    simpa only [A] using hsec (fun z ↦ a z) (by simpa only [P] using ha)
  have hYsec (Z : E × E) : Continuous (fun z : P ↦
      (TotalSpace.mk' E (b z) (Yv Z z) : TangentBundle I M)) := by
    simpa only [Yv] using hsec (fun _ ↦ Z.1) continuous_const
  have hPsec (Z : E × E) : Continuous (fun z : P ↦
      (TotalSpace.mk' E (b z) (Pv Z z) : TangentBundle I M)) := by
    simpa only [Pv] using hsec (fun _ ↦ Z.2) continuous_const
  have hWsec (j : Fin (Module.finrank Real E)) : Continuous (fun z : P ↦
      (TotalSpace.mk' E (b z) (Wv j z) : TangentBundle I M)) := by
    simpa only [Wv] using hsec (fun _ ↦ DifferentialGeometry.Tensor.Coordinates.chartModelBasis E j) continuous_const
  have hRm (Z : E × E) (j : Fin (Module.finrank Real E)) :
      Continuous (fun z : P ↦ S.base.rm04 (tau z) (b z)
        (vec4 (Yv Z z) (A z) (A z) (Wv j z))) := by
    apply hS.rm04Cont.eval_continuous (P := P) htau
      (fun z ↦ D.regular_subset (hreg z z.2)) hb
    intro i
    fin_cases i
    · with_unfolding_all exact (hYsec Z)
    · with_unfolding_all exact hAsec
    · with_unfolding_all exact hAsec
    · with_unfolding_all exact (hWsec j)
  have hHess (Z : E × E) (j : Fin (Module.finrank Real E)) :
      Continuous (fun z : P ↦
        hessianSec (I := I) (S.base.connection (tau z))
          (metricCov_smooth (I := I) (S.base.metric (tau z)))
          (S.scalar (tau z)) (scalarSmoothOfSolution (I := I) S (tau z)) (b z)
          (vec2 (Yv Z z) (Wv j z))) := by
    apply (scalarHess_cont (I := I) S hS).eval_continuous
      (P := P) htau (fun z ↦ hreg z z.2) hb
    intro i
    fin_cases i
    · with_unfolding_all exact (hYsec Z)
    · with_unfolding_all exact (hWsec j)
  have hRic (Z : E × E) (j : Fin (Module.finrank Real E)) :
      Continuous (fun z : P ↦
        S.ricciAt (tau z) (b z) (vec2 (Pv Z z) (Wv j z))) := by
    have h := hS.ricciCont.eval_continuous (P := P) htau
      (fun z ↦ D.regular_subset (hreg z z.2)) hb (v := fun i z ↦
        vec2 (Pv Z z) (Wv j z) i) (by
          intro i
          fin_cases i
          · with_unfolding_all exact (hPsec Z)
          · with_unfolding_all exact (hWsec j))
    simpa only [SolutionOn.ricciAt, SolutionOn.ricci,
      SolutionFamily.ricci_apply] using h
  have hCov (Z : E × E) (j : Fin (Module.finrank Real E)) :
      Continuous (fun z : P ↦
        lRegularizedJacobiCov S T z (b z) (Yv Z z) (A z) (Pv Z z) (Wv j z)) := by
    have h0 := hRm Z j
    have h1 := hHess Z j
    have h2 := hRic Z j
    have h3 : Continuous (fun z : P ↦ totalNabla0SFun (𝕜 := Real) (I := I) 2
        (S.base.connection (tau z)) (S.ricci (tau z)) (b z)
        (vec3 (A z) (Yv Z z) (Wv j z))) := by
      apply (nablaRicci_cont (I := I) S hS).eval_continuous
        (P := P) htau (fun z ↦ hreg z z.2) hb
      intro i
      fin_cases i
      · with_unfolding_all exact hAsec
      · with_unfolding_all exact (hYsec Z)
      · with_unfolding_all exact (hWsec j)
    have h4 : Continuous (fun z : P ↦ totalNabla0SFun (𝕜 := Real) (I := I) 2
        (S.base.connection (tau z)) (S.ricci (tau z)) (b z)
        (vec3 (Yv Z z) (A z) (Wv j z))) := by
      apply (nablaRicci_cont (I := I) S hS).eval_continuous
        (P := P) htau (fun z ↦ hreg z z.2) hb
      intro i
      fin_cases i
      · with_unfolding_all exact (hYsec Z)
      · with_unfolding_all exact hAsec
      · with_unfolding_all exact (hWsec j)
    have h5 : Continuous (fun z : P ↦ totalNabla0SFun (𝕜 := Real) (I := I) 2
        (S.base.connection (tau z)) (S.ricci (tau z)) (b z)
        (vec3 (Wv j z) (A z) (Yv Z z))) := by
      apply (nablaRicci_cont (I := I) S hS).eval_continuous
        (P := P) htau (fun z ↦ hreg z z.2) hb
      intro i
      fin_cases i
      · with_unfolding_all exact (hWsec j)
      · with_unfolding_all exact hAsec
      · with_unfolding_all exact (hYsec Z)
    have hs : Continuous (fun z : P ↦ (z : Real)) := continuous_subtype_val
    have hc2 : Continuous (fun z : P ↦ 2 * (z : Real) ^ 2) :=
      continuous_const.mul (hs.pow 2)
    have hc4 : Continuous (fun z : P ↦ 4 * (z : Real)) :=
      continuous_const.mul hs
    have hc2s : Continuous (fun z : P ↦ 2 * (z : Real)) :=
      continuous_const.mul hs
    have hall := (((((h0.neg.add
      (hc2.mul h1)).sub (hc4.mul h2)).add (hc2s.mul h3)).sub
        (hc2s.mul h4)).sub (hc2s.mul h5))
    rw [show (fun z : P ↦
        lRegularizedJacobiCov S T z (b z) (Yv Z z) (A z) (Pv Z z) (Wv j z)) =
      fun z : P ↦
        -S.base.rm04 (tau z) (b z)
            (vec4 (Yv Z z) (A z) (A z) (Wv j z)) +
          2 * (z : Real) ^ 2 *
            hessianSec (I := I) (S.base.connection (tau z))
              (metricCov_smooth (I := I) (S.base.metric (tau z)))
              (S.scalar (tau z)) (scalarSmoothOfSolution (I := I) S (tau z)) (b z)
              (vec2 (Yv Z z) (Wv j z)) -
          4 * (z : Real) *
            S.ricciAt (tau z) (b z) (vec2 (Pv Z z) (Wv j z)) +
          2 * (z : Real) * totalNabla0SFun (𝕜 := Real) (I := I) 2
            (S.base.connection (tau z)) (S.ricci (tau z)) (b z)
            (vec3 (A z) (Yv Z z) (Wv j z)) -
          2 * (z : Real) * totalNabla0SFun (𝕜 := Real) (I := I) 2
            (S.base.connection (tau z)) (S.ricci (tau z)) (b z)
            (vec3 (Yv Z z) (A z) (Wv j z)) -
          2 * (z : Real) * totalNabla0SFun (𝕜 := Real) (I := I) 2
            (S.base.connection (tau z)) (S.ricci (tau z)) (b z)
            (vec3 (Wv j z) (A z) (Yv Z z)) by
        funext z
        simpa only [tau] using
          lRegularizedJacobiCov_apply (I := I) S T z (b z)
            (Yv Z z) (A z) (Pv Z z) (Wv j z)]
    exact hall
  have hInv (i j : Fin (Module.finrank Real E)) :
      Continuous (fun z : P ↦
        chartInvGramMatrix (I := I) (S.base.metric (tau z)) x0 (b z) i j) := by
    have hraw := MetricFamilySmoothOn.chartInvGramOnE_continuousOn
      (I := I) (g_fam := S.family.metric) hS.smoothMetric
      (J := D.regular) (fun _ ht ↦ ht) x0 i j
    have hcomp := hraw.comp_continuous (htau.prodMk hu)
      (fun z ↦ ⟨hreg z z.2, hu_mem z⟩)
    refine hcomp.congr (fun z ↦ ?_)
    change chartInvGramMatrix (I := I) (S.family.metric (tau z)) x0
        ((extChartAt I x0).symm (u z)) i j =
      chartInvGramMatrix (I := I) (S.base.metric (tau z)) x0 (b z) i j
    rw [hcoord z]
    rfl
  have hForce (Z : E × E) : Continuous (fun z : P ↦
      lRegularizedForceChart S T z x0 (b z) (A z) Z) := by
    have hsum : Continuous (fun z : P ↦
        ∑ i : Fin (Module.finrank Real E),
          (∑ j : Fin (Module.finrank Real E),
            chartInvGramMatrix (I := I) (S.base.metric (tau z)) x0 (b z) i j *
              lRegularizedJacobiCov S T z (b z) (Yv Z z) (A z) (Pv Z z) (Wv j z)) •
            DifferentialGeometry.Tensor.Coordinates.chartModelBasis E i) := by
      refine continuous_finsetSum _ (fun i _ ↦ ?_)
      refine (continuous_finsetSum _ (fun j _ ↦
        (hInv i j).mul (hCov Z j))).smul continuous_const
    refine hsum.congr (fun z ↦ ?_)
    symm
    rw [lRegularizedForceChart_apply]
    let cv : ∀ x : M, TangentSpace I x →ₗ[Real] Real := fun x ↦
      lRegularizedJacobiCov S T z x
        (trivFromE (I := I) x0 x Z.1)
        (trivFromE (I := I) x0 x (a z))
        (trivFromE (I := I) x0 x Z.2)
    change trivToE (I := I) x0 (b z)
        (metricSharp (I := I) (S.base.metric (tau z)) (b z) (cv (b z))) = _
    have hsharp := trivToE_metricSharp (I := I)
      (S.base.metric (tau z)) x0 cv (hbase z)
    with_unfolding_all exact hsharp
  have haCoord (i : Fin (Module.finrank Real E)) :
      Continuous (fun z : P ↦
        Geometry.Riemannian.Geodesic.chartCoord (E := E) i (a z)) := by
    exact (((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).coord i).toContinuousLinearMap.continuous).comp
      (by simpa only [P] using ha)
  have hGamma (i j k : Fin (Module.finrank Real E)) :
      Continuous (fun z : P ↦ chartChristoffel (I := I)
        (S.base.metric (tau z)) x0 i j k (u z)) := by
    have hraw := MetricFamilySmoothOn.chartChristoffelOnE_continuousOn
      (I := I) (g_fam := S.family.metric) hS.smoothMetric
      (J := D.regular) (fun _ ht ↦ ht) D.regular_isOpen.uniqueDiffOn x0 i j k
    have hcomp := hraw.comp_continuous (htau.prodMk hu)
      (fun z ↦ ⟨hreg z z.2, hu_mem z⟩)
    have hfun :
        (fun p : Real × E ↦ chartChristoffel (I := I)
          (S.base.metric p.1) x0 i j k p.2) ∘ (fun z : P ↦ (tau z, u z)) =
        (fun z : P ↦ chartChristoffel (I := I)
          (S.base.metric (tau z)) x0 i j k (u z)) := by
      rfl
    simp only [SolutionOn.family_metric] at hcomp
    rw [hfun] at hcomp
    exact hcomp
  have hGApp (w : E) : Continuous (fun z : P ↦
      Geometry.Riemannian.Geodesic.chartChristoffelContraction (I := I)
        (S.base.metric (tau z)) x0 (a z) w (u z)) := by
    unfold Geometry.Riemannian.Geodesic.chartChristoffelContraction
    refine continuous_finsetSum _ (fun k _ ↦ ?_)
    refine (continuous_finsetSum _ (fun i _ ↦
      continuous_finsetSum _ (fun j _ ↦ ?_))).smul continuous_const
    exact ((hGamma i j k).mul (haCoord i)).mul continuous_const
  have hEval (Z : E × E) : Continuous (fun z : P ↦
      lRegularizedJacobiCLM S T z x0 (b z) (A z) (a z) (u z) Z) := by
    rw [show (fun z : P ↦
        lRegularizedJacobiCLM S T z x0 (b z) (A z) (a z) (u z) Z) =
      fun z : P ↦
        (Z.2 - Geometry.Riemannian.Geodesic.chartChristoffelContraction
            (I := I) (S.base.metric (tau z)) x0 (a z) Z.1 (u z),
          lRegularizedForceChart S T z x0 (b z) (A z) Z -
            Geometry.Riemannian.Geodesic.chartChristoffelContraction
              (I := I) (S.base.metric (tau z)) x0 (a z) Z.2 (u z)) by
        funext z
        simpa only [tau] using
          lRegularizedJacobiCLM_apply (I := I) S T z x0 (b z) (A z) (a z) (u z) Z]
    exact (continuous_const.sub (hGApp Z.1)).prodMk
      ((hForce Z).sub (hGApp Z.2))
  rw [continuous_iff_continuousAt]
  intro z
  refine DifferentialGeometry.Tensor.Tensor0SInnerSectionContinuity.continuousAt_clm_of_basis_continuousAt
      (v := Module.finBasis Real (E × E)) ?_
  intro i
  exact (hEval (Module.finBasis Real (E × E) i)).continuousAt

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
omit [InnerProductSpace Real E] in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
theorem lRegularizedJacobi_unique
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S) (T : Real)
    {alpha : Real → M} {Y Y' : ∀ s, TangentSpace I (alpha s)}
    {J : Set Real} {s0 : Real}
    (hJopen : IsOpen J) (hJconn : IsPreconnected J) (hs0 : s0 ∈ J)
    (hreg : ∀ s ∈ J, T - s ^ 2 ∈ D.regular)
    (hvel : ∀ s ∈ J, DifferentiableAt Real
      (chartRepAt (I := I) alpha
        (fun r ↦ lVelocity (I := I) alpha r) s) s)
    (hY : IsLRegularizedJacobi S T alpha Y J)
    (hY' : IsLRegularizedJacobi S T alpha Y' J)
    (h0 : Y s0 = Y' s0)
    (hD0 : covDerivAlong (I := I) (S.base.metric (T - s0 ^ 2)) alpha Y s0 =
      covDerivAlong (I := I) (S.base.metric (T - s0 ^ 2)) alpha Y' s0) :
    Set.EqOn Y Y' J := by
  classical
  let A : ∀ s, TangentSpace I (alpha s) := fun s ↦
    lVelocity (I := I) alpha s
  let P : ∀ s, TangentSpace I (alpha s) := fun s ↦
    covDerivAlong (I := I) (S.base.metric (T - s ^ 2)) alpha Y s
  let P' : ∀ s, TangentSpace I (alpha s) := fun s ↦
    covDerivAlong (I := I) (S.base.metric (T - s ^ 2)) alpha Y' s
  let za : Real → TangentBundle I M × TangentBundle I M := fun s ↦
    (TotalSpace.mk' E (alpha s) (Y s), TotalSpace.mk' E (alpha s) (P s))
  let zb : Real → TangentBundle I M × TangentBundle I M := fun s ↦
    (TotalSpace.mk' E (alpha s) (Y' s), TotalSpace.mk' E (alpha s) (P' s))
  let U : Set Real := {s | za s = zb s} ∩ J
  have halpha : ContinuousOn alpha J := by
    intro s hs
    exact (hY s hs).1.continuousAt.continuousWithinAt
  have hPgerm (V : ∀ s, TangentSpace I (alpha s))
      (hV : IsLRegularizedJacobi S T alpha V J) (s : Real) (hs : s ∈ J) :
      DifferentiableAt Real
        (chartRepAt (I := I) alpha
          (fun r ↦ covDerivAlong (I := I)
            (S.base.metric (T - r ^ 2)) alpha V r) s) s := by
    apply lRegularizedJacobiVelocity_diff (I := I) S hS T alpha V s (hreg s hs)
    · filter_upwards [hJopen.mem_nhds hs] with r hr
      exact (hV r hr).1
    · exact (hV s hs).2.1
    · simpa only [A] using hvel s hs
    · exact (hV s hs).2.2.1
  have hza : ContinuousOn za J := by
    apply ContinuousOn.prodMk
    · apply sectionAlongCurve_continuousOn_totalSpace (I := I) alpha Y halpha
      intro s hs
      exact (hY s hs).2.1
    · apply sectionAlongCurve_continuousOn_totalSpace (I := I) alpha P halpha
      intro s hs
      simpa only [P] using hPgerm Y hY s hs
  have hzb : ContinuousOn zb J := by
    apply ContinuousOn.prodMk
    · apply sectionAlongCurve_continuousOn_totalSpace (I := I) alpha Y' halpha
      intro s hs
      exact (hY' s hs).2.1
    · apply sectionAlongCurve_continuousOn_totalSpace (I := I) alpha P' halpha
      intro s hs
      simpa only [P'] using hPgerm Y' hY' s hs
  have hUopen : IsOpen U := by
    rw [isOpen_iff_mem_nhds]
    intro s hs
    have hsJ : s ∈ J := hs.2
    let x0 := alpha s
    have hsrcs : alpha s ∈ (chartAt H x0).source := by
      exact mem_chart_source H (alpha s)
    have hpre : alpha ⁻¹' (chartAt H x0).source ∈ nhds s :=
      (hY s hsJ).1.continuousAt.preimage_mem_nhds
        ((chartAt H x0).open_source.mem_nhds hsrcs)
    obtain ⟨c, d, hscd, hcd⟩ := mem_nhds_iff_exists_Ioo_subset.mp
      (inter_mem (hJopen.mem_nhds hsJ) hpre)
    let y := chartRepAtBase (I := I) x0 alpha Y
    let y' := chartRepAtBase (I := I) x0 alpha Y'
    let a := chartRepAtBase (I := I) x0 alpha A
    let p := chartRepAtBase (I := I) x0 alpha P
    let p' := chartRepAtBase (I := I) x0 alpha P'
    let z : Real → E × E := fun r ↦ (y r, p r)
    let z' : Real → E × E := fun r ↦ (y' r, p' r)
    let C : Real → (E × E →L[Real] E × E) := fun r ↦
      lRegularizedJacobiCLM S T r x0 (alpha r) (A r) (a r)
        (chartCurve (I := I) x0 alpha r)
    have hsubJ : Ioo c d ⊆ J := fun r hr ↦ (hcd hr).1
    have hsrc : ∀ r ∈ Ioo c d, alpha r ∈ (chartAt H x0).source :=
      fun r hr ↦ (hcd hr).2
    have halphaI : ContinuousOn alpha (Ioo c d) := halpha.mono hsubJ
    have haI : ContinuousOn a (Ioo c d) := by
      intro r hr
      exact (chartRep_base_diff (I := I) alpha A r x0
        (hY r (hsubJ hr)).1 (hsrc r hr)
        (by simpa only [A] using hvel r (hsubJ hr))).continuousAt.continuousWithinAt
    have hC : ContinuousOn C (Ioo c d) := by
      rw [continuousOn_iff_continuous_domRestrict]
      have hraw := lRegularizedJacobianCLM_cont (I := I) S hS T x0 (Ioo c d) alpha a
        (continuousOn_iff_continuous_domRestrict.mp halphaI)
        (continuousOn_iff_continuous_domRestrict.mp haI) hsrc
        (fun r hr ↦ hreg r (hsubJ hr))
      refine hraw.congr (fun r ↦ ?_)
      change lRegularizedJacobiCLM S T r x0 (alpha r)
          (trivFromE (I := I) x0 (alpha r) (a r)) (a r)
          (chartCurve (I := I) x0 alpha r) = C r
      have hbase : alpha r ∈
          (trivializationAt E (TangentSpace I) x0).baseSet := by
        rw [TangentBundle.trivializationAt_baseSet]
        exact hsrc r r.2
      rw [show a r = trivToE (I := I) x0 (alpha r) (A r) by
        rfl, trivFromE_trivToE (I := I) x0 hbase]
      rfl
    have hz (r : Real) (hr : r ∈ Ioo c d) :
        HasDerivAt z (C r (z r)) r := by
      simpa only [A, P, y, a, p, z, C] using
        lRegularizedJacobi_state_clm (I := I) S hS T x0 alpha Y r
          (hreg r (hsubJ hr)) (hsrc r hr)
          (by
            filter_upwards [hJopen.mem_nhds (hsubJ hr)] with q hq
            exact (hY q hq).1)
          (hvel r (hsubJ hr)) (hY r (hsubJ hr))
    have hz' (r : Real) (hr : r ∈ Ioo c d) :
        HasDerivAt z' (C r (z' r)) r := by
      simpa only [A, P', y', a, p', z', C] using
        lRegularizedJacobi_state_clm (I := I) S hS T x0 alpha Y' r
          (hreg r (hsubJ hr)) (hsrc r hr)
          (by
            filter_upwards [hJopen.mem_nhds (hsubJ hr)] with q hq
            exact (hY' q hq).1)
          (hvel r (hsubJ hr)) (hY' r (hsubJ hr))
    have hYs : Y s = Y' s :=
      TotalSpace.mk_inj.mp (congrArg Prod.fst hs.1)
    have hPs : P s = P' s :=
      TotalSpace.mk_inj.mp (congrArg Prod.snd hs.1)
    have hzs : z s = z' s := by
      apply Prod.ext
      · simp only [z, z', y, y', chartRepAtBase_apply, hYs]
      · simp only [z, z', p, p', chartRepAtBase_apply, hPs]
    have heq : Set.EqOn z z' (Ioo c d) :=
      linearODE_unique_on_Ioo hscd hC hz hz' hzs
    apply Filter.mem_of_superset (isOpen_Ioo.mem_nhds hscd)
    intro r hr
    refine ⟨?_, hsubJ hr⟩
    have hbase : alpha r ∈
        (trivializationAt E (TangentSpace I) x0).baseSet := by
      rw [TangentBundle.trivializationAt_baseSet]
      exact hsrc r hr
    have hcoord := heq hr
    have hYr : Y r = Y' r := by
      rw [← trivFromE_trivToE (I := I) x0 hbase (Y r),
        ← trivFromE_trivToE (I := I) x0 hbase (Y' r)]
      exact congrArg (trivFromE (I := I) x0 (alpha r))
        (by with_unfolding_all exact congrArg Prod.fst hcoord)
    have hPr : P r = P' r := by
      rw [← trivFromE_trivToE (I := I) x0 hbase (P r),
        ← trivFromE_trivToE (I := I) x0 hbase (P' r)]
      exact congrArg (trivFromE (I := I) x0 (alpha r))
        (by with_unfolding_all exact congrArg Prod.snd hcoord)
    apply Prod.ext
    · exact TotalSpace.mk_inj.mpr hYr
    · exact TotalSpace.mk_inj.mpr hPr
  have hclosed : closure U ∩ J ⊆ U := by
    change closure ({s | za s = zb s} ∩ J) ∩ J ⊆ {s | za s = zb s} ∩ J
    rw [inter_comm (closure ({s | za s = zb s} ∩ J)) J,
      ← Subtype.image_preimage_val J (closure ({s | za s = zb s} ∩ J)),
      inter_comm {s | za s = zb s} J,
      ← Subtype.image_preimage_val J {s | za s = zb s},
      image_subset_image_iff Subtype.val_injective, preimage_ofPred_eq]
    intro s hs
    rw [mem_ofPred_eq, Set.mem_eq_mem, ← closure_subtype] at hs
    revert hs s
    apply IsClosed.closure_subset (isClosed_eq _ _)
    · rw [continuous_iff_continuousAt]
      rintro ⟨s, hs⟩
      have hza_at : ContinuousAt za s :=
        (hza s hs).continuousAt (hJopen.mem_nhds hs)
      apply ContinuousAt.comp'
      · simpa using hza_at
      · exact continuousAt_subtype_val
    · rw [continuous_iff_continuousAt]
      rintro ⟨s, hs⟩
      have hzb_at : ContinuousAt zb s :=
        (hzb s hs).continuousAt (hJopen.mem_nhds hs)
      apply ContinuousAt.comp'
      · simpa using hzb_at
      · exact continuousAt_subtype_val
  have hstate : za s0 = zb s0 := by
    apply Prod.ext
    · exact TotalSpace.mk_inj.mpr h0
    · exact TotalSpace.mk_inj.mpr (by simpa only [P, P'] using hD0)
  have hsub : J ⊆ U := by
    apply hJconn.subset_of_closure_inter_subset hUopen
    · exact ⟨s0, ⟨hs0, hstate, hs0⟩⟩
    · exact hclosed
  intro s hs
  exact TotalSpace.mk_inj.mp (congrArg Prod.fst (hsub hs).1)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
omit [InnerProductSpace Real E] in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
theorem covDerivAlong_lRegularizedJacobiField_ne_zero
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S) (T : Real) (x : M)
    (Z V : TangentSpace I x) {c : Real}
    (hcpos : 0 < c) (hc : c ∈ lRegularizedDomain S T x Z)
    (hV : V ≠ 0)
    (hzero : lRegularizedJacobiField S T x Z V c = 0) :
    covDerivAlong (I := I) (S.base.metric (T - c ^ 2))
        (lRegularizedCurve S T x Z) (lRegularizedJacobiField S T x Z V) c ≠ 0 := by
  intro hDc
  let alpha : Real → M := lRegularizedCurve S T x Z
  let Y : ∀ s, TangentSpace I (alpha s) :=
    lRegularizedJacobiField S T x Z V
  let J : Set Real := lRegularizedDomain S T x Z
  have hJopen : IsOpen J := lRegularizedDomain_isOpen S T x Z
  have hJconn : IsPreconnected J := lRegularizedDomain_preconn S T x Z
  have hcJ : c ∈ J := hc
  have h0J : (0 : Real) ∈ J := by
    exact lRegularizedDomain_segment S T x Z hc le_rfl hcpos.le
  have hreg : ∀ s ∈ J, T - s ^ 2 ∈ D.regular := by
    intro s hs
    exact lRegularizedDomain_regularity S T x Z hs
  let z : E := Z
  have hvel : ∀ s ∈ J, DifferentiableAt Real
      (chartRepAt (I := I) alpha
        (fun r ↦ lVelocity (I := I) alpha r) s) s := by
    intro s hs
    have hpair : ContMDiffAt 𝓘(Real, Real)
        (𝓘(Real, E).prod 𝓘(Real, Real)) ∞
        (fun r : Real ↦ (z, r)) s :=
      (contMDiff_const.prodMk contMDiff_id).contMDiffAt
    have hcurve : ContMDiffAt 𝓘(Real, Real) I ∞
        (lRegularizedCurve S T x Z) s := by
      with_unfolding_all exact (lRegularizedCurve_smooth S hS T x hs).comp s hpair
    simpa only [alpha, lVelocity] using
      velocity_rep_diffAt (I := I) (lRegularizedCurve S T x Z) s
        hcurve
  have hY : IsLRegularizedJacobi S T alpha Y J := by
    exact lRegularizedCurve_jacobi S hS T x Z V J (fun _ hs ↦ hs)
  have hYsub : IsLRegularizedJacobi S T alpha (fun r ↦ Y r - Y r) J :=
    hY.sub hJopen hY
  let g := S.base.metric (T - c ^ 2)
  have hYdiff : DifferentiableAt Real
      (chartRepAt (I := I) alpha Y c) c :=
    (hY c hcJ).2.1
  have hnegdiff : DifferentiableAt Real
      (chartRepAt (I := I) alpha (fun r ↦ (-1 : Real) • Y r) c) c := by
    rw [chartRepAt_smul]
    exact hYdiff.const_smul (-1 : Real)
  have hDsub : covDerivAlong (I := I) g alpha
      (fun r ↦ Y r - Y r) c = 0 := by
    rw [show (fun r ↦ Y r - Y r) =
      (fun r ↦ Y r + (-1 : Real) • Y r) by
        funext r
        module]
    rw [covDerivAlong_add (I := I) g alpha Y
      (fun r ↦ (-1 : Real) • Y r) c hYdiff hnegdiff,
      covDerivAlong_smul]
    module
  have hfieldc : Y c = Y c - Y c := by
    dsimp only [Y]
    rw [hzero]
    simp
  have hDc' : covDerivAlong (I := I) g alpha Y c = 0 := by
    simpa only [g, alpha, Y] using hDc
  have heq : Set.EqOn Y (fun r ↦ Y r - Y r) J :=
    lRegularizedJacobi_unique S hS T hJopen hJconn hcJ hreg hvel hY hYsub
      hfieldc (hDc'.trans hDsub.symm)
  have hzeroOn : ∀ s ∈ J, Y s = 0 := by
    intro s hs
    have hsEq := heq hs
    rw [hsEq]
    exact sub_self _
  have hEv : Y =ᶠ[𝓝 (0 : Real)]
      fun r ↦ (0 : TangentSpace I (alpha r)) := by
    filter_upwards [hJopen.mem_nhds h0J] with s hs
    exact hzeroOn s hs
  let g0 := S.base.metric T
  have hDEq : covDerivAlong (I := I) g0 alpha Y 0 =
      covDerivAlong (I := I) g0 alpha
        (fun r ↦ (0 : TangentSpace I (alpha r))) 0 :=
    covDerivAlong_congr_of_eventuallyEq (I := I) g0 alpha hEv
  have hDzero : covDerivAlong (I := I) g0 alpha
      (fun r ↦ (0 : TangentSpace I (alpha r))) 0 = 0 := by
    rw [show (fun r ↦ (0 : TangentSpace I (alpha r))) =
      (fun r ↦ (0 : Real) • Y r) by
        funext r
        simp]
    rw [covDerivAlong_smul]
    simp
  have hDY0 : covDerivAlong (I := I) g0 alpha Y 0 = 0 :=
    hDEq.trans hDzero
  have hT : T ∈ D.regular := by
    simpa using hreg 0 h0J
  have hinit := lRegularizedJacobi_d0 S hS T x Z V hT
  have hDY0' : covDerivAlong (I := I) (S.base.metric T)
      (lRegularizedCurve S T x Z) (lRegularizedJacobiField S T x Z V) 0 = 0 := by
    simpa only [g0, alpha, Y] using hDY0
  have htwo : (2 : Real) • V = 0 := hinit.symm.trans hDY0'
  have htwo_ne : (2 : Real) ≠ 0 := by norm_num
  exact hV ((smul_eq_zero.mp htwo).resolve_left htwo_ne)

end DifferentialGeometry.PDE.RicciFlow.Perelman
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Jacobi/Uniqueness.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Index/NegativeDirection.lean ======
section


set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman

open Bundle Filter Set
open scoped Manifold ContDiff Topology

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Riemannian.Variation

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
theorem exists_lRegularizedIndex_split_lt_zero_of_isLConjugate
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S) (T : Real)
    (x : M) (Z : TangentSpace I x) {sigma tau : Real}
    (htau : (Z, tau) ∈ lExpPosDom S T x)
    (hlt : sigma < tau) (hconj : IsLConjugate S T x Z sigma) :
    ∃ gamma : Real → M, ∃ Y0 Y1 : Real → E,
      Set.EqOn gamma (lRegularizedCurve S T x Z)
        (Set.Icc 0 (Real.sqrt tau)) ∧
      IsLRegularizedCurveOn S T gamma
        (Set.uIcc 0 (Real.sqrt tau)) x Z ∧
      ContMDiff (modelWithCornersSelf Real Real) I.tangent (8 : Nat)
        (fun s : Real ↦
          (TotalSpace.mk' E (E := (TangentSpace I : M → Type _))
            (gamma s) (Y0 s) : TangentBundle I M)) ∧
      ContMDiff (modelWithCornersSelf Real Real) I.tangent (8 : Nat)
        (fun s : Real ↦
          (TotalSpace.mk' E (E := (TangentSpace I : M → Type _))
            (gamma s) (Y1 s) : TangentBundle I M)) ∧
      Y0 0 = 0 ∧ Y1 (Real.sqrt tau) = 0 ∧
      Y0 (Real.sqrt sigma) = Y1 (Real.sqrt sigma) ∧
      lRegularizedIndex S T gamma Y0 Y0 0 (Real.sqrt sigma) +
        lRegularizedIndex S T gamma Y1 Y1
          (Real.sqrt sigma) (Real.sqrt tau) < 0 := by
  let alpha : Real → M := lRegularizedCurve S T x Z
  let c : Real := Real.sqrt sigma
  let b : Real := Real.sqrt tau
  obtain ⟨hsdom, V, hVne, hJc⟩ :=
    (isLConjugate_iff_jacobian (I := I) S T x Z sigma).1 hconj
  have hspos : 0 < sigma :=
    ((mem_lExpPosDom (I := I) S T x Z sigma).1 hsdom).1
  have htpos : 0 < tau :=
    ((mem_lExpPosDom (I := I) S T x Z tau).1 htau).1
  have hc0 : 0 < c := by
    simpa only [c] using Real.sqrt_pos.2 hspos
  have hb0 : 0 < b := by
    simpa only [b] using Real.sqrt_pos.2 htpos
  have hcb : c < b := by
    simpa only [c, b] using Real.sqrt_lt_sqrt hspos.le hlt
  have hcdom : c ∈ lRegularizedDomain S T x Z := by
    simpa only [c] using
      ((mem_lExpPosDom (I := I) S T x Z sigma).1 hsdom).2.2
  have hbdom : b ∈ lRegularizedDomain S T x Z := by
    simpa only [b] using
      ((mem_lExpPosDom (I := I) S T x Z tau).1 htau).2.2
  let J : (s : Real) → TangentSpace I (alpha s) :=
    lRegularizedJacobiField S T x Z V
  let P : TangentSpace I (alpha c) :=
    covDerivAlong (I := I) (S.base.metric (T - c ^ 2)) alpha J c
  have hPne : P ≠ 0 := by
    simpa only [P, alpha, J] using
      covDerivAlong_lRegularizedJacobiField_ne_zero (I := I) S hS T x Z V hc0 hcdom hVne
        (by simpa only [c] using hJc)
  obtain ⟨rho, a, d, ha0, hbd, hrho, hrhoEq, _hrhoDeriv,
      _hrhoRange, hJgSmooth, _hpairEq⟩ :=
    exists_lRegularizedJacobiField_smoothGerm (I := I) S hS T x Z V hb0 hbdom
  let gamma : Real → M := fun s ↦ alpha (rho s)
  let Jg : (s : Real) → TangentSpace I (gamma s) := fun s ↦ J (rho s)
  have hseg : Set.Icc (0 : Real) b ⊆ Set.Ioo a d := by
    intro s hs
    exact ⟨ha0.trans_le hs.1, hs.2.trans_lt hbd⟩
  have hrhoGerm : ∀ s ∈ Set.Icc (0 : Real) b,
      rho =ᶠ[nhds s] id := by
    intro s hs
    have hsad := hseg hs
    filter_upwards [Ioo_mem_nhds hsad.1 hsad.2] with r hr
    exact hrhoEq ⟨hr.1.le, hr.2.le⟩
  have hgammaGerm : ∀ s ∈ Set.Icc (0 : Real) b,
      gamma =ᶠ[nhds s] alpha := by
    intro s hs
    filter_upwards [hrhoGerm s hs] with r hr
    simp only [gamma, id_eq, hr]
  have hJgGerm : ∀ s ∈ Set.Icc (0 : Real) b,
      ∀ᶠ r in nhds s, (Jg r : E) = (J r : E) := by
    intro s hs
    filter_upwards [hrhoGerm s hs] with r hr
    change (J (rho r) : E) = (J r : E)
    exact congrArg (fun q : Real ↦ (J q : E)) (by
      simpa only [id_eq] using hr)
  have hgammaEq : Set.EqOn gamma alpha (Set.Icc (0 : Real) b) := by
    intro s hs
    exact (hgammaGerm s hs).self_of_nhds
  have hJgSmooth' : ContMDiff (modelWithCornersSelf Real Real) I.tangent ∞
      (fun s : Real ↦
        (TotalSpace.mk' E (E := (TangentSpace I : M → Type _))
          (gamma s) (Jg s) : TangentBundle I M)) := by
    simpa only [gamma, Jg, alpha, J] using hJgSmooth
  have hgammaSmooth : ContMDiff (modelWithCornersSelf Real Real) I ∞ gamma := by
    intro s
    exact (Bundle.contMDiffAt_totalSpace.mp hJgSmooth'.contMDiffAt).1
  have hgeoRaw := lRegularizedCurve_isLRegularizedCurveOn (I := I) S hS T x Z hb0 hbdom
  have hgeo : IsLRegularizedCurveOn S T gamma (Set.uIcc (0 : Real) b) x Z := by
    have h0Icc : (0 : Real) ∈ Set.Icc (0 : Real) b := ⟨le_rfl, hb0.le⟩
    have h0germ := hgammaGerm 0 h0Icc
    refine ⟨?_, ?_, ?_⟩
    · exact (h0germ.self_of_nhds).trans hgeoRaw.1
    · have hvel : lVelocity (I := I) gamma 0 =
          lVelocity (I := I) alpha 0 := by
        unfold lVelocity
        rw [h0germ.mfderiv_eq (I := 𝓘(Real, Real)) (I' := I)]
        rfl
      exact hvel.trans hgeoRaw.2.1
    · intro s hs
      have hsIcc : s ∈ Set.Icc (0 : Real) b := by
        simpa only [Set.uIcc_of_le hb0.le] using hs
      exact lRegularizedData_congr S T s (hgammaGerm s hsIcc)
        (hgeoRaw.2.2 s hs)
  obtain ⟨W, hWsmooth, hW0, hWb, hWc⟩ :=
    DifferentialGeometry.Geometry.Riemannian.exists_contMDiff_vectorFieldAlong_zero_endpoints
      (I := I) gamma hgammaSmooth 0 c b P
  have hreg0c : ∀ s ∈ Set.uIcc (0 : Real) c,
      T - s ^ 2 ∈ D.regular := by
    intro s hs
    have hs' : s ∈ Set.Icc (0 : Real) c := by
      simpa only [Set.uIcc_of_le hc0.le] using hs
    have hsBig : s ∈ Set.uIcc (0 : Real) b := by
      rw [Set.uIcc_of_le hb0.le]
      exact ⟨hs'.1, hs'.2.trans hcb.le⟩
    exact (hgeo.2.2 s hsBig).1
  have hregcb : ∀ s ∈ Set.uIcc c b,
      T - s ^ 2 ∈ D.regular := by
    intro s hs
    have hs' : s ∈ Set.Icc c b := by
      simpa only [Set.uIcc_of_le hcb.le] using hs
    have hsBig : s ∈ Set.uIcc (0 : Real) b := by
      rw [Set.uIcc_of_le hb0.le]
      exact ⟨hc0.le.trans hs'.1, hs'.2⟩
    exact (hgeo.2.2 s hsBig).1
  have hJ2 : ContMDiff (modelWithCornersSelf Real Real) I.tangent 2
      (fun s : Real ↦
        (TotalSpace.mk' E (E := (TangentSpace I : M → Type _))
          (gamma s) (Jg s) : TangentBundle I M)) :=
    hJgSmooth'.of_le (by decide :
      (2 : WithTop ℕ∞) ≤ (↑(⊤ : ℕ∞) : WithTop ℕ∞))
  have hW2 : ContMDiff (modelWithCornersSelf Real Real) I.tangent 2
      (fun s : Real ↦
        (TotalSpace.mk' E (E := (TangentSpace I : M → Type _))
          (gamma s) (W s) : TangentBundle I M)) :=
    hWsmooth.of_le (by decide :
      (2 : WithTop ℕ∞) ≤ (↑(⊤ : ℕ∞) : WithTop ℕ∞))
  have hJJgInt := intervalIntegrable_lRegularizedIndexIntegrand_of_contMDiff (I := I) S hS T 0 c gamma Jg Jg
    hJ2 hJ2 hreg0c
  have hJWgInt := intervalIntegrable_lRegularizedIndexIntegrand_of_contMDiff (I := I) S hS T 0 c gamma Jg W
    hJ2 hW2 hreg0c
  have hWW0c := intervalIntegrable_lRegularizedIndexIntegrand_of_contMDiff (I := I) S hS T 0 c gamma W W
    hW2 hW2 hreg0c
  have hWWcb := intervalIntegrable_lRegularizedIndexIntegrand_of_contMDiff (I := I) S hS T c b gamma W W
    hW2 hW2 hregcb
  have hprefixIcc : Set.Icc (0 : Real) c ⊆ Set.Icc (0 : Real) b := by
    intro s hs
    exact ⟨hs.1, hs.2.trans hcb.le⟩
  have hAlphaGerm : ∀ s ∈ Set.Ioo (0 : Real) c,
      alpha =ᶠ[nhds s] gamma := by
    intro s hs
    exact (hgammaGerm s (hprefixIcc ⟨hs.1.le, hs.2.le⟩)).symm
  have hJGerm : ∀ s ∈ Set.Ioo (0 : Real) c,
      ∀ᶠ r in nhds s, (J r : E) = (Jg r : E) := by
    intro s hs
    exact Filter.EventuallyEq.symm
      (hJgGerm s (hprefixIcc ⟨hs.1.le, hs.2.le⟩))
  have hWGerm : ∀ s ∈ Set.Ioo (0 : Real) c,
      ∀ᶠ r in nhds s, (W r : E) = (W r : E) :=
    fun _ _ ↦ Eventually.of_forall fun _ ↦ rfl
  have hJJInt : IntervalIntegrable (lRegularizedIndexIntegrand S T alpha J J)
      MeasureTheory.volume 0 c :=
    (intervalIntegrable_lRegularizedIndexIntegrand_congr_of_eventuallyEq (I := I) S T J J Jg Jg 0 c hc0.le
      hAlphaGerm hJGerm hJGerm).2 hJJgInt
  have hJWInt : IntervalIntegrable (lRegularizedIndexIntegrand S T alpha J W)
      MeasureTheory.volume 0 c :=
    (intervalIntegrable_lRegularizedIndexIntegrand_congr_of_eventuallyEq (I := I) S T J W Jg W 0 c hc0.le
      hAlphaGerm hJGerm hWGerm).2 hJWgInt
  have hAlphaMdiff : ∀ s ∈ Set.uIcc (0 : Real) c,
      ∀ᶠ r in nhds s,
        MDifferentiableAt (modelWithCornersSelf Real Real) I alpha r := by
    intro s hs
    have hsIcc : s ∈ Set.Icc (0 : Real) c := by
      simpa only [Set.uIcc_of_le hc0.le] using hs
    have hsdom : s ∈ lRegularizedDomain S T x Z :=
      lRegularizedDomain_segment S T x Z hcdom hsIcc.1 hsIcc.2
    filter_upwards [(lRegularizedDomain_isOpen S T x Z).mem_nhds hsdom] with r hr
    let z : E := Z
    have hpair : ContMDiffAt 𝓘(Real, Real)
        (𝓘(Real, E).prod 𝓘(Real, Real)) ∞
        (fun q : Real ↦ (z, q)) r :=
      (contMDiff_const.prodMk contMDiff_id).contMDiffAt
    have hcurve : ContMDiffAt 𝓘(Real, Real) I ∞ alpha r := by
      with_unfolding_all exact
        (lRegularizedCurve_smooth S hS T x hr).comp r hpair
    exact hcurve.mdifferentiableAt (by simp)
  have hA : ∀ s ∈ Set.uIcc (0 : Real) c, DifferentiableAt Real
      (chartRepAt (I := I) alpha
        (fun r ↦ lVelocity (I := I) alpha r) s) s := by
    intro s hs
    have hs' : s ∈ Set.Icc (0 : Real) c := by
      simpa only [Set.uIcc_of_le hc0.le] using hs
    have hsBig : s ∈ Set.uIcc (0 : Real) b := by
      rw [Set.uIcc_of_le hb0.le]
      exact ⟨hs'.1, hs'.2.trans hcb.le⟩
    simpa only [alpha] using (hgeoRaw.2.2 s hsBig).2.2.1
  have hJacobian : IsLRegularizedJacobi S T alpha J (Set.uIcc (0 : Real) c) := by
    simpa only [alpha, J] using lRegularizedCurve_jacobi S hS T x Z V
      (Set.uIcc (0 : Real) c) (fun s hs ↦ by
        have hs' : s ∈ Set.Icc (0 : Real) c := by
          simpa only [Set.uIcc_of_le hc0.le] using hs
        exact lRegularizedDomain_segment S T x Z hcdom hs'.1 hs'.2)
  have hJdiff : ∀ s ∈ Set.uIcc (0 : Real) c,
      DifferentiableAt Real (chartRepAt (I := I) alpha J s) s := by
    intro s hs
    exact (hJacobian s hs).2.1
  have hWdiff : ∀ s ∈ Set.uIcc (0 : Real) c,
      DifferentiableAt Real (chartRepAt (I := I) alpha W s) s := by
    intro s hs
    have hs' : s ∈ Set.Icc (0 : Real) c := by
      simpa only [Set.uIcc_of_le hc0.le] using hs
    have hrep :=
      DifferentialGeometry.Geometry.Riemannian.chartRep_congr_curve
        (I := I) W W (hgammaGerm s (hprefixIcc hs')).symm
          (Eventually.of_forall fun _ ↦ rfl)
    exact hrep.differentiableAt_iff.mpr
      (chartRep_diff (I := I) gamma W hWsmooth s)
  have hYY : lRegularizedIndex S T alpha J J 0 c = 0 := by
    have hgreen := lRegularizedIndex_eq_half_boundary_of_isLRegularizedJacobi (I := I) S hS T alpha J J 0 c
      hreg0c hAlphaMdiff hA hJacobian hJdiff hJJInt
    rw [hgreen]
    have hJ0 : J 0 = 0 := by
      simpa only [J, alpha] using lRegularizedJacobi_zero S T x Z V
    have hJc' : J c = 0 := by
      simpa only [J, c] using hJc
    rw [hJ0, hJc']
    simp
  have hWc' : W c = (c * (b - c)) • P := by
    rw [sub_zero] at hWc
    with_unfolding_all exact hWc
  have hYW : 0 < lRegularizedIndex S T alpha J W 0 c :=
    lRegularizedIndex_cross_pos_of_isLRegularizedJacobi (I := I) S hS T alpha J W c b hc0 hcb
      hreg0c hAlphaMdiff hA hJacobian hWdiff hJWInt hW0
      (by with_unfolding_all exact hWc') hPne
  have hYYeq : lRegularizedIndex S T alpha J J 0 c =
      lRegularizedIndex S T gamma Jg Jg 0 c := by
    apply lRegularizedIndex_congr_of_eventuallyEq (I := I) S T J J Jg Jg
    · intro s hs
      have hs' : s ∈ Set.Ioo (0 : Real) c := by
        simpa only [Set.uIoo_of_le hc0.le] using hs
      exact hAlphaGerm s hs'
    · intro s hs
      have hs' : s ∈ Set.Ioo (0 : Real) c := by
        simpa only [Set.uIoo_of_le hc0.le] using hs
      exact hJGerm s hs'
    · intro s hs
      have hs' : s ∈ Set.Ioo (0 : Real) c := by
        simpa only [Set.uIoo_of_le hc0.le] using hs
      exact hJGerm s hs'
  have hYWeq : lRegularizedIndex S T alpha J W 0 c =
      lRegularizedIndex S T gamma Jg W 0 c := by
    apply lRegularizedIndex_congr_of_eventuallyEq (I := I) S T J W Jg W
    · intro s hs
      have hs' : s ∈ Set.Ioo (0 : Real) c := by
        simpa only [Set.uIoo_of_le hc0.le] using hs
      exact hAlphaGerm s hs'
    · intro s hs
      have hs' : s ∈ Set.Ioo (0 : Real) c := by
        simpa only [Set.uIoo_of_le hc0.le] using hs
      exact hJGerm s hs'
    · intro s hs
      exact Eventually.of_forall fun _ ↦ rfl
  have hJgdiff : ∀ s ∈ Set.uIcc (0 : Real) c,
      DifferentiableAt Real (chartRepAt (I := I) gamma Jg s) s :=
    fun s _ ↦ chartRep_diff (I := I) gamma Jg hJgSmooth' s
  have hWgdiff : ∀ s ∈ Set.uIcc (0 : Real) c,
      DifferentiableAt Real (chartRepAt (I := I) gamma W s) s :=
    fun s _ ↦ chartRep_diff (I := I) gamma W hWsmooth s
  obtain ⟨k, hk⟩ := exists_lRegularizedIndex_split_lt_zero_of_cross_pos
    (I := I) S T gamma Jg W 0 c b
    hJgdiff hWgdiff hJJgInt hJWgInt hWW0c hWWcb
    (hYYeq ▸ hYY) (hYWeq ▸ hYW)
  let JgE : Real → E := fun s ↦ Jg s
  let Y0 : Real → E := fun s ↦ JgE s + k • W s
  let Y1 : Real → E := fun s ↦ k • W s
  have hkW : ContMDiff (modelWithCornersSelf Real Real) I.tangent ∞
      (fun s : Real ↦
        (TotalSpace.mk' E (E := (TangentSpace I : M → Type _))
          (gamma s) (Y1 s) : TangentBundle I M)) := by
    with_unfolding_all exact
      (contMDiff_const (c := k)).smul_bundle hWsmooth
  have hY0smooth : ContMDiff (modelWithCornersSelf Real Real) I.tangent ∞
      (fun s : Real ↦
        (TotalSpace.mk' E (E := (TangentSpace I : M → Type _))
          (gamma s) (Y0 s) : TangentBundle I M)) := by
    with_unfolding_all exact hJgSmooth'.add_bundle hkW
  have hJg0 : Jg 0 = 0 := by
    have h0 : (0 : Real) ∈ Set.Icc (0 : Real) b := ⟨le_rfl, hb0.le⟩
    rw [(hJgGerm 0 h0).self_of_nhds]
    exact lRegularizedJacobi_zero S T x Z V
  have hJgc : Jg c = 0 := by
    rw [(hJgGerm c (hprefixIcc ⟨hc0.le, le_rfl⟩)).self_of_nhds]
    with_unfolding_all exact hJc
  have hJgE0 : JgE 0 = 0 := hJg0
  have hJgEc : JgE c = 0 := hJgc
  refine ⟨gamma, Y0, Y1, ?_, hgeo, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [alpha, b] using hgammaEq
  · exact hY0smooth.of_le (by decide :
      (8 : WithTop ℕ∞) ≤ (↑(⊤ : ℕ∞) : WithTop ℕ∞))
  · exact hkW.of_le (by decide :
      (8 : WithTop ℕ∞) ≤ (↑(⊤ : ℕ∞) : WithTop ℕ∞))
  · change JgE 0 + k • W 0 = 0
    rw [hJgE0, hW0, smul_zero, add_zero]
  · change k • W b = 0
    rw [hWb, smul_zero]
  · change JgE c + k • W c = k • W c
    rw [hJgEc, zero_add]
  · with_unfolding_all exact hk

end DifferentialGeometry.PDE.RicciFlow.Perelman
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Index/NegativeDirection.lean ======
