-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Parabolic/DeTurckRicci/RHS/StrictParabolicity.lean, DifferentialGeometry/Analysis/Parabolic/DeTurckRicci/RHS/Smoothness.lean, DifferentialGeometry/Analysis/Parabolic/DeTurckRicci/LieDerivative/Pairing.lean, DifferentialGeometry/Analysis/Parabolic/DeTurckRicci/RHS/Section.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Analysis.Parabolic.DeTurckRicci.RHS.Defs
import Submission.DG.Analysis.Parabolic.DeTurckRicci.PrincipalSymbol
import Submission.DG.Analysis.Parabolic.QuasiLinear.QuasilinearMetricShortTimeExistence
import Submission.DG.Analysis.Parabolic.RicciLinearization.Variation.InverseGram
import Submission.DG.Analysis.Parabolic.PrincipalSymbol.DeTurck
import Submission.DG.Analysis.Parabolic.DeTurckLinearization.PrincipalSymbol.Remainder
import Submission.DG.Analysis.Parabolic.DeTurckLinearization.MetricFamily.ChartLinearization
import Mathlib.Geometry.Manifold.ContMDiff.Basic
import Submission.DG.Geometry.Metric.LieDerivative.Cartan
import Submission.DG.Geometry.Curvature.CurvatureOperator.Ricci.Basic
import Submission.DG.Geometry.Connection.LeviCivita.Defs
import Submission.DG.Geometry.Connection.TensorNabla.Differentiability.Cotangent
import Submission.DG.Geometry.Metric.DeTurck.VectorField
import Submission.DG.Analysis.Integration.DivergenceTheorem.Local.Formula
import Submission.DG.Geometry.Curvature.Riemann.Ricci
import Submission.DG.Geometry.Curvature.Riemann.Defs
import Submission.DG.Analysis.Spectral.Intrinsic.DeTurckCoefficients.Chart.RemainderPolynomial
import Submission.DG.Analysis.Integration.L2.SmoothSections.Defs
import Submission.DG.Tensor.Mixed.Field
import Submission.DG.Tensor.Multilinear.Curry.FiniteNorm
import Submission.DG.Tensor.RSTensor.Coordinates.Field

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Parabolic/DeTurckRicci/RHS/StrictParabolicity.lean ======
section

open DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator


namespace DifferentialGeometry.Analysis.Parabolic

open Bundle
open scoped Manifold ContDiff
open DifferentialGeometry.PDE
open DifferentialGeometry.PDE.DeTurck
open DifferentialGeometry.PDE.DeTurck.RicciLinearization
open DifferentialGeometry.PDE.DeTurck.DeTurckLinearization
open DifferentialGeometry.Integral.Measure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M]

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem deTurckRicciRHS_isPointwiseSymm
    (g_bg g : SmoothRiemannianMetric I M) (x : M) (v w : TangentSpace I x) :
    deTurckRicciRHS (I := I) g_bg g x v w =
      deTurckRicciRHS (I := I) g_bg g x w v := by
  simp only [deTurckRicciRHS, add_apply,
    smul_apply, smul_eq_mul, lieDerivMetricClm_apply]
  rw [DifferentialGeometry.Geometry.Curvature.ricciTensor_symm (I := I)
        (smoothRiemannianMetricToInfty (I := I) g) x v w,
    DeTurck.lieDerivMetric_isPointwiseSymm (I := I)
      (smoothRiemannianMetricToInfty (I := I) g)
      (DeTurck.deTurckVF (I := I) (smoothRiemannianMetricToInfty (I := I) g)
        (smoothRiemannianMetricToInfty (I := I) g_bg)) x v w]

noncomputable def deTurckRicciRHSChartSecondOrderPart
    (g₀ : SmoothRiemannianMetric I M) :
    ChartMetricPerturbation E → M → Fin (Module.finrank ℝ E) →
      Fin (Module.finrank ℝ E) → E → ℝ :=
  fun h α i j y =>
    (-2 : ℝ) * chartRicciSecondOrderPart (I := I) g₀ α h i j y +
      chartDeTurckCorrectionSecondOrderPart (I := I) g₀ α h i j y

section ReadOff

open DifferentialGeometry.Integral.DivergenceTheorem

variable [I.Boundaryless]

omit [NeZero (Module.finrank ℝ E)] [IsManifold I ∞ M] [SigmaCompactSpace M] [T2Space M]
    [BoundarylessManifold I M] [I.Boundaryless] in
private lemma partialDeriv_testLinearForm (x : M) (ξ : E)
    (p : Fin (Module.finrank ℝ E)) (y : E) :
    DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) p
      (fun z : E => ∑ a : Fin (Module.finrank ℝ E),
        (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ a *
          (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr (z - extChartAt I x x) a) y =
      (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ p := by
  classical
  have hdiff : ∀ a : Fin (Module.finrank ℝ E),
      DifferentiableAt ℝ (fun z : E => (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ a *
        (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr (z - extChartAt I x x) a) y := by
    intro a
    refine (differentiableAt_const _).fun_mul ?_
    have hlin : (fun z : E => (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr (z - extChartAt I x x) a) =
        fun z : E => (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).coord a (z - extChartAt I x x) := by
      funext z; rw [Module.Basis.coord_apply]
    rw [hlin]
    exact (((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).coord a).toContinuousLinearMap.differentiableAt).comp y
      ((differentiableAt_id).sub (differentiableAt_const _))
  rw [partialDeriv_sum Finset.univ _ (fun a _ => hdiff a)]
  have hterm : ∀ a : Fin (Module.finrank ℝ E),
      DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) p (fun z : E => (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ a *
        (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr (z - extChartAt I x x) a) y =
        (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ a * (if p = a then (1 : ℝ) else 0) := by
    intro a
    rw [partialDeriv_const_mul (E := E) ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ a)
      (fun z : E => (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr (z - extChartAt I x x) a) (by
        have hlin : (fun z : E => (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr (z - extChartAt I x x) a) =
            fun z : E => (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).coord a (z - extChartAt I x x) := by
          funext z; rw [Module.Basis.coord_apply]
        rw [hlin]
        exact (((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).coord a).toContinuousLinearMap.differentiableAt).comp y
          ((differentiableAt_id).sub (differentiableAt_const _)))]
    congr 1
    have hlin : (fun z : E => (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr (z - extChartAt I x x) a) =
        fun z : E => (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).coord a (z - extChartAt I x x) := by
      funext z; rw [Module.Basis.coord_apply]
    rw [hlin]
    unfold DifferentialGeometry.Tensor.Coordinates.partialDeriv
    have hfd : HasFDerivAt (fun z : E => (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).coord a (z - extChartAt I x x))
        (((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).coord a).toContinuousLinearMap) y := by
      have h1 : HasFDerivAt (fun z : E => z - extChartAt I x x)
          (ContinuousLinearMap.id ℝ E) y :=
        (hasFDerivAt_id y).sub_const (extChartAt I x x)
      have h2 := (((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).coord a).toContinuousLinearMap.hasFDerivAt
        (x := (y - extChartAt I x x))).comp y h1
      have h3 : (⇑((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).coord a).toContinuousLinearMap ∘
          fun z : E => z - extChartAt I x x) =
          fun z : E => (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).coord a (z - extChartAt I x x) := rfl
      rw [h3] at h2
      simpa using h2
    rw [hfd.fderiv]
    have hap : ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).coord a).toContinuousLinearMap ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) p) =
        (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).coord a ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) p) := rfl
    rw [hap, Module.Basis.coord_apply, Module.Basis.repr_self]
    by_cases hpa : p = a
    · rw [hpa]; simp
    · rw [ite_eq_right hpa, Finsupp.single_eq_of_ne (Ne.symm hpa)]
  rw [Finset.sum_congr rfl (fun a _ => hterm a)]
  rw [Finset.sum_eq_single p]
  · rw [ite_eq_left rfl]; ring
  · intro b _ hb; rw [ite_eq_right (Ne.symm hb)]; ring
  · intro hp; exact absurd (Finset.mem_univ p) hp

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M]
    [BoundarylessManifold I M] [I.Boundaryless] in
private lemma partialDeriv_partialDeriv_symbolTestPerturbation_self (x : M) (ξ : E)
    (t : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ) (ht : ∀ v w, t v w = t w v)
    (p q c d : Fin (Module.finrank ℝ E)) :
    DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) p
        (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) q
          (symbolTestPerturbation (I := I) x x ξ t ht c d)) (extChartAt I x x) =
      (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ p * (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ q *
        formComp (I := I) x t c d := by
  classical
  set y₀ : E := extChartAt I x x with hy₀
  set K : ℝ := formComp (I := I) x t c d with hK
  set L : E → ℝ := fun z : E => ∑ a : Fin (Module.finrank ℝ E),
    (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ a * (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr (z - extChartAt I x x) a with hL
  have hfun : (symbolTestPerturbation (I := I) x x ξ t ht c d) =
      fun z : E => ((1 / 2 : ℝ) * K) * (L z * L z) := by
    funext z
    have hval : symbolTestPerturbation (I := I) x x ξ t ht c d z =
        (1 / 2 : ℝ) * (L z) ^ 2 * formComp (I := I) x t c d := rfl
    rw [hval, hK]; ring
  have hL_diff : ∀ z : E, DifferentiableAt ℝ L z := by
    intro z
    rw [hL]
    refine DifferentiableAt.fun_sum (fun a _ => ?_)
    refine (differentiableAt_const _).fun_mul ?_
    have hlin : (fun z : E => (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr (z - extChartAt I x x) a) =
        fun z : E => (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).coord a (z - extChartAt I x x) := by
      funext w; rw [Module.Basis.coord_apply]
    rw [hlin]
    exact (((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).coord a).toContinuousLinearMap.differentiableAt).comp z
      ((differentiableAt_id).sub (differentiableAt_const _))
  have hinner : DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) q
        (symbolTestPerturbation (I := I) x x ξ t ht c d) =
      fun z : E => ((1 / 2 : ℝ) * K) * (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) q L z * L z +
        L z * DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) q L z) := by
    funext z
    rw [hfun]
    rw [partialDeriv_const_mul (E := E) ((1 / 2 : ℝ) * K) (fun z => L z * L z)
      ((hL_diff z).mul (hL_diff z))]
    rw [partialDeriv_mul (E := E) L L (hL_diff z) (hL_diff z)]
  rw [hinner]
  have hLq : ∀ z : E, DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) q L z = (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ q := by
    intro z; rw [hL]; exact partialDeriv_testLinearForm x ξ q z
  have hgoal_fun : (fun z : E => ((1 / 2 : ℝ) * K) * (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) q L z * L z +
        L z * DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) q L z)) =
      fun z : E => ((1 / 2 : ℝ) * K) *
        ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ q * L z + L z * (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ q) := by
    funext z; rw [hLq z]
  rw [hgoal_fun]
  rw [partialDeriv_const_mul (E := E) ((1 / 2 : ℝ) * K)
    (fun z => (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ q * L z + L z * (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ q)
    (((differentiableAt_const _).mul (hL_diff _)).add
      ((hL_diff _).mul (differentiableAt_const _)))]
  rw [partialDeriv_add (E := E)
    (fun z => (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ q * L z)
    (fun z => L z * (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ q)
    ((differentiableAt_const _).mul (hL_diff _))
    ((hL_diff _).mul (differentiableAt_const _))]
  rw [partialDeriv_const_mul (E := E) ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ q) L (hL_diff _)]
  rw [show (fun z : E => L z * (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ q) =
      fun z : E => (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ q * L z from by funext z; ring]
  rw [partialDeriv_const_mul (E := E) ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ q) L (hL_diff _)]
  rw [hL, partialDeriv_testLinearForm x ξ p (extChartAt I x x)]
  rw [hK]; ring

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M]
    [I.Boundaryless] in
private lemma chartRicciSecondOrderPrincipalSymbol_symbolTestPerturbation
    (g₀ : SmoothRiemannianMetric I M) (x : M) (ξ : E)
    (t : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ) (ht : ∀ v w, t v w = t w v)
    (i k : Fin (Module.finrank ℝ E)) :
    chartRicciSecondOrderPrincipalSymbol (I := I) g₀ x
        (symbolTestPerturbation (I := I) x x ξ t ht) i k (extChartAt I x x) =
      ricciSymbolComp (I := I) g₀ x ξ t i k := by
  classical
  rw [chartRicciSecondOrderPrincipalSymbol_def, ricciSymbolComp_def]
  refine congrArg (fun z => (1 / 2 : ℝ) * z) ?_
  refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun l _ => ?_))
  rw [partialDeriv_partialDeriv_symbolTestPerturbation_self x ξ t ht j i l k,
    partialDeriv_partialDeriv_symbolTestPerturbation_self x ξ t ht k l i j,
    partialDeriv_partialDeriv_symbolTestPerturbation_self x ξ t ht j l i k,
    partialDeriv_partialDeriv_symbolTestPerturbation_self x ξ t ht k i l j]

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M]
    [I.Boundaryless] in
private lemma chartDeTurckCorrectionPrincipalSymbolExpr_symbolTestPerturbation
    (g₀ : SmoothRiemannianMetric I M) (x : M) (ξ : E)
    (t : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ) (ht : ∀ v w, t v w = t w v)
    (i j : Fin (Module.finrank ℝ E)) :
    chartDeTurckCorrectionPrincipalSymbolExpr (I := I) g₀ x
        (symbolTestPerturbation (I := I) x x ξ t ht) i j (extChartAt I x x) =
      deTurckCorrectionSymbolComp (I := I) g₀ x ξ t i j := by
  classical
  rw [chartDeTurckCorrectionPrincipalSymbolExpr_eq_explicit, deTurckCorrectionSymbolComp_def]
  refine congrArg₂ (· + ·) ?_ ?_ <;>
    refine Finset.sum_congr rfl (fun k _ => congrArg (fun z => _ * z)
      (Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ =>
        congrArg (fun z => _ * z) (congrArg (fun z => (1 / 2 : ℝ) * z)
          (Finset.sum_congr rfl (fun l _ => congrArg (fun z => _ * z) ?_)))))))
  · rw [partialDeriv_partialDeriv_symbolTestPerturbation_self x ξ t ht i a l b,
      partialDeriv_partialDeriv_symbolTestPerturbation_self x ξ t ht i b l a,
      partialDeriv_partialDeriv_symbolTestPerturbation_self x ξ t ht i l a b]
  · rw [partialDeriv_partialDeriv_symbolTestPerturbation_self x ξ t ht j a l b,
      partialDeriv_partialDeriv_symbolTestPerturbation_self x ξ t ht j b l a,
      partialDeriv_partialDeriv_symbolTestPerturbation_self x ξ t ht j l a b]

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
private theorem deTurckRicciRHS_test_perturbation_readoff
    (g₀ : SmoothRiemannianMetric I M) (x : M) (ξ : E)
    (t : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ) (ht : ∀ v w, t v w = t w v)
    (i j : Fin (Module.finrank ℝ E)) :
    deTurckRicciRHSChartSecondOrderPart (I := I) g₀
        (symbolTestPerturbation (I := I) x x ξ t ht) x i j (extChartAt I x x) =
      - (DifferentialGeometry.PDE.DeTurck.isotropicSymbol
            (E := E)
            (fun x : M => TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ)
            (DifferentialGeometry.PDE.DeTurck.deTurckSymbolCoeff (I := I) g₀) x ξ t)
          (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x i)
          (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x j) := by
  classical
  set hh : ChartMetricPerturbation E := symbolTestPerturbation (I := I) x x ξ t ht with hhdef
  have hx_source : x ∈ (chartAt H x).source := mem_chart_source H x
  have hval : ∀ a b, hh a b (extChartAt I x x) = 0 :=
    fun a b => symbolTestPerturbation_apply_self (I := I) x x ξ t ht a b
  have hjet : ∀ p a b, DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) p (hh a b) (extChartAt I x x) = 0 :=
    fun p a b => partialDeriv_symbolTestPerturbation_self (I := I) x x ξ t ht p a b
  have hRicci :
      chartRicciSecondOrderPart (I := I) g₀ x hh i j (extChartAt I x x) =
        ricciSymbolComp (I := I) g₀ x ξ t i j := by
    rw [chartRicciSecondOrderPart_eq_principalSymbol_add_remainder_of_mem_source
        (I := I) g₀ x hh i j hx_source]
    rw [chartRicciSecondOrderPrincipalSymbol_symbolTestPerturbation g₀ x ξ t ht i j]
    rw [chartRicciFirstOrderRemainder_eq_first_order_sum]
    have hrem : (∑ jj : Fin (Module.finrank ℝ E), ∑ l : Fin (Module.finrank ℝ E),
        (((1 / 2 : ℝ) * DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) jj
              (chartInvGramOnE (I := I) g₀ x jj l) (extChartAt I x x)) *
            DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (hh l j) (extChartAt I x x) +
          ((1 / 2 : ℝ) * DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) jj
              (chartInvGramOnE (I := I) g₀ x jj l) (extChartAt I x x)) *
            DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j (hh l i) (extChartAt I x x) +
          (-(1 / 2 : ℝ) * DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) jj
              (chartInvGramOnE (I := I) g₀ x jj l) (extChartAt I x x)) *
            DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) l (hh i j) (extChartAt I x x) +
          (-(1 / 2 : ℝ) * DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j
              (chartInvGramOnE (I := I) g₀ x jj l) (extChartAt I x x)) *
            DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (hh l jj) (extChartAt I x x) +
          (-(1 / 2 : ℝ) * DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j
              (chartInvGramOnE (I := I) g₀ x jj l) (extChartAt I x x)) *
            DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) jj (hh l i) (extChartAt I x x) +
          ((1 / 2 : ℝ) * DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j
              (chartInvGramOnE (I := I) g₀ x jj l) (extChartAt I x x)) *
            DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) l (hh i jj) (extChartAt I x x))) = 0 := by
      refine Finset.sum_eq_zero (fun jj _ => Finset.sum_eq_zero (fun l _ => ?_))
      rw [hjet i l j, hjet j l i, hjet l i j, hjet i l jj, hjet jj l i, hjet l i jj]
      ring
    rw [hrem, add_zero]
  have hCorrection :
      chartDeTurckCorrectionSecondOrderPart (I := I) g₀ x hh i j (extChartAt I x x) =
        deTurckCorrectionSymbolComp (I := I) g₀ x ξ t i j := by
    rw [chartDeTurckCorrectionSecondOrderPart_eq_principalSymbol_add_remainder_of_mem_source
        (I := I) g₀ x hh i j hx_source]
    rw [chartDeTurckCorrectionPrincipalSymbolExpr_symbolTestPerturbation g₀ x ξ t ht i j]
    have hLCP : ∀ a b k : Fin (Module.finrank ℝ E),
        chartLinearizedChristoffelPrincipal (I := I) g₀ x hh a b k (extChartAt I x x) = 0 := by
      intro a b k
      rw [chartLinearizedChristoffelPrincipal_def]
      refine mul_eq_zero_of_right _ (Finset.sum_eq_zero (fun l _ => ?_))
      rw [hjet a l b, hjet b l a, hjet l a b]; ring
    have hGDB : ∀ d a b k : Fin (Module.finrank ℝ E),
        chartDeTurckCorrectionGramDerivBlock (I := I) g₀ x hh d a b k (extChartAt I x x) = 0 := by
      intro d a b k
      rw [chartDeTurckCorrectionGramDerivBlock_def]
      refine mul_eq_zero_of_right _ (Finset.sum_eq_zero (fun l _ => ?_))
      rw [hjet a l b, hjet b l a, hjet l a b]; ring
    have hblock_zero : ∀ (gf : Fin (Module.finrank ℝ E) → ℝ) (d : Fin (Module.finrank ℝ E)),
        (∑ k : Fin (Module.finrank ℝ E),
          gf k *
            ((∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
                DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d (chartInvGramOnE (I := I) g₀ x a b) (extChartAt I x x) *
                  chartLinearizedChristoffelPrincipal (I := I) g₀ x hh a b k
                    (extChartAt I x x)) +
              (∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
                chartInvGramOnE (I := I) g₀ x a b (extChartAt I x x) *
                  chartDeTurckCorrectionGramDerivBlock (I := I) g₀ x hh d a b k
                    (extChartAt I x x)))) = 0 := by
      intro gf d
      refine Finset.sum_eq_zero (fun k _ => mul_eq_zero_of_right _ ?_)
      rw [show (∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
            DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d (chartInvGramOnE (I := I) g₀ x a b) (extChartAt I x x) *
              chartLinearizedChristoffelPrincipal (I := I) g₀ x hh a b k
                (extChartAt I x x)) = 0 from
        Finset.sum_eq_zero (fun a _ => Finset.sum_eq_zero (fun b _ => by
          rw [hLCP a b k]; ring))]
      rw [show (∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
            chartInvGramOnE (I := I) g₀ x a b (extChartAt I x x) *
              chartDeTurckCorrectionGramDerivBlock (I := I) g₀ x hh d a b k
                (extChartAt I x x)) = 0 from
        Finset.sum_eq_zero (fun a _ => Finset.sum_eq_zero (fun b _ => by
          rw [hGDB d a b k]; ring))]
      ring
    have hrem : chartDeTurckCorrectionFirstOrderRemainder (I := I) g₀ x hh i j
        (extChartAt I x x) = 0 := by
      rw [chartDeTurckCorrectionFirstOrderRemainder_def,
        hblock_zero (fun k => chartGramOnE (I := I) g₀ x k j (extChartAt I x x)) i,
        hblock_zero (fun k => chartGramOnE (I := I) g₀ x i k (extChartAt I x x)) j, add_zero]
    rw [hrem, add_zero]
  rw [deTurckRicciRHSChartSecondOrderPart, hRicci, hCorrection]
  have hLHS : (-2 : ℝ) * ricciSymbolComp (I := I) g₀ x ξ t i j +
        deTurckCorrectionSymbolComp (I := I) g₀ x ξ t i j =
      DifferentialGeometry.PDE.DeTurck.metricCovectorNormSq (I := I) g₀ x ξ *
        formComp (I := I) x t i j := by
    rw [← ricciSymbol_apply_apply (I := I) g₀ x ξ t i j,
      ← deTurckCorrectionSymbol_apply_apply (I := I) g₀ x ξ t i j,
      ← DifferentialGeometry.PDE.DeTurck.deTurckSymbol_apply_apply (I := I) g₀ x ξ t]
    exact DifferentialGeometry.PDE.DeTurck.deTurckSymbol_apply_apply_eq_isotropic_of_symm
      (I := I) g₀ x ξ t ht i j
  rw [hLHS, DifferentialGeometry.PDE.DeTurck.isotropicSymbol_apply_apply,
    DifferentialGeometry.PDE.DeTurck.deTurckSymbolCoeff_apply, formComp_def]
  simp only [LinearMap.smul_apply, smul_eq_mul]
  ring

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem deTurckRicciRHS_chartLinearization_and_readoff
    (g₀ g_bg : SmoothRiemannianMetric I M) :
    IsChartLinearizationSecondOrderPart (I := I)
        (deTurckRicciRHS (I := I) g_bg) g₀
        (deTurckRicciRHSChartSecondOrderPart (I := I) g₀) ∧
      ∀ (x : M) (ξ : E), ξ ≠ 0 →
        ∀ t : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ,
          (∀ ht : ∀ v w, t v w = t w v, ∀ i j : Fin (Module.finrank ℝ E),
            deTurckRicciRHSChartSecondOrderPart (I := I) g₀
                (symbolTestPerturbation (I := I) x x ξ t ht) x i j (extChartAt I x x) =
              - (DifferentialGeometry.PDE.DeTurck.isotropicSymbol
                    (E := E)
                    (fun x : M => TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ)
                    (DifferentialGeometry.PDE.DeTurck.deTurckSymbolCoeff (I := I) g₀) x ξ t)
                  (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x i)
                  (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x j)) := by
  refine ⟨?_, ?_⟩
  · refine ⟨fun h α i j y => metricFamilyDeTurckRicciFirstOrderRemainder (I := I)
      g₀ g_bg α h i j y, ?_, ?_⟩
    · intro α h i j y hy hval hjet
      exact metricFamilyDeTurckRicciFirstOrderRemainder_vanish (I := I) hy hval hjet i j
    · intro α h gfam hfam i j y hy
      have hderiv := hasDerivAt_chartFComponentOnE_deTurckRicciRHS (I := I) hfam g_bg i j hy
      rw [hderiv.deriv]
      rw [deTurckRicciRHSChartSecondOrderPart]
  · intro x ξ hξ t ht i j
    exact deTurckRicciRHS_test_perturbation_readoff (I := I) g₀ x ξ t ht i j

end ReadOff

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem deTurckRicciRHS_chartSecondOrderPart_spec [I.Boundaryless]
    (g₀ g_bg : SmoothRiemannianMetric I M) :
    IsChartLinearizationSecondOrderPart (I := I)
        (deTurckRicciRHS (I := I) g_bg) g₀
        (deTurckRicciRHSChartSecondOrderPart (I := I) g₀) ∧
      IsPrincipalSymbolOfSecondOrderPart (I := I) g₀
        (deTurckRicciRHSChartSecondOrderPart (I := I) g₀)
        (DifferentialGeometry.PDE.DeTurck.isotropicSymbol
          (E := E)
          (fun x : M => TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ)
          (DifferentialGeometry.PDE.DeTurck.deTurckSymbolCoeff (I := I) g₀)) := by
  obtain ⟨hlin, hreadoff⟩ := deTurckRicciRHS_chartLinearization_and_readoff (I := I) g₀ g_bg
  refine ⟨hlin, ?_⟩
  intro x ξ hξ t ht
  refine ⟨hreadoff x ξ hξ t, ?_, metricCovectorNormSq_pos (I := I) g₀ x hξ⟩
  rw [DifferentialGeometry.PDE.DeTurck.isotropicSymbol_apply_apply,
    DifferentialGeometry.PDE.DeTurck.deTurckSymbolCoeff_apply]

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
theorem deTurckRicciRHS_principal_symbol_equals_deTurckSymbol
    (g₀ : SmoothRiemannianMetric I M) (x : M) (ξ : E)
    (t : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ)
    (ht : ∀ v w, t v w = t w v) :
    DifferentialGeometry.PDE.DeTurck.isotropicSymbol
        (E := E)
        (fun x : M => TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ)
        (DifferentialGeometry.PDE.DeTurck.deTurckSymbolCoeff (I := I) g₀) x ξ t
      = - DifferentialGeometry.PDE.DeTurck.deTurckSymbol (I := I) g₀ x ξ t := by
  classical
  rw [DifferentialGeometry.PDE.DeTurck.isotropicSymbol_apply_apply,
    DifferentialGeometry.PDE.DeTurck.deTurckSymbolCoeff_apply]
  rw [DifferentialGeometry.PDE.DeTurck.deTurckSymbol_apply_eq_smul_of_symm
    (I := I) g₀ x ξ t ht]
  rw [neg_smul]

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem deTurckRicciRHS_hasPrincipalSymbol_at_self [I.Boundaryless]
    (g₀ g_bg : SmoothRiemannianMetric I M) :
    HasPrincipalSymbol (I := I)
      (deTurckRicciRHS (I := I) g_bg) g₀
      (DifferentialGeometry.PDE.DeTurck.isotropicSymbol
        (E := E)
        (fun x : M => TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ)
        (DifferentialGeometry.PDE.DeTurck.deTurckSymbolCoeff (I := I) g₀)) :=
  ⟨deTurckRicciRHSChartSecondOrderPart (I := I) g₀,
    (deTurckRicciRHS_chartSecondOrderPart_spec (I := I) g₀ g_bg).1,
    (deTurckRicciRHS_chartSecondOrderPart_spec (I := I) g₀ g_bg).2⟩

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem deTurckRicciRHS_isStrictlyParabolic_at_self [I.Boundaryless]
    (g₀ g_bg : SmoothRiemannianMetric I M) :
    IsStrictlyParabolicMetricRHS (I := I)
      (deTurckRicciRHS (I := I) g_bg) g₀ :=
  ⟨DifferentialGeometry.PDE.DeTurck.isotropicSymbol
      (E := E)
      (fun x : M => TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ)
      (DifferentialGeometry.PDE.DeTurck.deTurckSymbolCoeff (I := I) g₀),
    deTurckRicciRHS_hasPrincipalSymbol_at_self g₀ g_bg⟩

end DifferentialGeometry.Analysis.Parabolic
end
-- ====== end DifferentialGeometry/Analysis/Parabolic/DeTurckRicci/RHS/StrictParabolicity.lean ======

-- ====== begin DifferentialGeometry/Analysis/Parabolic/DeTurckRicci/RHS/Smoothness.lean ======
section

open DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.Geometry.Connection
namespace DifferentialGeometry.Analysis.Parabolic

open Bundle
open scoped Manifold ContDiff
open DifferentialGeometry.PDE

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.PDE.DeTurck

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M]

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem lieDerivMetric_chart_basis_contMDiffOn
    (g : SmoothRiemannianMetric I M)
    (W : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (α : M) (i j : Fin (Module.finrank ℝ E)) :
    ContMDiffOn I 𝓘(ℝ, ℝ) ∞
      (fun x : M =>
        lieDerivMetric (I := I) g W x
          (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α i x) (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α j x))
      (chartAt H α).source := by
  classical
  intro x₀ hx₀
  have h_frame_on : ∀ k : Fin (Module.finrank ℝ E),
      ContMDiffOn I (I.prod 𝓘(ℝ, E)) ∞
        (fun b : M => TotalSpace.mk' E b (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α k b))
        (chartAt H α).source := fun k => by
    have h := DifferentialGeometry.Tensor.Coordinates.chartAlphaFrame_section_contMDiffOn (I := I) α k
    exact h
  obtain ⟨S, hS_eq⟩ :=
    exists_contMDiffSection_eqOn_nhd
      (s := fun k : Fin (Module.finrank ℝ E) => fun b : M => DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α k b)
      (u := (chartAt H α).source) (p := x₀)
      h_frame_on ((chartAt H α).open_source) hx₀
  have hSk_smooth : ∀ k : Fin (Module.finrank ℝ E),
      ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
        (fun b : M => TotalSpace.mk' E b ((S k) b : TangentSpace I b)) :=
    fun k => (S k).contMDiff
  have hW_smooth : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
      (fun b : M => TotalSpace.mk' E b (W b : TangentSpace I b)) := W.contMDiff
  have hW_smooth' : ContMDiffOn I (I.prod 𝓘(ℝ, E))
      ((∞ : WithTop ℕ∞) + 1)
      (fun b : M => TotalSpace.mk' E b (W b : TangentSpace I b)) Set.univ := by
    have : ContMDiff I (I.prod 𝓘(ℝ, E)) ((∞ : WithTop ℕ∞) + 1)
        (fun b : M => TotalSpace.mk' E b (W b : TangentSpace I b)) := by simpa using hW_smooth
    exact this.contMDiffOn
  have h_LCWop : ContMDiffOn I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun b : M => TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x)
        b ((LeviCivita (I := I) g).toFun (fun b : M => W b) b)) Set.univ :=
    LeviCivita_section_contMDiffOn_univ (I := I) g hW_smooth'
  have h_LCWS : ∀ k : Fin (Module.finrank ℝ E),
      ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
        (fun b : M => TotalSpace.mk' E
          (E := fun x : M => TangentSpace I x) b
          ((LeviCivita (I := I) g).toFun (fun b : M => W b) b (S k b))) := by
    intro k b
    have hop_at : ContMDiffAt I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
        (fun b : M => TotalSpace.mk' (E →L[ℝ] E)
          (E := fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x)
          b ((LeviCivita (I := I) g).toFun (fun b : M => W b) b)) b :=
      h_LCWop.contMDiffAt (Filter.univ_mem)
    have hSk_at : ContMDiffAt I (I.prod 𝓘(ℝ, E)) ∞
        (fun b : M => TotalSpace.mk' E b ((S k) b : TangentSpace I b)) b := hSk_smooth k b
    exact ContMDiffAt.clm_bundle_apply
      (E₁ := fun x : M => TangentSpace I x)
      (E₂ := fun x : M => TangentSpace I x)
      (b := fun b : M => b)
      (ϕ := fun b => (LeviCivita (I := I) g).toFun (fun b : M => W b) b)
      (v := fun b => S k b)
      hop_at hSk_at
  have h_inner :
      ∀ {X Y : Π b : M, TangentSpace I b},
        ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
          (fun b : M => TotalSpace.mk' E b (X b : TangentSpace I b)) →
        ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
          (fun b : M => TotalSpace.mk' E b (Y b : TangentSpace I b)) →
        ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun b : M => g.inner b (X b) (Y b)) := by
    intro X Y hX hY
    have hg : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
        (fun b : M => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
          (E := fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
          b (g.inner b)) := g.contMDiff
    have hgX : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
        (fun b : M => TotalSpace.mk' (E →L[ℝ] ℝ)
          (E := fun x : M => TangentSpace I x →L[ℝ] ℝ) b (g.inner b (X b))) :=
      ContMDiff.clm_bundle_apply
        (E₁ := fun x : M => TangentSpace I x)
        (E₂ := fun x : M => TangentSpace I x →L[ℝ] ℝ)
        (b := fun b : M => b)
        (ϕ := fun b => g.inner b) (v := fun b => X b) hg hX
    exact cotangentCov_pairing_contMDiff hgX hY
  have h_summand1 : ContMDiff I 𝓘(ℝ, ℝ) ∞
      (fun b : M => g.inner b
        ((LeviCivita (I := I) g).toFun (fun b : M => W b) b (S i b)) (S j b)) :=
    h_inner (h_LCWS i) (hSk_smooth j)
  have h_summand2 : ContMDiff I 𝓘(ℝ, ℝ) ∞
      (fun b : M => g.inner b (S i b)
        ((LeviCivita (I := I) g).toFun (fun b : M => W b) b (S j b))) :=
    h_inner (hSk_smooth i) (h_LCWS j)
  have h_sum_smooth : ContMDiff I 𝓘(ℝ, ℝ) ∞
      (fun b : M =>
        g.inner b ((LeviCivita (I := I) g).toFun (fun b : M => W b) b (S i b)) (S j b)
        + g.inner b (S i b)
            ((LeviCivita (I := I) g).toFun (fun b : M => W b) b (S j b))) :=
    h_summand1.add h_summand2
  have h_cartan_pair : ∀ b : M,
      lieDerivMetric (I := I) g W b (S i b) (S j b) =
        g.inner b ((LeviCivita (I := I) g).toFun (fun b : M => W b) b (S i b)) (S j b)
        + g.inner b (S i b)
            ((LeviCivita (I := I) g).toFun (fun b : M => W b) b (S j b)) := by
    intro b
    exact DifferentialGeometry.PDE.RicciFlow.Pullback.cartan_formula_for_lie_deriv_metric
      (I := I) g W b (S i b) (S j b)
  have h_pair_S_smooth : ContMDiff I 𝓘(ℝ, ℝ) ∞
      (fun b : M => lieDerivMetric (I := I) g W b (S i b) (S j b)) := by
    have h_congr : (fun b : M => lieDerivMetric (I := I) g W b (S i b) (S j b)) =
        (fun b : M =>
          g.inner b ((LeviCivita (I := I) g).toFun (fun b : M => W b) b (S i b)) (S j b)
          + g.inner b (S i b)
              ((LeviCivita (I := I) g).toFun (fun b : M => W b) b (S j b))) :=
      funext h_cartan_pair
    rw [h_congr]; exact h_sum_smooth
  have h_pair_S_at : ContMDiffAt I 𝓘(ℝ, ℝ) ∞
      (fun b : M => lieDerivMetric (I := I) g W b (S i b) (S j b)) x₀ := h_pair_S_smooth x₀
  have h_chart_at : ContMDiffAt I 𝓘(ℝ, ℝ) ∞
      (fun x : M => lieDerivMetric (I := I) g W x
        (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α i x) (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α j x)) x₀ := by
    refine h_pair_S_at.congr_of_eventuallyEq ?_
    filter_upwards [hS_eq] with b hb
    rw [hb i, hb j]
  exact h_chart_at.contMDiffWithinAt

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem ricciTensor_chartFrameComponent_contMDiffOn
    (g : SmoothRiemannianMetric I M)
    (α : M) (i j : Fin (Module.finrank ℝ E)) :
    ContMDiffOn I 𝓘(ℝ, ℝ) ∞
      (fun x : M =>
        ricciTensor (I := I) g x
          (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α i x) (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α j x))
      (chartAt H α).source := by
  classical
  intro x₀ hx₀
  have h_frame_on : ∀ k : Fin (Module.finrank ℝ E),
      ContMDiffOn I (I.prod 𝓘(ℝ, E)) ∞
        (fun b : M => TotalSpace.mk' E b (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α k b))
        (chartAt H α).source := fun k => by
    have h := DifferentialGeometry.Tensor.Coordinates.chartAlphaFrame_section_contMDiffOn (I := I) α k
    exact h
  obtain ⟨S, hS_eq⟩ :=
    exists_contMDiffSection_eqOn_nhd
      (s := fun k : Fin (Module.finrank ℝ E) => fun b : M => DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α k b)
      (u := (chartAt H α).source) (p := x₀)
      h_frame_on ((chartAt H α).open_source) hx₀
  have hSk_smooth : ∀ k : Fin (Module.finrank ℝ E),
      ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (fun b : M => TotalSpace.mk' E b ((S k) b : TangentSpace I b))
        := fun k => (S k).contMDiff
  have h_scalar :
      ContMDiff I 𝓘(ℝ, ℝ) ∞
        (fun b : M => ricciTensor (I := I) g b ((S i) b) ((S j) b)) :=
    ricciTensor_pairing_contMDiff (I := I) g (hSk_smooth i) (hSk_smooth j)
  have h_scalar_at : ContMDiffAt I 𝓘(ℝ, ℝ) ∞
      (fun b : M => ricciTensor (I := I) g b ((S i) b) ((S j) b)) x₀ := h_scalar x₀
  have h_chart_at : ContMDiffAt I 𝓘(ℝ, ℝ) ∞
      (fun x : M => ricciTensor (I := I) g x
        (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α i x) (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α j x)) x₀ := by
    refine h_scalar_at.congr_of_eventuallyEq ?_
    filter_upwards [hS_eq] with b hb
    rw [hb i, hb j]
  exact h_chart_at.contMDiffWithinAt

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem combine_smoothness_of_summands
    (g_bg g : SmoothRiemannianMetric I M)
    (α : M) (i j : Fin (Module.finrank ℝ E)) :
    ContMDiffOn I 𝓘(ℝ, ℝ) ∞
      (fun x : M =>
        deTurckRicciRHS (I := I) g_bg g x
          (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α i x) (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α j x))
      (chartAt H α).source := by
  set W : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
    DifferentialGeometry.PDE.DeTurck.deTurckVF (I := I)
      (smoothRiemannianMetricToInfty (I := I) g)
      (smoothRiemannianMetricToInfty (I := I) g_bg) with hW_def
  have hRic : ContMDiffOn I 𝓘(ℝ, ℝ) ∞
      (fun x : M => ricciTensor (I := I) g x
        (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α i x) (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α j x))
      (chartAt H α).source :=
    ricciTensor_chartFrameComponent_contMDiffOn (I := I) g α i j
  have hLie : ContMDiffOn I 𝓘(ℝ, ℝ) ∞
      (fun x : M => lieDerivMetric (I := I) g W x
        (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α i x) (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α j x))
      (chartAt H α).source :=
    lieDerivMetric_chart_basis_contMDiffOn (I := I) g W α i j
  have h_unfold : ∀ x : M,
      deTurckRicciRHS (I := I) g_bg g x
          (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α i x) (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α j x) =
        (-2 : ℝ) * (ricciTensor (I := I) g x
          (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α i x) (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α j x))
          + lieDerivMetric (I := I) g W x
              (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α i x) (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α j x) := by
    intro x
    change ((-2 : ℝ) • ricciTensor (I := I)
            (smoothRiemannianMetricToInfty (I := I) g) x +
          lieDerivMetricClm (I := I) g W x)
        (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α i x) (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α j x) =
      (-2 : ℝ) * (ricciTensor (I := I) g x
          (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α i x) (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α j x))
        + lieDerivMetric (I := I) g W x
            (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α i x) (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α j x)
    rw [add_apply, add_apply,
      smul_apply, smul_apply,
      smul_eq_mul]
    rfl
  refine ContMDiffOn.congr ?_ (fun x _ => (h_unfold x).symm)
  exact ((contMDiffOn_const (c := (-2 : ℝ))).mul hRic).add hLie

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem linearity_in_second_derivatives
    (g_bg g : SmoothRiemannianMetric I M)
    (α : M) (i j : Fin (Module.finrank ℝ E)) :
    ContMDiffOn I 𝓘(ℝ, ℝ) ∞
      (fun x : M =>
        deTurckRicciRHS (I := I) g_bg g x
          (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α i x) (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α j x))
      (chartAt H α).source :=
  combine_smoothness_of_summands (I := I) g_bg g α i j

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem deTurckRicciRHS_isSmoothQuasilinear [I.Boundaryless]
    (g_bg : SmoothRiemannianMetric I M) :
    IsSmoothQuasilinearMetricRHS (I := I)
      (deTurckRicciRHS (I := I) g_bg) := by
  refine ⟨?_, ?_⟩
  · intro g α i j
    exact combine_smoothness_of_summands (I := I) g_bg g α i j
  · intro g
    exact deTurckRicciRHS_isStrictlyParabolic_at_self g g_bg

end DifferentialGeometry.Analysis.Parabolic
end
-- ====== end DifferentialGeometry/Analysis/Parabolic/DeTurckRicci/RHS/Smoothness.lean ======

-- ====== begin DifferentialGeometry/Analysis/Parabolic/DeTurckRicci/LieDerivative/Pairing.lean ======
section

open DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

noncomputable section

open Bundle Manifold Set
open scoped Manifold Topology ContDiff

namespace DifferentialGeometry
namespace PDE
namespace RicciFlow


open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.PDE.DeTurck

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M]

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem chartLieDerivMetricMatrix_eq_lieDerivMetric_chartFrame
    (g : SmoothRiemannianMetric I M)
    (W : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (α : M) (i j : Fin (Module.finrank ℝ E)) :
    ∀ x ∈ chartLeviCivitaGoodSet (I := I) α,
      chartLieDerivMetricMatrix (I := I) g W α i j x =
        lieDerivMetric (I := I) g W x
          (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α i x)
          (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α j x) :=
  DifferentialGeometry.PDE.DeTurck.chartLieDerivMetricMatrix_eq_lieDerivMetric_chartBasis
    (I := I) g W α i j

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem lieDerivMetric_pairing_contMDiff
    (g : SmoothRiemannianMetric I M)
    (W : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (Y Z : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞
      (fun b : M => lieDerivMetric (I := I) g W b (Y b) (Z b)) := by
  classical
  intro b₀
  set e := trivializationAt E (TangentSpace I : M → Type _) b₀ with he_def
  have h_baseSet_eq :
      (trivializationAt E (TangentSpace I) b₀).baseSet = (chartAt H b₀).source :=
    TangentBundle.trivializationAt_baseSet (I := I) b₀
  have hb₀_chartSource : b₀ ∈ (chartAt H b₀).source := mem_chart_source H b₀
  have hb₀_baseSet : b₀ ∈ e.baseSet := by
    rw [he_def, h_baseSet_eq]; exact hb₀_chartSource
  have h_chart_open : IsOpen ((chartAt H b₀).source) :=
    (chartAt H b₀).open_source
  have h_chart_nhd : (chartAt H b₀).source ∈ 𝓝 b₀ :=
    h_chart_open.mem_nhds hb₀_chartSource
  have h_coeffY : ∀ i : Fin (Module.finrank ℝ E),
      ContMDiffOn I 𝓘(ℝ) ∞
        (chartCoeff (I := I) b₀ Y i) (chartAt H b₀).source := by
    intro i
    have h := chartCoeff_contMDiffOn (I := I) b₀ Y i
    rwa [h_baseSet_eq] at h
  have h_coeffZ : ∀ j : Fin (Module.finrank ℝ E),
      ContMDiffOn I 𝓘(ℝ) ∞
        (chartCoeff (I := I) b₀ Z j) (chartAt H b₀).source := by
    intro j
    have h := chartCoeff_contMDiffOn (I := I) b₀ Z j
    rwa [h_baseSet_eq] at h
  have h_pair :
      ∀ i j : Fin (Module.finrank ℝ E),
        ContMDiffOn I 𝓘(ℝ, ℝ) ∞
          (fun b : M =>
            lieDerivMetric (I := I) g W b
              (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) b₀ i b) (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) b₀ j b))
          (chartAt H b₀).source := fun i j =>
    lieDerivMetric_chart_basis_contMDiffOn (I := I) g W b₀ i j
  have h_decomp : ∀ b ∈ (chartAt H b₀).source,
      lieDerivMetric (I := I) g W b (Y b) (Z b) =
        ∑ i : Fin (Module.finrank ℝ E),
          ∑ j : Fin (Module.finrank ℝ E),
            chartCoeff (I := I) b₀ Y i b *
              chartCoeff (I := I) b₀ Z j b *
              lieDerivMetric (I := I) g W b
                (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) b₀ i b)
                (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) b₀ j b) := by
    intro b hb_chart
    have hb_baseSet : b ∈ e.baseSet := by
      rw [he_def, h_baseSet_eq]; exact hb_chart
    have hY_decomp : Y b =
        ∑ i, chartCoeff (I := I) b₀ Y i b •
          DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) b₀ i b :=
      chartCoeff_recompose (I := I) b₀ Y hb_baseSet
    have hZ_decomp : Z b =
        ∑ j, chartCoeff (I := I) b₀ Z j b •
          DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) b₀ j b :=
      chartCoeff_recompose (I := I) b₀ Z hb_baseSet
    set B : TangentSpace I b →ₗ[ℝ] TangentSpace I b →ₗ[ℝ] ℝ :=
      lieDerivMetric (I := I) g W b with hB_def
    rw [hY_decomp]
    rw [map_sum]
    have h_smul_left : ∀ i,
        B (chartCoeff (I := I) b₀ Y i b •
            DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) b₀ i b) =
          chartCoeff (I := I) b₀ Y i b •
            B (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) b₀ i b) := by
      intro i; rw [LinearMap.map_smul]
    simp_rw [h_smul_left, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [hZ_decomp]
    rw [map_sum]
    simp_rw [LinearMap.map_smul, smul_eq_mul]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro j _
    ring
  have h_summand_smooth :
      ∀ i j : Fin (Module.finrank ℝ E),
        ContMDiffOn I 𝓘(ℝ, ℝ) ∞
          (fun b : M =>
            chartCoeff (I := I) b₀ Y i b *
              chartCoeff (I := I) b₀ Z j b *
              lieDerivMetric (I := I) g W b
                (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) b₀ i b)
                (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) b₀ j b))
          (chartAt H b₀).source := by
    intro i j
    exact ((h_coeffY i).mul (h_coeffZ j)).mul (h_pair i j)
  have h_sum_smooth :
      ContMDiffOn I 𝓘(ℝ, ℝ) ∞
        (fun b : M =>
          ∑ i : Fin (Module.finrank ℝ E),
            ∑ j : Fin (Module.finrank ℝ E),
              chartCoeff (I := I) b₀ Y i b *
                chartCoeff (I := I) b₀ Z j b *
                lieDerivMetric (I := I) g W b
                  (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) b₀ i b)
                  (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) b₀ j b))
        (chartAt H b₀).source := by
    refine contMDiffOn_finsetSum (fun i _ => ?_)
    exact contMDiffOn_finsetSum (fun j _ => h_summand_smooth i j)
  have h_pair_on_chart :
      ContMDiffOn I 𝓘(ℝ, ℝ) ∞
        (fun b : M => lieDerivMetric (I := I) g W b (Y b) (Z b))
        (chartAt H b₀).source :=
    h_sum_smooth.congr (fun b hb => h_decomp b hb)
  exact (h_pair_on_chart b₀ hb₀_chartSource).contMDiffAt h_chart_nhd

end RicciFlow
end PDE
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Analysis/Parabolic/DeTurckRicci/LieDerivative/Pairing.lean ======

-- ====== begin DifferentialGeometry/Analysis/Parabolic/DeTurckRicci/RHS/Section.lean ======
section

open DifferentialGeometry.Tensor.Multilinear


open DifferentialGeometry.Analysis.Parabolic
noncomputable section


open Bundle Manifold Set Filter DifferentialGeometry.Tensor0SBundle ContinuousLinearMap
open scoped Manifold Topology ContDiff BigOperators

namespace DifferentialGeometry
namespace PDE
namespace RicciFlow


open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.PDE.DeTurck

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

private def deTurckRHSModelFun (g_bg g : SmoothRiemannianMetric I M) (x : M) :
    Tensor0SSpace 2 I x :=
  (tensor0SSpaceFiberContinuousLinearEquiv (I := I) 2 x).symm
    (biForm₂ToModel (TangentSpace I x) (deTurckRicciRHS (I := I) g_bg g x))

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
private theorem deTurckRHSModelFun_eval
    (g_bg g : SmoothRiemannianMetric I M) (x : M) (v : Fin 2 → TangentSpace I x) :
    Tensor0SSpace.eval (deTurckRHSModelFun (I := I) g_bg g x) v =
      deTurckRicciRHS (I := I) g_bg g x (v 0) (v 1) := by
  unfold deTurckRHSModelFun
  rw [Tensor0SSpace.eval_fiber_equiv_symm]
  exact biForm₂ToModel_apply (TangentSpace I x) (deTurckRicciRHS (I := I) g_bg g x) v

def deTurckRHSField (g_bg g : SmoothRiemannianMetric I M) :
    Tensor0SField (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) ∞ 2 :=
  letI := tensor0SBundleTopology (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) 2
  letI := TangentBundle.contMDiffVectorBundle (I := I) (M := M) (n := ∞)
  ⟨fun x => deTurckRHSModelFun (I := I) g_bg g x, by
    let d := Module.finrank ℝ E
    let b : Module.Basis (Fin d) ℝ E := DifferentialGeometry.Tensor.Coordinates.chartModelBasis E
    refine (contMDiff_multilinearSection_iff_coord (TangentSpace I) ∞ b _).mpr
      fun σ x₀ => ?_
    have hcomp : ContMDiffOn I 𝓘(ℝ, ℝ) ∞
        (fun x : M =>
          deTurckRicciRHS (I := I) g_bg g x
            (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) x₀ (σ 0) x)
            (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) x₀ (σ 1) x))
        (chartAt H x₀).source :=
      combine_smoothness_of_summands (I := I) g_bg g x₀ (σ 0) (σ 1)
    have hx₀_source : x₀ ∈ (chartAt H x₀).source := mem_chart_source H x₀
    have hx₀_base : x₀ ∈ (trivializationAt E (TangentSpace I) x₀).baseSet :=
      mem_baseSet_trivializationAt E (TangentSpace I) x₀
    have h_source_nhd : (chartAt H x₀).source ∈ 𝓝 x₀ :=
      (chartAt H x₀).open_source.mem_nhds hx₀_source
    refine ((hcomp x₀ hx₀_source).contMDiffAt h_source_nhd).congr_of_eventuallyEq ?_
    have h_base_nhd :
        (trivializationAt E (TangentSpace I) x₀).baseSet ∈ 𝓝 x₀ :=
      (trivializationAt E (TangentSpace I) x₀).open_baseSet.mem_nhds hx₀_base
    filter_upwards [h_base_nhd] with x hx
    rw [continuousMultilinearMap_basis_repr]
    change Tensor0SSpace.eval (deTurckRHSModelFun (I := I) g_bg g x)
        (fun j => (trivializationAt E (TangentSpace I) x₀).symmL ℝ x (b (σ j))) = _
    rw [deTurckRHSModelFun_eval]
    rfl⟩

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
@[simp] theorem deTurckRHSField_eval
    (g_bg g : SmoothRiemannianMetric I M) (x : M) (v : Fin 2 → TangentSpace I x) :
    Tensor0SSpace.eval (deTurckRHSField (I := I) g_bg g x) v =
      deTurckRicciRHS (I := I) g_bg g x (v 0) (v 1) :=
  deTurckRHSModelFun_eval (I := I) g_bg g x v

def deTurckRHSMixedSection (g_bg g : SmoothRiemannianMetric I M) :
    Cₛ^∞⟮I; TensorRSModel 0 2 ℝ E, (fun x : M => TensorRSSpace 0 2 I x)⟯ :=
  MixedSection.fromMultilinearSection (𝕜 := ℝ) (F := E) (IB := I)
    (E := (TangentSpace I : M → Type _)) ∞ (deTurckRHSField (I := I) g_bg g)

def deTurckRHSSection (g_bg g : SmoothRiemannianMetric I M) :
    SmoothCcTensor g 0 2 where
  toSection := deTurckRHSMixedSection (I := I) g_bg g
  hasCompactSupport := HasCompactSupport.of_compactSpace _

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
@[simp] theorem deTurckRHSSection_toSection
    (g_bg g : SmoothRiemannianMetric I M) :
    (deTurckRHSSection (I := I) g_bg g).toSection =
      deTurckRHSMixedSection (I := I) g_bg g := rfl

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem deTurckRHSSection_eval
    (g_bg g : SmoothRiemannianMetric I M) (x : M) (v : Fin 2 → TangentSpace I x) :
    Tensor0SSpace.eval
        ((deTurckRHSSection (I := I) g_bg g).toSection x
          (ContinuousMultilinearMap.constOfIsEmpty ℝ
            (fun _ : Fin 0 => TangentSpace I x) (1 : ℝ))) v =
      deTurckRicciRHS (I := I) g_bg g x (v 0) (v 1) := by
  classical
  rw [deTurckRHSSection_toSection]
  change Tensor0SSpace.eval
      ((MixedSection.eval₀ (F := E) (E := (TangentSpace I : M → Type _)) x).smulRight
          (deTurckRHSField (I := I) g_bg g x)
        (ContinuousMultilinearMap.constOfIsEmpty ℝ
          (fun _ : Fin 0 => TangentSpace I x) (1 : ℝ))) v = _
  rw [ContinuousLinearMap.smulRight_apply, MixedSection.eval₀_apply,
    ContinuousMultilinearMap.constOfIsEmpty_apply, one_smul,
    deTurckRHSField_eval]

end RicciFlow
end PDE
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/Parabolic/DeTurckRicci/RHS/Section.lean ======
