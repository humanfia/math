-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Flow/RicciFlow/Preservation/Pinching/TraceFreeRicci/HeatEquation.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Preservation/Pinching/Quotient/Evolution.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Preservation/Pinching/Reaction/Hamilton.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Preservation/Pinching/TraceFreeRicci/Evolution.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Preservation/Pinching/Evolution/Solution.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Flow.RicciFlow.Preservation.Pinching.Definitions
import Submission.DG.Tensor.RSTensor.Algebra.Product

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Preservation/Pinching/TraceFreeRicci/HeatEquation.lean ======
section

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow

open scoped Manifold ContDiff BigOperators
open DifferentialGeometry.Tensor0SBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I ∞ M] [IsManifold I 1 M]

def scalarCurvatureSqLaplacian
    (scalar scalarLap gradScalarNormSq : Real -> M -> Real) :
    Real -> M -> Real :=
  fun t x => 2 * scalar t x * scalarLap t x + 2 * gradScalarNormSq t x

omit [Module.Finite ℝ E] in
theorem scalar_curvature_sq_laplacian_apply
    [FiniteDimensional Real E]
    [VectorBundle Real E (TangentSpace I : M -> Type _)]
    (G : DifferentialGeometry.Geometry.Curvature.MetricConnectionFamily (I := I) (M := M) Real)
    (t : Real) {f : M -> Real} {x : M}
    (hf_all : forall y : M, MDifferentiableAt I 𝓘(Real, Real) f y)
    (hf_x : MDifferentiableAt I 𝓘(Real, Real) f x)
    (hgrad : MDiffAt (T% fun y : M =>
      DifferentialGeometry.Geometry.Operator.gradientFun (I := I) (G.metric t) f y) x)
    (hfg : MDiffAt (T% (f • fun y : M =>
      DifferentialGeometry.Geometry.Operator.gradientFun (I := I) (G.metric t) f y)) x) :
    DifferentialGeometry.Geometry.Curvature.laplacianAt (I := I) G t (fun y : M => f y ^ 2) x =
      2 * f x * DifferentialGeometry.Geometry.Curvature.laplacianAt (I := I) G t f x +
        2 * (G.metric t).inner x
          (DifferentialGeometry.Geometry.Curvature.gradientAt (I := I) G t f x)
          (DifferentialGeometry.Geometry.Curvature.gradientAt (I := I) G t f x) := by
  have hhalf :=
    DifferentialGeometry.Geometry.Operator.half_laplacian_mul_self
      (I := I) (G.connection t) (G.metric t) (f := f) (x := x)
      hf_all hf_x hgrad hfg
  unfold DifferentialGeometry.Geometry.Curvature.laplacianAt
    DifferentialGeometry.Geometry.Curvature.gradientAt
  have hpow :
      (fun y : M => f y ^ 2) = fun y : M => f y * f y := by
    funext y
    ring
  rw [hpow]
  have hmain :
      DifferentialGeometry.Geometry.Operator.laplacian (I := I) (G.connection t) (G.metric t)
          (fun y : M => f y * f y) x =
        2 * (f x * DifferentialGeometry.Geometry.Operator.laplacian (I := I) (G.connection t)
          (G.metric t) f x +
          (G.metric t).inner x
            (DifferentialGeometry.Geometry.Operator.gradientFun (I := I) (G.metric t) f x)
            (DifferentialGeometry.Geometry.Operator.gradientFun (I := I) (G.metric t) f x)) := by
    linarith
  rw [hmain]
  ring

omit [Module.Finite ℝ E] in
theorem scalar_curvature_sq_laplacian_realizes
    [FiniteDimensional Real E]
    [VectorBundle Real E (TangentSpace I : M -> Type _)]
    (G : DifferentialGeometry.Geometry.Curvature.MetricConnectionFamily (I := I) (M := M) Real)
    (T : Real) (scalar scalarLap gradScalarNormSq : Real -> M -> Real)
    (hscalarLap : ScalarLaplacianRealizesHeatOperatorOn
      (I := I) G T scalar scalarLap)
    (hgradNorm : forall t x,
      gradScalarNormSq t x =
        (G.metric t).inner x
          (DifferentialGeometry.Geometry.Curvature.gradientAt (I := I) G t (scalar t) x)
          (DifferentialGeometry.Geometry.Curvature.gradientAt (I := I) G t (scalar t) x))
    (hdf : forall t y,
      MDifferentiableAt I 𝓘(Real, Real) (scalar t) y)
    (hgrad : forall t x,
      MDiffAt (T% fun y : M =>
        DifferentialGeometry.Geometry.Operator.gradientFun (I := I) (G.metric t) (scalar t) y) x)
    (hfg : forall t x,
      MDiffAt (T% ((scalar t) • fun y : M =>
        DifferentialGeometry.Geometry.Operator.gradientFun (I := I) (G.metric t) (scalar t) y))
          x) :
    ScalarLaplacianRealizesHeatOperatorOn
      (I := I) G T
      (fun t x => scalar t x ^ 2)
      (scalarCurvatureSqLaplacian scalar scalarLap gradScalarNormSq) := by
  intro t ht x
  have hlap :
      scalarLap t x = DifferentialGeometry.Geometry.Curvature.laplacianAt (I := I) G t (scalar t)
        x := by
    simpa [DifferentialGeometry.Geometry.Curvature.heatOperator] using hscalarLap t ht x
  have hsq :=
    scalar_curvature_sq_laplacian_apply (I := I) G t (f := scalar t) (x := x)
      (hdf t) (hdf t x) (hgrad t x) (hfg t x)
  calc
    scalarCurvatureSqLaplacian scalar scalarLap gradScalarNormSq t x =
        2 * scalar t x * DifferentialGeometry.Geometry.Curvature.laplacianAt (I := I) G t
          (scalar t) x +
          2 * (G.metric t).inner x
            (DifferentialGeometry.Geometry.Curvature.gradientAt (I := I) G t (scalar t) x)
            (DifferentialGeometry.Geometry.Curvature.gradientAt (I := I) G t (scalar t) x) := by
          simp [scalarCurvatureSqLaplacian, hlap, hgradNorm t x]
    _ = DifferentialGeometry.Geometry.Curvature.laplacianAt (I := I) G t
          (fun y : M => scalar t y ^ 2) x := by
          rw [hsq]
    _ = DifferentialGeometry.Geometry.Curvature.heatOperator (I := I) G t
          (fun y : M => scalar t y ^ 2) x := rfl

def traceFreeRicciNormSqLaplacian
    (scalar scalarLap gradScalarNormSq ricciNormLap : Real -> M -> Real) :
    Real -> M -> Real :=
  fun t x => ricciNormLap t x -
    scalarCurvatureSqLaplacian scalar scalarLap gradScalarNormSq t x / 3

def ScalarCurvatureSqHeatEquationOn
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (scalar scalarCurvatureSqLaplacian gradScalarNormSq ricciNormSq : Real -> M -> Real) :
    Prop :=
  ∀ (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D) (x : M),
    HasDerivWithinAt
      (fun s : Real => scalar s x ^ 2)
      (scalarCurvatureSqLaplacian (t : Real) x +
        (-2 * gradScalarNormSq (t : Real) x +
          4 * scalar (t : Real) x * ricciNormSq (t : Real) x))
      D.carrier
      (t : Real)

omit [TopologicalSpace M] in
theorem scalar_curvature_sq_heat_equation
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (scalar scalarLap gradScalarNormSq ricciNormSq : Real -> M -> Real)
    (hscalar : ScalarEvolutionEquationOn
      (D := D) scalar scalarLap ricciNormSq) :
    ScalarCurvatureSqHeatEquationOn
      (D := D) scalar (scalarCurvatureSqLaplacian scalar scalarLap gradScalarNormSq)
      gradScalarNormSq ricciNormSq := by
  intro t x
  have h := hscalar t x
  have hmul := h.mul h
  have hpow := hmul.congr
    (fun s _ => pow_two (scalar s x)) (pow_two (scalar (t : Real) x))
  refine hpow.congr_deriv ?_
  unfold scalarCurvatureSqLaplacian
  ring

def TraceFreeRicciNormSqHeatEquationOn
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (tfNormSq traceFreeRicciNormSqLaplacian nablaRicNormSq gradScalarNormSq
      scalar ricciNormSq Q : Real -> M -> Real) : Prop :=
  ∀ (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D) (x : M),
    scalar (t : Real) x ≠ 0 ->
    HasDerivWithinAt
      (fun s : Real => tfNormSq s x)
      (traceFreeRicciNormSqLaplacian (t : Real) x +
        (-2 * nablaRicNormSq (t : Real) x +
          ((2 : Real) / 3) * gradScalarNormSq (t : Real) x +
          (4 * ricciNormSq (t : Real) x * tfNormSq (t : Real) x -
            2 * Q (t : Real) x) / scalar (t : Real) x))
      D.carrier
      (t : Real)

omit [TopologicalSpace M] in
theorem trace_free_ricci_norm_sq_heat_equation_of_reaction_relation
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (scalar ricciNormSq ricciNormLap scalarCurvatureSqLaplacian traceFreeRicciNormSqLaplacian
      nablaRicNormSq gradScalarNormSq Q reaction : Real -> M -> Real)
    (hRic : RicciNormHeatEquationOn
      (D := D) ricciNormSq ricciNormLap nablaRicNormSq reaction)
    (hSq : ScalarCurvatureSqHeatEquationOn
      (D := D) scalar scalarCurvatureSqLaplacian gradScalarNormSq ricciNormSq)
    (hLap : ∀ t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D, ∀ x,
      traceFreeRicciNormSqLaplacian (t : Real) x = ricciNormLap (t : Real) x -
        scalarCurvatureSqLaplacian (t : Real) x / 3)
    (hRel : TraceFreeRicciReactionRelation
      scalar ricciNormSq (traceFreeRicciNormSq scalar ricciNormSq) Q reaction) :
    TraceFreeRicciNormSqHeatEquationOn
      (D := D)
      (traceFreeRicciNormSq scalar ricciNormSq)
      traceFreeRicciNormSqLaplacian nablaRicNormSq gradScalarNormSq scalar ricciNormSq Q := by
  intro t x hR
  have hRic' := hRic t x
  have hSq' := hSq t x
  have hDeriv0 :
      HasDerivWithinAt
        (fun s : Real => ricciNormSq s x - ((1 : Real) / 3) * scalar s x ^ 2)
        ((ricciNormLap (t : Real) x +
            (-2 * nablaRicNormSq (t : Real) x + 4 * reaction (t : Real) x)) -
          ((1 : Real) / 3) *
            (scalarCurvatureSqLaplacian (t : Real) x +
              (-2 * gradScalarNormSq (t : Real) x +
                4 * scalar (t : Real) x * ricciNormSq (t : Real) x)))
        D.carrier
        (t : Real) := by
    have hsub := hRic'.sub (hSq'.const_mul ((1 : Real) / 3))
    have hfun :
        ((fun s : Real => ricciNormSq s x) -
          fun s : Real => ((1 : Real) / 3) * scalar s x ^ 2) =
          fun s : Real => ricciNormSq s x - ((1 : Real) / 3) * scalar s x ^ 2 := by
      rfl
    rw [← hfun]
    exact hsub
  have hDeriv :
      HasDerivWithinAt
        (fun s : Real => traceFreeRicciNormSq scalar ricciNormSq s x)
        ((ricciNormLap (t : Real) x +
            (-2 * nablaRicNormSq (t : Real) x + 4 * reaction (t : Real) x)) -
          ((1 : Real) / 3) *
            (scalarCurvatureSqLaplacian (t : Real) x +
              (-2 * gradScalarNormSq (t : Real) x +
                4 * scalar (t : Real) x * ricciNormSq (t : Real) x)))
        D.carrier
        (t : Real) := by
    have hfun : (fun s : Real => traceFreeRicciNormSq scalar ricciNormSq s x) =
        fun s : Real => ricciNormSq s x - ((1 : Real) / 3) * scalar s x ^ 2 := by
      funext s
      unfold traceFreeRicciNormSq traceFreeRicciNormSqOf traceFreeRicciNormSqAtOf
      ring
    rw [hfun]
    exact hDeriv0
  have hValue :
      ((ricciNormLap (t : Real) x +
          (-2 * nablaRicNormSq (t : Real) x + 4 * reaction (t : Real) x)) -
        ((1 : Real) / 3) *
          (scalarCurvatureSqLaplacian (t : Real) x +
            (-2 * gradScalarNormSq (t : Real) x +
              4 * scalar (t : Real) x * ricciNormSq (t : Real) x))) =
      traceFreeRicciNormSqLaplacian (t : Real) x +
        (-2 * nablaRicNormSq (t : Real) x +
          ((2 : Real) / 3) * gradScalarNormSq (t : Real) x +
          (4 * ricciNormSq (t : Real) x *
              traceFreeRicciNormSq scalar ricciNormSq (t : Real) x -
            2 * Q (t : Real) x) / scalar (t : Real) x) := by
    rw [hLap t x, ← hRel (t : Real) x hR]
    ring
  rw [hValue] at hDeriv
  exact hDeriv

omit [TopologicalSpace M] in
theorem trace_free_ricci_norm_sq_heat_equation
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (scalar scalarLap ricciNormSq ricciNormLap
      nablaRicNormSq gradScalarNormSq Q reaction : Real -> M -> Real)
    (hscalar : ScalarEvolutionEquationOn
      (D := D) scalar scalarLap ricciNormSq)
    (hRic : RicciNormHeatEquationOn
      (D := D) ricciNormSq ricciNormLap nablaRicNormSq reaction)
    (hRel : TraceFreeRicciReactionRelation
      scalar ricciNormSq (traceFreeRicciNormSq scalar ricciNormSq) Q reaction) :
    TraceFreeRicciNormSqHeatEquationOn
      (D := D)
      (traceFreeRicciNormSq scalar ricciNormSq)
      (traceFreeRicciNormSqLaplacian scalar scalarLap gradScalarNormSq ricciNormLap)
      nablaRicNormSq gradScalarNormSq scalar ricciNormSq Q := by
  exact trace_free_ricci_norm_sq_heat_equation_of_reaction_relation
    (D := D)
    scalar ricciNormSq ricciNormLap
    (scalarCurvatureSqLaplacian scalar scalarLap gradScalarNormSq)
    (traceFreeRicciNormSqLaplacian scalar scalarLap gradScalarNormSq ricciNormLap)
    nablaRicNormSq gradScalarNormSq Q reaction
    hRic
    (scalar_curvature_sq_heat_equation
      (D := D) scalar scalarLap gradScalarNormSq ricciNormSq hscalar)
    (by intro t x; rfl)
    hRel

end DifferentialGeometry.PDE.RicciFlow
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Preservation/Pinching/TraceFreeRicci/HeatEquation.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Preservation/Pinching/Quotient/Evolution.lean ======
section

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow

open scoped Manifold ContDiff BigOperators
open DifferentialGeometry.Tensor0SBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I ∞ M] [IsManifold I 1 M]

def quotField
    (phi psi : Real -> M -> Real) (alpha beta : Real) :
    Real -> M -> Real :=
  fun t x => phi t x ^ alpha * psi t x ^ (-beta)

def quotLap
    (G : DifferentialGeometry.Geometry.Curvature.MetricConnectionFamily (I := I) (M := M) Real)
    (phi psi : Real -> M -> Real) (alpha beta : Real) :
    Real -> M -> Real :=
  fun t x =>
    DifferentialGeometry.Geometry.Curvature.laplacianAt (I := I) G t
      (quotField (M := M) phi psi alpha beta t) x

def quotHeatRHS
    (G : DifferentialGeometry.Geometry.Curvature.MetricConnectionFamily (I := I) (M := M) Real)
    (phi psi phiHeat psiHeat : Real -> M -> Real)
    (alpha beta : Real) : Real -> M -> Real :=
  fun t x =>
    alpha * phi t x ^ (alpha - 1) * psi t x ^ (-beta) *
        phiHeat t x -
      beta * phi t x ^ alpha * psi t x ^ (-beta - 1) *
        psiHeat t x -
      alpha * (alpha - 1) * phi t x ^ (alpha - 2) *
        psi t x ^ (-beta) *
          (G.metric t).inner x
            (DifferentialGeometry.Geometry.Curvature.gradientAt (I := I) G t (phi t) x)
            (DifferentialGeometry.Geometry.Curvature.gradientAt (I := I) G t (phi t) x) -
      ((-beta) * ((-beta) - 1)) * phi t x ^ alpha *
        psi t x ^ (-beta - 2) *
          (G.metric t).inner x
            (DifferentialGeometry.Geometry.Curvature.gradientAt (I := I) G t (psi t) x)
            (DifferentialGeometry.Geometry.Curvature.gradientAt (I := I) G t (psi t) x) +
      2 * alpha * beta * phi t x ^ (alpha - 1) *
        psi t x ^ (-beta - 1) *
          (G.metric t).inner x
            (DifferentialGeometry.Geometry.Curvature.gradientAt (I := I) G t (phi t) x)
            (DifferentialGeometry.Geometry.Curvature.gradientAt (I := I) G t (psi t) x)

def quotHeatRHSDiv
    (G : DifferentialGeometry.Geometry.Curvature.MetricConnectionFamily (I := I) (M := M) Real)
    (phi psi phiHeat psiHeat : Real -> M -> Real)
    (alpha beta : Real) : Real -> M -> Real :=
  fun t x =>
    alpha * phi t x ^ (alpha - 1) / psi t x ^ beta *
        phiHeat t x -
      beta * phi t x ^ alpha / psi t x ^ (beta + 1) *
        psiHeat t x -
      alpha * (alpha - 1) * phi t x ^ (alpha - 2) /
        psi t x ^ beta *
          (G.metric t).inner x
            (DifferentialGeometry.Geometry.Curvature.gradientAt (I := I) G t (phi t) x)
            (DifferentialGeometry.Geometry.Curvature.gradientAt (I := I) G t (phi t) x) -
      beta * (beta + 1) * phi t x ^ alpha /
        psi t x ^ (beta + 2) *
          (G.metric t).inner x
            (DifferentialGeometry.Geometry.Curvature.gradientAt (I := I) G t (psi t) x)
            (DifferentialGeometry.Geometry.Curvature.gradientAt (I := I) G t (psi t) x) +
      2 * alpha * beta * phi t x ^ (alpha - 1) /
        psi t x ^ (beta + 1) *
          (G.metric t).inner x
            (DifferentialGeometry.Geometry.Curvature.gradientAt (I := I) G t (phi t) x)
            (DifferentialGeometry.Geometry.Curvature.gradientAt (I := I) G t (psi t) x)

omit [Module.Finite ℝ E] [IsManifold I 1 M] in
theorem quotHeatRHSDiv_eq
    [FiniteDimensional Real E]
    (G : DifferentialGeometry.Geometry.Curvature.MetricConnectionFamily (I := I) (M := M) Real)
    (phi psi phiHeat psiHeat : Real -> M -> Real)
    (alpha beta : Real) {t : Real} {x : M}
    (hpsi : 0 < psi t x) :
    quotHeatRHSDiv (I := I) G phi psi phiHeat psiHeat alpha beta t x =
      quotHeatRHS (I := I) G phi psi phiHeat psiHeat alpha beta t x := by
  have h0 :
      psi t x ^ (-beta) = (psi t x ^ beta)⁻¹ := by
    simpa using Real.rpow_neg hpsi.le beta
  have h1 :
      psi t x ^ (-beta - 1) = (psi t x ^ (beta + 1))⁻¹ := by
    rw [show -beta - 1 = -(beta + 1) by ring]
    simpa using Real.rpow_neg hpsi.le (beta + 1)
  have h2 :
      psi t x ^ (-beta - 2) = (psi t x ^ (beta + 2))⁻¹ := by
    rw [show -beta - 2 = -(beta + 2) by ring]
    simpa using Real.rpow_neg hpsi.le (beta + 2)
  unfold quotHeatRHSDiv quotHeatRHS
  rw [h0, h1, h2]
  simp [div_eq_mul_inv]
  ring_nf

def QuotientEvolutionOn
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (G : DifferentialGeometry.Geometry.Curvature.MetricConnectionFamily (I := I) (M := M) Real)
    (phi psi phiHeat psiHeat : Real -> M -> Real)
    (alpha beta : Real) : Prop :=
  forall (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D) (x : M),
    HasDerivWithinAt
      (fun s : Real => quotField (M := M) phi psi alpha beta s x)
      (quotLap (I := I) G phi psi alpha beta (t : Real) x +
        quotHeatRHS (I := I) G phi psi phiHeat psiHeat alpha beta
          (t : Real) x)
      D.carrier
      (t : Real)

def QuotEvolutionDivOn
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (G : DifferentialGeometry.Geometry.Curvature.MetricConnectionFamily (I := I) (M := M) Real)
    (phi psi phiHeat psiHeat : Real -> M -> Real)
    (alpha beta : Real) : Prop :=
  forall (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D) (x : M),
    HasDerivWithinAt
      (fun s : Real => quotField (M := M) phi psi alpha beta s x)
      (quotLap (I := I) G phi psi alpha beta (t : Real) x +
        quotHeatRHSDiv (I := I) G phi psi phiHeat psiHeat alpha beta
          (t : Real) x)
      D.carrier
      (t : Real)

omit [Module.Finite ℝ E] in
theorem quotHeat_at
    [FiniteDimensional Real E]
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    [VectorBundle Real E (TangentSpace I : M -> Type _)]
    (G : DifferentialGeometry.Geometry.Curvature.MetricConnectionFamily (I := I) (M := M) Real)
    (phi psi phiLap psiLap phiHeat psiHeat : Real -> M -> Real)
    (alpha beta : Real)
    (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D) (x : M)
    (hphiDt :
      HasDerivWithinAt (fun s : Real => phi s x)
        (phiLap (t : Real) x + phiHeat (t : Real) x)
        D.carrier (t : Real))
    (hpsiDt :
      HasDerivWithinAt (fun s : Real => psi s x)
        (psiLap (t : Real) x + psiHeat (t : Real) x)
        D.carrier (t : Real))
    (hphiLap :
      phiLap (t : Real) x =
        DifferentialGeometry.Geometry.Curvature.laplacianAt (I := I) G (t : Real) (phi (t : Real))
          x)
    (hpsiLap :
      psiLap (t : Real) x =
        DifferentialGeometry.Geometry.Curvature.laplacianAt (I := I) G (t : Real) (psi (t : Real))
          x)
    (hphiDiff :
      forall y : M, MDifferentiableAt I 𝓘(Real, Real) (phi (t : Real)) y)
    (hpsiDiff :
      forall y : M, MDifferentiableAt I 𝓘(Real, Real) (psi (t : Real)) y)
    (hphiPos : forall y : M, 0 < phi (t : Real) y)
    (hpsiPos : forall y : M, 0 < psi (t : Real) y)
    (hgradPhi :
      MDiffAt (T% fun y : M =>
        DifferentialGeometry.Geometry.Operator.gradientFun (I := I) (G.metric (t : Real))
          (phi (t : Real)) y) x)
    (hgradPsi :
      MDiffAt (T% fun y : M =>
        DifferentialGeometry.Geometry.Operator.gradientFun (I := I) (G.metric (t : Real))
          (psi (t : Real)) y) x)
    (hgradPhiPow :
      forall y : M, MDiffAt (T% fun z : M =>
        DifferentialGeometry.Geometry.Operator.gradientFun (I := I) (G.metric (t : Real))
          (fun w : M => phi (t : Real) w ^ alpha) z) y)
    (hgradPsiPow :
      forall y : M, MDiffAt (T% fun z : M =>
        DifferentialGeometry.Geometry.Operator.gradientFun (I := I) (G.metric (t : Real))
          (fun w : M => psi (t : Real) w ^ (-beta)) z) y) :
    HasDerivWithinAt
      (fun s : Real => quotField (M := M) phi psi alpha beta s x)
      (quotLap (I := I) G phi psi alpha beta (t : Real) x +
        quotHeatRHS (I := I) G phi psi phiHeat psiHeat alpha beta
          (t : Real) x)
      D.carrier
      (t : Real) := by
  let tt : Real := (t : Real)
  let A : M -> Real := fun y => phi tt y ^ alpha
  let B : M -> Real := fun y => psi tt y ^ (-beta)
  have hA_diff : forall y : M, MDifferentiableAt I 𝓘(Real, Real) A y := by
    intro y
    exact DifferentialGeometry.Geometry.Operator.mdifferentiableAt_rpow
      (I := I) alpha (hphiDiff y) (hphiPos y)
  have hB_diff : forall y : M, MDifferentiableAt I 𝓘(Real, Real) B y := by
    intro y
    exact DifferentialGeometry.Geometry.Operator.mdifferentiableAt_rpow
      (I := I) (-beta) (hpsiDiff y) (hpsiPos y)
  have hA_lap :=
    DifferentialGeometry.Geometry.Curvature.laplacianAt_rpow (I := I) G tt
      (f := phi tt) (x := x) alpha hphiDiff hphiPos hgradPhi
  have hB_lap :=
    DifferentialGeometry.Geometry.Curvature.laplacianAt_rpow (I := I) G tt
      (f := psi tt) (x := x) (-beta) hpsiDiff hpsiPos hgradPsi
  have hAB_lap :=
    DifferentialGeometry.Geometry.Curvature.laplacianAt_mul_of_scalarRegular (I := I) G tt
      (f := A) (h := B) (x := x)
      hA_diff hB_diff hgradPhiPow hgradPsiPow
  have hgradA :=
    DifferentialGeometry.Geometry.Curvature.gradientAt_rpow (I := I) G tt
      (f := phi tt) (x := x) alpha (hphiDiff x) (hphiPos x)
  have hgradB :=
    DifferentialGeometry.Geometry.Curvature.gradientAt_rpow (I := I) G tt
      (f := psi tt) (x := x) (-beta) (hpsiDiff x) (hpsiPos x)
  have hphiPowDt :=
    hphiDt.rpow_const (p := alpha) (Or.inl (hphiPos x).ne')
  have hpsiPowDt :=
    hpsiDt.rpow_const (p := -beta) (Or.inl (hpsiPos x).ne')
  have hdt := hphiPowDt.mul hpsiPowDt
  have hfield : (fun s : Real => quotField (M := M) phi psi alpha beta s x) =
      (fun s => phi s x ^ alpha) * fun s => psi s x ^ (-beta) := by
    funext s
    rw [Pi.mul_apply]
    rfl
  have hvalue : quotLap (I := I) G phi psi alpha beta (t : Real) x +
      quotHeatRHS (I := I) G phi psi phiHeat psiHeat alpha beta (t : Real) x =
        (phiLap (t : Real) x + phiHeat (t : Real) x) * alpha *
            phi (t : Real) x ^ (alpha - 1) * psi (t : Real) x ^ (-beta) +
          phi (t : Real) x ^ alpha *
            ((psiLap (t : Real) x + psiHeat (t : Real) x) * -beta *
              psi (t : Real) x ^ (-beta - 1)) := by
    unfold quotLap quotHeatRHS quotField
    simp only [tt] at hA_lap hB_lap hAB_lap hgradA hgradB hphiLap hpsiLap
    rw [hAB_lap, hA_lap, hB_lap, hgradA, hgradB, hphiLap, hpsiLap]
    simp [A, B, tt, smul_eq_mul]
    ring_nf
  rw [hfield, hvalue]
  exact hdt

omit [Module.Finite ℝ E] in
theorem quotHeat
    [FiniteDimensional Real E]
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    [VectorBundle Real E (TangentSpace I : M -> Type _)]
    (G : DifferentialGeometry.Geometry.Curvature.MetricConnectionFamily (I := I) (M := M) Real)
    (phi psi phiLap psiLap phiHeat psiHeat : Real -> M -> Real)
    (alpha beta : Real)
    (hphiDt : forall (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D)
      x,
      HasDerivWithinAt (fun s : Real => phi s x)
        (phiLap (t : Real) x + phiHeat (t : Real) x)
        D.carrier (t : Real))
    (hpsiDt : forall (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D)
      x,
      HasDerivWithinAt (fun s : Real => psi s x)
        (psiLap (t : Real) x + psiHeat (t : Real) x)
        D.carrier (t : Real))
    (hphiLap : forall (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D)
      x,
      phiLap (t : Real) x =
        DifferentialGeometry.Geometry.Curvature.laplacianAt (I := I) G (t : Real) (phi (t : Real))
          x)
    (hpsiLap : forall (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D)
      x,
      psiLap (t : Real) x =
        DifferentialGeometry.Geometry.Curvature.laplacianAt (I := I) G (t : Real) (psi (t : Real))
          x)
    (hphiDiff : forall (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D)
      y,
      MDifferentiableAt I 𝓘(Real, Real) (phi (t : Real)) y)
    (hpsiDiff : forall (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D)
      y,
      MDifferentiableAt I 𝓘(Real, Real) (psi (t : Real)) y)
    (hphiPos : forall (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D)
      y,
      0 < phi (t : Real) y)
    (hpsiPos : forall (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D)
      y,
      0 < psi (t : Real) y)
    (hgradPhi : forall (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D)
      x,
      MDiffAt (T% fun y : M =>
        DifferentialGeometry.Geometry.Operator.gradientFun (I := I) (G.metric (t : Real))
          (phi (t : Real)) y) x)
    (hgradPsi : forall (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D)
      x,
      MDiffAt (T% fun y : M =>
        DifferentialGeometry.Geometry.Operator.gradientFun (I := I) (G.metric (t : Real))
          (psi (t : Real)) y) x)
    (hgradPhiPow : forall (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime
      D) y,
      MDiffAt (T% fun z : M =>
        DifferentialGeometry.Geometry.Operator.gradientFun (I := I) (G.metric (t : Real))
          (fun w : M => phi (t : Real) w ^ alpha) z) y)
    (hgradPsiPow : forall (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime
      D) y,
      MDiffAt (T% fun z : M =>
        DifferentialGeometry.Geometry.Operator.gradientFun (I := I) (G.metric (t : Real))
          (fun w : M => psi (t : Real) w ^ (-beta)) z) y) :
    QuotientEvolutionOn (I := I) (D := D) G
      phi psi phiHeat psiHeat alpha beta := by
  intro t x
  exact quotHeat_at (I := I) G phi psi phiLap psiLap phiHeat psiHeat
    alpha beta t x
    (hphiDt t x) (hpsiDt t x) (hphiLap t x) (hpsiLap t x)
    (hphiDiff t) (hpsiDiff t) (hphiPos t) (hpsiPos t)
    (hgradPhi t x) (hgradPsi t x) (hgradPhiPow t) (hgradPsiPow t)

omit [Module.Finite ℝ E] in
theorem quotHeat_one
    [FiniteDimensional Real E]
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    [VectorBundle Real E (TangentSpace I : M -> Type _)]
    (G : DifferentialGeometry.Geometry.Curvature.MetricConnectionFamily (I := I) (M := M) Real)
    (phi psi phiLap psiLap phiHeat psiHeat : Real -> M -> Real)
    (beta : Real)
    (hphiDt : forall (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D)
      x,
      HasDerivWithinAt (fun s : Real => phi s x)
        (phiLap (t : Real) x + phiHeat (t : Real) x)
        D.carrier (t : Real))
    (hpsiDt : forall (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D)
      x,
      HasDerivWithinAt (fun s : Real => psi s x)
        (psiLap (t : Real) x + psiHeat (t : Real) x)
        D.carrier (t : Real))
    (hphiLap : forall (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D)
      x,
      phiLap (t : Real) x =
        DifferentialGeometry.Geometry.Curvature.laplacianAt (I := I) G (t : Real) (phi (t : Real))
          x)
    (hpsiLap : forall (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D)
      x,
      psiLap (t : Real) x =
        DifferentialGeometry.Geometry.Curvature.laplacianAt (I := I) G (t : Real) (psi (t : Real))
          x)
    (hphiDiff : forall (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D)
      y,
      MDifferentiableAt I 𝓘(Real, Real) (phi (t : Real)) y)
    (hpsiDiff : forall (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D)
      y,
      MDifferentiableAt I 𝓘(Real, Real) (psi (t : Real)) y)
    (hphiPos : forall (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D)
      y,
      0 < phi (t : Real) y)
    (hpsiPos : forall (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D)
      y,
      0 < psi (t : Real) y)
    (hgradPhi : forall (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D)
      x,
      MDiffAt (T% fun y : M =>
        DifferentialGeometry.Geometry.Operator.gradientFun (I := I) (G.metric (t : Real))
          (phi (t : Real)) y) x)
    (hgradPsi : forall (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D)
      x,
      MDiffAt (T% fun y : M =>
        DifferentialGeometry.Geometry.Operator.gradientFun (I := I) (G.metric (t : Real))
          (psi (t : Real)) y) x)
    (hgradPhiPow : forall (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime
      D) y,
      MDiffAt (T% fun z : M =>
        DifferentialGeometry.Geometry.Operator.gradientFun (I := I) (G.metric (t : Real))
          (fun w : M => phi (t : Real) w ^ (1 : Real)) z) y)
    (hgradPsiPow : forall (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime
      D) y,
      MDiffAt (T% fun z : M =>
        DifferentialGeometry.Geometry.Operator.gradientFun (I := I) (G.metric (t : Real))
          (fun w : M => psi (t : Real) w ^ (-beta)) z) y) :
    QuotientEvolutionOn (I := I) (D := D) G
      phi psi phiHeat psiHeat (1 : Real) beta := by
  exact quotHeat (I := I) (D := D) G
    phi psi phiLap psiLap phiHeat psiHeat (1 : Real) beta
    hphiDt hpsiDt hphiLap hpsiLap hphiDiff hpsiDiff
    hphiPos hpsiPos hgradPhi hgradPsi hgradPhiPow hgradPsiPow

omit [Module.Finite ℝ E] in
theorem quotHeat1_of_nonneg
    [FiniteDimensional Real E]
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    [VectorBundle Real E (TangentSpace I : M -> Type _)]
    (G : DifferentialGeometry.Geometry.Curvature.MetricConnectionFamily (I := I) (M := M) Real)
    (phi psi phiLap psiLap phiHeat psiHeat : Real -> M -> Real)
    (beta : Real)
    (hphiDt : forall (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D)
      x,
      HasDerivWithinAt (fun s : Real => phi s x)
        (phiLap (t : Real) x + phiHeat (t : Real) x)
        D.carrier (t : Real))
    (hpsiDt : forall (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D)
      x,
      HasDerivWithinAt (fun s : Real => psi s x)
        (psiLap (t : Real) x + psiHeat (t : Real) x)
        D.carrier (t : Real))
    (hphiLap : forall (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D)
      x,
      phiLap (t : Real) x =
        DifferentialGeometry.Geometry.Curvature.laplacianAt (I := I) G (t : Real) (phi (t : Real))
          x)
    (hpsiLap : forall (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D)
      x,
      psiLap (t : Real) x =
        DifferentialGeometry.Geometry.Curvature.laplacianAt (I := I) G (t : Real) (psi (t : Real))
          x)
    (hphiDiff : forall (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D)
      y,
      MDifferentiableAt I 𝓘(Real, Real) (phi (t : Real)) y)
    (hpsiDiff : forall (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D)
      y,
      MDifferentiableAt I 𝓘(Real, Real) (psi (t : Real)) y)
    (hpsiPos : forall (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D)
      y,
      0 < psi (t : Real) y)
    (hgradPhi : forall (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D)
      x,
      MDiffAt (T% fun y : M =>
        DifferentialGeometry.Geometry.Operator.gradientFun (I := I) (G.metric (t : Real))
          (phi (t : Real)) y) x)
    (hgradPsi : forall (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D)
      x,
      MDiffAt (T% fun y : M =>
        DifferentialGeometry.Geometry.Operator.gradientFun (I := I) (G.metric (t : Real))
          (psi (t : Real)) y) x)
    (hgradPsiPow : forall (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime
      D) y,
      MDiffAt (T% fun z : M =>
        DifferentialGeometry.Geometry.Operator.gradientFun (I := I) (G.metric (t : Real))
          (fun w : M => psi (t : Real) w ^ (-beta)) z) y) :
    QuotientEvolutionOn (I := I) (D := D) G
      phi psi phiHeat psiHeat (1 : Real) beta := by
  intro t x
  let tt : Real := (t : Real)
  let B : M -> Real := fun y => psi tt y ^ (-beta)
  have hB_diff : forall y : M, MDifferentiableAt I 𝓘(Real, Real) B y := by
    intro y
    exact DifferentialGeometry.Geometry.Operator.mdifferentiableAt_rpow
      (I := I) (-beta) (hpsiDiff t y) (hpsiPos t y)
  have hB_lap :=
    DifferentialGeometry.Geometry.Curvature.laplacianAt_rpow (I := I) G tt
      (f := psi tt) (x := x) (-beta) (hpsiDiff t) (hpsiPos t)
      (hgradPsi t x)
  have hphiB_lap :=
    DifferentialGeometry.Geometry.Curvature.laplacianAt_mul_of_scalarRegular (I := I) G tt
      (f := phi tt) (h := B) (x := x)
      (hphiDiff t) hB_diff (hgradPhi t) (hgradPsiPow t)
  have hgradB :=
    DifferentialGeometry.Geometry.Curvature.gradientAt_rpow (I := I) G tt
      (f := psi tt) (x := x) (-beta) (hpsiDiff t x) (hpsiPos t x)
  have hpsiPowDt :=
    (hpsiDt t x).rpow_const (p := -beta) (Or.inl (hpsiPos t x).ne')
  have hdt := (hphiDt t x).mul hpsiPowDt
  have hfield_lap :
      DifferentialGeometry.Geometry.Curvature.laplacianAt (I := I) G tt
          (fun y : M => phi tt y ^ (1 : Real) * psi tt y ^ (-beta)) x =
        DifferentialGeometry.Geometry.Curvature.laplacianAt (I := I) G tt
          (fun y : M => phi tt y * B y) x := by
    congr 1
    funext y
    simp [B]
  have hfield : (fun s : Real => quotField (M := M) phi psi 1 beta s x) =
      (fun s => phi s x) * fun s => psi s x ^ (-beta) := by
    funext s
    rw [Pi.mul_apply]
    simp only [quotField, Real.rpow_one]
  have hvalue : quotLap (I := I) G phi psi 1 beta (t : Real) x +
      quotHeatRHS (I := I) G phi psi phiHeat psiHeat 1 beta (t : Real) x =
        (phiLap (t : Real) x + phiHeat (t : Real) x) * psi (t : Real) x ^ (-beta) +
          phi (t : Real) x *
            ((psiLap (t : Real) x + psiHeat (t : Real) x) * -beta *
              psi (t : Real) x ^ (-beta - 1)) := by
    unfold quotLap quotHeatRHS quotField
    simp only [tt] at hB_lap hphiB_lap hgradB hphiLap hpsiLap hfield_lap
    rw [hfield_lap, hphiB_lap, hB_lap, hgradB, hphiLap t x, hpsiLap t x]
    simp [B, tt, smul_eq_mul]
    ring_nf
  rw [hfield, hvalue]
  exact hdt

omit [Module.Finite ℝ E] in
theorem quotient_evolution_of_laplacian_identities
    [FiniteDimensional Real E]
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    [VectorBundle Real E (TangentSpace I : M -> Type _)]
    (G : DifferentialGeometry.Geometry.Curvature.MetricConnectionFamily (I := I) (M := M) Real)
    (phi psi phiLap psiLap phiHeat psiHeat : Real -> M -> Real)
    (alpha beta : Real)
    (hphiDt : forall (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D)
      x,
      HasDerivWithinAt (fun s : Real => phi s x)
        (phiLap (t : Real) x + phiHeat (t : Real) x)
        D.carrier (t : Real))
    (hpsiDt : forall (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D)
      x,
      HasDerivWithinAt (fun s : Real => psi s x)
        (psiLap (t : Real) x + psiHeat (t : Real) x)
        D.carrier (t : Real))
    (hphiLap : forall (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D)
      x,
      phiLap (t : Real) x =
        DifferentialGeometry.Geometry.Curvature.laplacianAt (I := I) G (t : Real) (phi (t : Real))
          x)
    (hpsiLap : forall (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D)
      x,
      psiLap (t : Real) x =
        DifferentialGeometry.Geometry.Curvature.laplacianAt (I := I) G (t : Real) (psi (t : Real))
          x)
    (hphiDiff : forall (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D)
      y,
      MDifferentiableAt I 𝓘(Real, Real) (phi (t : Real)) y)
    (hpsiDiff : forall (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D)
      y,
      MDifferentiableAt I 𝓘(Real, Real) (psi (t : Real)) y)
    (hphiPos : forall (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D)
      y,
      0 < phi (t : Real) y)
    (hpsiPos : forall (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D)
      y,
      0 < psi (t : Real) y)
    (hgradPhi : forall (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D)
      x,
      MDiffAt (T% fun y : M =>
        DifferentialGeometry.Geometry.Operator.gradientFun (I := I) (G.metric (t : Real))
          (phi (t : Real)) y) x)
    (hgradPsi : forall (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D)
      x,
      MDiffAt (T% fun y : M =>
        DifferentialGeometry.Geometry.Operator.gradientFun (I := I) (G.metric (t : Real))
          (psi (t : Real)) y) x)
    (hgradPhiPow : forall (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime
      D) y,
      MDiffAt (T% fun z : M =>
        DifferentialGeometry.Geometry.Operator.gradientFun (I := I) (G.metric (t : Real))
          (fun w : M => phi (t : Real) w ^ alpha) z) y)
    (hgradPsiPow : forall (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime
      D) y,
      MDiffAt (T% fun z : M =>
        DifferentialGeometry.Geometry.Operator.gradientFun (I := I) (G.metric (t : Real))
          (fun w : M => psi (t : Real) w ^ (-beta)) z) y) :
    QuotientEvolutionOn (I := I) (D := D) G
      phi psi phiHeat psiHeat alpha beta :=
  quotHeat (I := I) (D := D) G
    phi psi phiLap psiLap phiHeat psiHeat alpha beta
    hphiDt hpsiDt hphiLap hpsiLap hphiDiff hpsiDiff
    hphiPos hpsiPos hgradPhi hgradPsi hgradPhiPow hgradPsiPow

omit [Module.Finite ℝ E] in
theorem quotient_evolution_of_nonnegative_numerator_and_laplacian_identities
    [FiniteDimensional Real E]
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    [VectorBundle Real E (TangentSpace I : M -> Type _)]
    (G : DifferentialGeometry.Geometry.Curvature.MetricConnectionFamily (I := I) (M := M) Real)
    (phi psi phiLap psiLap phiHeat psiHeat : Real -> M -> Real)
    (beta : Real)
    (hphiDt : forall (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D)
      x,
      HasDerivWithinAt (fun s : Real => phi s x)
        (phiLap (t : Real) x + phiHeat (t : Real) x)
        D.carrier (t : Real))
    (hpsiDt : forall (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D)
      x,
      HasDerivWithinAt (fun s : Real => psi s x)
        (psiLap (t : Real) x + psiHeat (t : Real) x)
        D.carrier (t : Real))
    (hphiLap : forall (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D)
      x,
      phiLap (t : Real) x =
        DifferentialGeometry.Geometry.Curvature.laplacianAt (I := I) G (t : Real) (phi (t : Real))
          x)
    (hpsiLap : forall (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D)
      x,
      psiLap (t : Real) x =
        DifferentialGeometry.Geometry.Curvature.laplacianAt (I := I) G (t : Real) (psi (t : Real))
          x)
    (hphiDiff : forall (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D)
      y,
      MDifferentiableAt I 𝓘(Real, Real) (phi (t : Real)) y)
    (hpsiDiff : forall (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D)
      y,
      MDifferentiableAt I 𝓘(Real, Real) (psi (t : Real)) y)
    (hpsiPos : forall (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D)
      y,
      0 < psi (t : Real) y)
    (hgradPhi : forall (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D)
      x,
      MDiffAt (T% fun y : M =>
        DifferentialGeometry.Geometry.Operator.gradientFun (I := I) (G.metric (t : Real))
          (phi (t : Real)) y) x)
    (hgradPsi : forall (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D)
      x,
      MDiffAt (T% fun y : M =>
        DifferentialGeometry.Geometry.Operator.gradientFun (I := I) (G.metric (t : Real))
          (psi (t : Real)) y) x)
    (hgradPsiPow : forall (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime
      D) y,
      MDiffAt (T% fun z : M =>
        DifferentialGeometry.Geometry.Operator.gradientFun (I := I) (G.metric (t : Real))
          (fun w : M => psi (t : Real) w ^ (-beta)) z) y) :
    QuotientEvolutionOn (I := I) (D := D) G
      phi psi phiHeat psiHeat (1 : Real) beta :=
  quotHeat1_of_nonneg (I := I) (D := D) G
    phi psi phiLap psiLap phiHeat psiHeat beta
    hphiDt hpsiDt hphiLap hpsiLap hphiDiff hpsiDiff
    hpsiPos hgradPhi hgradPsi hgradPsiPow

omit [Module.Finite ℝ E] in
theorem quotHeatDiv
    [FiniteDimensional Real E]
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    [VectorBundle Real E (TangentSpace I : M -> Type _)]
    (G : DifferentialGeometry.Geometry.Curvature.MetricConnectionFamily (I := I) (M := M) Real)
    (phi psi phiLap psiLap phiHeat psiHeat : Real -> M -> Real)
    (alpha beta : Real)
    (hphiDt : forall (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D)
      x,
      HasDerivWithinAt (fun s : Real => phi s x)
        (phiLap (t : Real) x + phiHeat (t : Real) x)
        D.carrier (t : Real))
    (hpsiDt : forall (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D)
      x,
      HasDerivWithinAt (fun s : Real => psi s x)
        (psiLap (t : Real) x + psiHeat (t : Real) x)
        D.carrier (t : Real))
    (hphiLap : forall (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D)
      x,
      phiLap (t : Real) x =
        DifferentialGeometry.Geometry.Curvature.laplacianAt (I := I) G (t : Real) (phi (t : Real))
          x)
    (hpsiLap : forall (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D)
      x,
      psiLap (t : Real) x =
        DifferentialGeometry.Geometry.Curvature.laplacianAt (I := I) G (t : Real) (psi (t : Real))
          x)
    (hphiDiff : forall (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D)
      y,
      MDifferentiableAt I 𝓘(Real, Real) (phi (t : Real)) y)
    (hpsiDiff : forall (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D)
      y,
      MDifferentiableAt I 𝓘(Real, Real) (psi (t : Real)) y)
    (hphiPos : forall (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D)
      y,
      0 < phi (t : Real) y)
    (hpsiPos : forall (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D)
      y,
      0 < psi (t : Real) y)
    (hgradPhi : forall (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D)
      x,
      MDiffAt (T% fun y : M =>
        DifferentialGeometry.Geometry.Operator.gradientFun (I := I) (G.metric (t : Real))
          (phi (t : Real)) y) x)
    (hgradPsi : forall (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D)
      x,
      MDiffAt (T% fun y : M =>
        DifferentialGeometry.Geometry.Operator.gradientFun (I := I) (G.metric (t : Real))
          (psi (t : Real)) y) x)
    (hgradPhiPow : forall (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime
      D) y,
      MDiffAt (T% fun z : M =>
        DifferentialGeometry.Geometry.Operator.gradientFun (I := I) (G.metric (t : Real))
          (fun w : M => phi (t : Real) w ^ alpha) z) y)
    (hgradPsiPow : forall (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime
      D) y,
      MDiffAt (T% fun z : M =>
        DifferentialGeometry.Geometry.Operator.gradientFun (I := I) (G.metric (t : Real))
          (fun w : M => psi (t : Real) w ^ (-beta)) z) y) :
    QuotEvolutionDivOn (I := I) (D := D) G
      phi psi phiHeat psiHeat alpha beta := by
  have hstable :=
    quotient_evolution_of_laplacian_identities (I := I) (D := D) G
      phi psi phiLap psiLap phiHeat psiHeat alpha beta
      hphiDt hpsiDt hphiLap hpsiLap hphiDiff hpsiDiff
      hphiPos hpsiPos hgradPhi hgradPsi hgradPhiPow hgradPsiPow
  intro t x
  have h := hstable t x
  convert h using 1
  · rw [quotHeatRHSDiv_eq (I := I) G phi psi phiHeat psiHeat alpha beta
      (hpsiPos t x)]

end DifferentialGeometry.PDE.RicciFlow
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Preservation/Pinching/Quotient/Evolution.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Preservation/Pinching/Reaction/Hamilton.lean ======
section

open DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow

open scoped Manifold ContDiff BigOperators
open DifferentialGeometry.Tensor0SBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I ∞ M] [IsManifold I 1 M]

def traceFreeRicciNormSqHeatTerm
    (scalar ricciNormSq nablaRicNormSq gradScalarNormSq Q :
      Real -> M -> Real) : Real -> M -> Real :=
  fun t x =>
    -2 * nablaRicNormSq t x +
      ((2 : Real) / 3) * gradScalarNormSq t x +
      (4 * ricciNormSq t x *
          traceFreeRicciNormSq scalar ricciNormSq t x - 2 * Q t x) /
        scalar t x

def scalarHeatTerm
    (ricciNormSq : Real -> M -> Real) : Real -> M -> Real :=
  fun t x => 2 * ricciNormSq t x

abbrev PinchEvolutionOn
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (G : DifferentialGeometry.Geometry.Curvature.MetricConnectionFamily (I := I) (M := M) Real)
    (scalar ricciNormSq nablaRicNormSq gradScalarNormSq Q :
      Real -> M -> Real)
    (epsilon : Real) : Prop :=
  QuotientEvolutionOn (I := I) (D := D) G
    (traceFreeRicciNormSq scalar ricciNormSq) scalar
    (traceFreeRicciNormSqHeatTerm scalar ricciNormSq nablaRicNormSq gradScalarNormSq Q)
    (scalarHeatTerm ricciNormSq) (1 : Real) (2 - epsilon)

omit [Module.Finite ℝ E] in
theorem pinch_quotient_evolution_of_heat_equations
    [FiniteDimensional Real E]
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    [VectorBundle Real E (TangentSpace I : M -> Type _)]
    (G : DifferentialGeometry.Geometry.Curvature.MetricConnectionFamily (I := I) (M := M) Real)
    (scalar scalarLap ricciNormSq tfNormLap
      nablaRicNormSq gradScalarNormSq Q : Real -> M -> Real)
    (epsilon : Real)
    (htf : TraceFreeRicciNormSqHeatEquationOn (D := D)
      (traceFreeRicciNormSq scalar ricciNormSq) tfNormLap
      nablaRicNormSq gradScalarNormSq scalar ricciNormSq Q)
    (hscalar : ScalarEvolutionEquationOn
      (D := D) scalar scalarLap ricciNormSq)
    (htfLap : forall (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D)
      x,
      tfNormLap (t : Real) x =
        DifferentialGeometry.Geometry.Curvature.laplacianAt (I := I) G (t : Real)
          (traceFreeRicciNormSq scalar ricciNormSq (t : Real)) x)
    (hscalarLap : forall (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime
      D) x,
      scalarLap (t : Real) x =
        DifferentialGeometry.Geometry.Curvature.laplacianAt (I := I) G (t : Real)
          (scalar (t : Real)) x)
    (htfDiff : forall (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D)
      y,
      MDifferentiableAt I 𝓘(Real, Real)
        (traceFreeRicciNormSq scalar ricciNormSq (t : Real)) y)
    (hscalarDiff : forall (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime
      D) y,
      MDifferentiableAt I 𝓘(Real, Real) (scalar (t : Real)) y)
    (hscalarPos : forall (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime
      D) y,
      0 < scalar (t : Real) y)
    (hgradTf : forall (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D)
      x,
      MDiffAt (T% fun y : M =>
        DifferentialGeometry.Geometry.Operator.gradientFun (I := I) (G.metric (t : Real))
          (traceFreeRicciNormSq scalar ricciNormSq (t : Real)) y) x)
    (hgradScalar : forall (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime
      D) x,
      MDiffAt (T% fun y : M =>
        DifferentialGeometry.Geometry.Operator.gradientFun (I := I) (G.metric (t : Real))
          (scalar (t : Real)) y) x)
    (hgradScalarPow : forall
      (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D) y,
      MDiffAt (T% fun z : M =>
        DifferentialGeometry.Geometry.Operator.gradientFun (I := I) (G.metric (t : Real))
          (fun w : M => scalar (t : Real) w ^ (-(2 - epsilon))) z) y) :
    PinchEvolutionOn (I := I) (D := D) G
      scalar ricciNormSq nablaRicNormSq gradScalarNormSq Q epsilon := by
  refine quotient_evolution_of_nonnegative_numerator_and_laplacian_identities (I := I) (D := D) G
    (traceFreeRicciNormSq scalar ricciNormSq) scalar
    tfNormLap scalarLap
    (traceFreeRicciNormSqHeatTerm scalar ricciNormSq nablaRicNormSq gradScalarNormSq Q)
    (scalarHeatTerm ricciNormSq) (2 - epsilon) ?_ ?_
    htfLap hscalarLap htfDiff hscalarDiff hscalarPos
    hgradTf hgradScalar hgradScalarPow
  · intro t x
    exact htf t x (ne_of_gt (hscalarPos t x))
  · intro t x
    simpa [scalarHeatTerm] using hscalar t x

def ricciGradCoupleAt {x : M}
    (scalar : Real)
    (Ric : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) 2 x)
    (nablaRic : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) 3 x)
    (dScalar : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) 1 x) :
    Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) 3 x :=
  scalar • nablaRic -
    Tensor0SSpace.product dScalar Ric

def ricciGradCoupleSq
    (g : Real -> SmoothRiemannianMetric I M)
    (scalar : Real -> M -> Real)
    (Ric : Real -> (x : M) ->
      Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) 2 x)
    (nablaRic : Real -> (x : M) ->
      Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) 3 x) :
    Real -> M -> Real :=
  fun t x =>
    normSq0S (I := I) (g t) x 3
      (ricciGradCoupleAt (I := I)
        (scalar t x) (Ric t x) (nablaRic t x)
        (DifferentialGeometry.Geometry.Operator.differential1FormFun (I := I) (scalar t) x))

omit [Module.Finite ℝ E] in
theorem ricciGradCoupleSq_exp_inner
    [FiniteDimensional Real E]
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (G : DifferentialGeometry.Geometry.Curvature.MetricConnectionFamily (I := I) (M := M) Real)
    (scalar ricciNormSq nablaRicNormSq gradScalarNormSq : Real -> M -> Real)
    (Ric : Real -> (x : M) ->
      Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) 2 x)
    (nablaRic : Real -> (x : M) ->
      Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) 3 x)
    (t : Real) (x : M)
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (gInv : Idx -> Idx -> Real)
    (hinv : MetricInverseInBasis (I := I) (G.metric t) x basis gInv)
    (hnabla :
      nablaRicNormSq t x =
        normSq0S (I := I) (G.metric t) x 3 (nablaRic t x))
    (hric :
      ricciNormSq t x =
        normSq0S (I := I) (G.metric t) x 2 (Ric t x))
    (hgradScalarSq :
      gradScalarNormSq t x =
        (G.metric t).inner x
          (DifferentialGeometry.Geometry.Curvature.gradientAt (I := I) G t (scalar t) x)
          (DifferentialGeometry.Geometry.Curvature.gradientAt (I := I) G t (scalar t) x)) :
    ricciGradCoupleSq (I := I) (fun s : Real => G.metric s)
        scalar Ric nablaRic t x =
      scalar t x ^ 2 * nablaRicNormSq t x -
        2 * scalar t x *
          inner0S (I := I) (G.metric t) x 3 (nablaRic t x)
            (Tensor0SSpace.product
              (DifferentialGeometry.Geometry.Operator.differential1FormFun (I := I) (scalar t) x)
              (Ric t x)) +
        gradScalarNormSq t x * ricciNormSq t x := by
  have hgradOne :
      inner0S (I := I) (G.metric t) x 1
          (DifferentialGeometry.Geometry.Operator.differential1FormFun (I := I) (scalar t) x)
          (DifferentialGeometry.Geometry.Operator.differential1FormFun (I := I) (scalar t) x) =
        gradScalarNormSq t x := by
    calc
      inner0S (I := I) (G.metric t) x 1
          (DifferentialGeometry.Geometry.Operator.differential1FormFun (I := I) (scalar t) x)
          (DifferentialGeometry.Geometry.Operator.differential1FormFun (I := I) (scalar t) x)
          = (G.metric t).inner x
              (DifferentialGeometry.Geometry.Curvature.gradientAt (I := I) G t (scalar t) x)
              (DifferentialGeometry.Geometry.Curvature.gradientAt (I := I) G t (scalar t) x) := by
              simpa [DifferentialGeometry.Geometry.Curvature.gradientAt] using
                DifferentialGeometry.Geometry.Curvature.inner0S_differential1FormFun_pair_eq_grad_inner
                  (I := I) (G.metric t) (scalar t) (scalar t) x
      _ = gradScalarNormSq t x := hgradScalarSq.symm
  unfold ricciGradCoupleSq ricciGradCoupleAt
  rw [normSq0S_smul_sub_product_one_two (I := I)
    (G.metric t) x basis gInv hinv
    (scalar t x) (nablaRic t x)
    (DifferentialGeometry.Geometry.Operator.differential1FormFun (I := I) (scalar t) x)
    (Ric t x)]
  rw [← hnabla, ← hric, hgradOne]

omit [Module.Finite ℝ E] in
theorem ricciMixed_eq_gradNorm
    [FiniteDimensional Real E]
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    [T2Space M]
    (G : DifferentialGeometry.Geometry.Curvature.MetricConnectionFamily (I := I) (M := M) Real)
    (scalar : Real -> M -> Real)
    (RicSec :
      Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        (n := (∞ : WithTop ℕ∞)) 2)
    (nablaRicSec :
      Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        (n := (∞ : WithTop ℕ∞)) 3)
    (duRicNorm :
      Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        (n := (∞ : WithTop ℕ∞)) 1)
    (t : Real) (x : M)
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (gInv : Idx -> Idx -> Real)
    (hinv : MetricInverseInBasis (I := I) (G.metric t) x basis gInv)
    (hmc : DifferentialGeometry.Geometry.Connection.IsMetricCompatible
      (I := I) (G.connection t) (G.metric t))
    (hRicNabla :
      TotalNabla0SRealizes (𝕜 := Real) (E := E) (H := H) (I := I)
        (M := M) 2 (G.connection t) RicSec nablaRicSec)
    (hdu :
      DifferentialGeometry.Geometry.Operator.DuFieldRealizes (I := I)
        (fun y : M => DifferentialGeometry.Geometry.Curvature.normSq02 (I := I) (G.metric t) y
          (RicSec y))
        duRicNorm) :
    2 * inner0S (I := I) (G.metric t) x 3 (nablaRicSec x)
          (Tensor0SSpace.product
            (DifferentialGeometry.Geometry.Operator.differential1FormFun (I := I) (scalar t) x)
            (RicSec x)) =
      (G.metric t).inner x
        (DifferentialGeometry.Geometry.Curvature.gradientAt (I := I) G t
          (fun y : M =>
            DifferentialGeometry.Geometry.Curvature.normSq02 (I := I) (G.metric t) y (RicSec y)) x)
        (DifferentialGeometry.Geometry.Curvature.gradientAt (I := I) G t (scalar t) x) := by
  let W : TangentSpace I x :=
    DifferentialGeometry.Geometry.Curvature.gradientAt (I := I) G t (scalar t) x
  let normFun : M -> Real :=
    fun y : M => DifferentialGeometry.Geometry.Curvature.normSq02 (I := I) (G.metric t) y
                   (RicSec y)
  have hcontract :
      inner0S (I := I) (G.metric t) x 3 (nablaRicSec x)
          (Tensor0SSpace.product
            (DifferentialGeometry.Geometry.Operator.differential1FormFun (I := I) (scalar t) x)
            (RicSec x)) =
        inner0S (I := I) (G.metric t) x 2
          ((tensor0SCurry (I := I) (𝕜 := Real) (M := M) 2 x
              (nablaRicSec x))
            (cotangentSharp (I := I) (G.metric t) x
              (DifferentialGeometry.Geometry.Operator.differential1FormFun (I := I) (scalar t)
                x)))
          (RicSec x) := by
    exact inner0S_three_product_right (I := I) (G.metric t) x
      basis gInv hinv (nablaRicSec x)
      (DifferentialGeometry.Geometry.Operator.differential1FormFun (I := I) (scalar t) x)
        (RicSec x)
  have hsharp :
      cotangentSharp (I := I) (G.metric t) x
          (DifferentialGeometry.Geometry.Operator.differential1FormFun (I := I) (scalar t) x) =
            W := by
    simpa [W, DifferentialGeometry.Geometry.Curvature.gradientAt] using
      DifferentialGeometry.Geometry.Curvature.cotangentSharp_differential1FormFun_eq_gradientFun
        (I := I) (G.metric t) (scalar t) x
  have hduNorm :=
    DifferentialGeometry.Geometry.Curvature.du_norm02 (I := I) (G.connection t) (G.metric t) hmc
      RicSec nablaRicSec hRicNabla duRicNorm hdu (x := x) W
  have hinner_du :
      2 * inner0S (I := I) (G.metric t) x 2
          ((tensor0SCurry (I := I) (𝕜 := Real) (M := M) 2 x
              (nablaRicSec x)) W)
          (RicSec x) =
        duRicNorm x (fun _ : Fin 1 => W) := by
    rw [hduNorm]
    simp [DifferentialGeometry.Geometry.Curvature.inner02,
      DifferentialGeometry.Geometry.Curvature.tensor02FreezeNabla_eq_curry]
  have hdu_grad :
      duRicNorm x (fun _ : Fin 1 => W) =
        (G.metric t).inner x
          (DifferentialGeometry.Geometry.Curvature.gradientAt (I := I) G t normFun x) W := by
    rw [hdu x]
    change
      DifferentialGeometry.Geometry.Operator.differential1FormFun (I := I) normFun x
          (fun _ : Fin 1 => W) =
        (G.metric t).inner x
          (DifferentialGeometry.Geometry.Curvature.gradientAt (I := I) G t normFun x) W
    simpa [DifferentialGeometry.Geometry.Curvature.gradientAt] using
      DifferentialGeometry.Geometry.Operator.differential1FormFun_apply_eq_inner_gradientFun
        (I := I) (G.metric t) normFun x W
  calc
    2 * inner0S (I := I) (G.metric t) x 3 (nablaRicSec x)
          (Tensor0SSpace.product
            (DifferentialGeometry.Geometry.Operator.differential1FormFun (I := I) (scalar t) x)
            (RicSec x))
        = 2 * inner0S (I := I) (G.metric t) x 2
            ((tensor0SCurry (I := I) (𝕜 := Real) (M := M) 2 x
                (nablaRicSec x)) W)
            (RicSec x) := by
              rw [hcontract, hsharp]
    _ = duRicNorm x (fun _ : Fin 1 => W) := hinner_du
    _ = (G.metric t).inner x
          (DifferentialGeometry.Geometry.Curvature.gradientAt (I := I) G t normFun x) W := hdu_grad
    _ = (G.metric t).inner x
        (DifferentialGeometry.Geometry.Curvature.gradientAt (I := I) G t
          (fun y : M =>
            DifferentialGeometry.Geometry.Curvature.normSq02 (I := I) (G.metric t) y (RicSec y)) x)
        (DifferentialGeometry.Geometry.Curvature.gradientAt (I := I) G t (scalar t) x) := rfl

omit [Module.Finite ℝ E] in
theorem ricciMixed_eq_tfGrad
    [FiniteDimensional Real E]
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    [T2Space M]
    (G : DifferentialGeometry.Geometry.Curvature.MetricConnectionFamily (I := I) (M := M) Real)
    (scalar ricciNormSq gradScalarNormSq : Real -> M -> Real)
    (RicSec :
      Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        (n := (∞ : WithTop ℕ∞)) 2)
    (nablaRicSec :
      Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        (n := (∞ : WithTop ℕ∞)) 3)
    (duRicNorm :
      Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        (n := (∞ : WithTop ℕ∞)) 1)
    (t : Real) (x : M)
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (gInv : Idx -> Idx -> Real)
    (hinv : MetricInverseInBasis (I := I) (G.metric t) x basis gInv)
    (hmc : DifferentialGeometry.Geometry.Connection.IsMetricCompatible
      (I := I) (G.connection t) (G.metric t))
    (hRicNabla :
      TotalNabla0SRealizes (𝕜 := Real) (E := E) (H := H) (I := I)
        (M := M) 2 (G.connection t) RicSec nablaRicSec)
    (hdu :
      DifferentialGeometry.Geometry.Operator.DuFieldRealizes (I := I)
        (fun y : M => DifferentialGeometry.Geometry.Curvature.normSq02 (I := I) (G.metric t) y
          (RicSec y))
        duRicNorm)
    (hricNorm : forall y : M,
      ricciNormSq t y =
        DifferentialGeometry.Geometry.Curvature.normSq02 (I := I) (G.metric t) y (RicSec y))
    (hnormDiff : MDifferentiableAt I 𝓘(Real, Real)
      (fun y : M => DifferentialGeometry.Geometry.Curvature.normSq02 (I := I) (G.metric t) y
        (RicSec y)) x)
    (hscalarDiff : MDifferentiableAt I 𝓘(Real, Real) (scalar t) x)
    (hgradScalarSq :
      gradScalarNormSq t x =
        (G.metric t).inner x
          (DifferentialGeometry.Geometry.Curvature.gradientAt (I := I) G t (scalar t) x)
          (DifferentialGeometry.Geometry.Curvature.gradientAt (I := I) G t (scalar t) x)) :
    2 * scalar t x *
        inner0S (I := I) (G.metric t) x 3 (nablaRicSec x)
          (Tensor0SSpace.product
            (DifferentialGeometry.Geometry.Operator.differential1FormFun (I := I) (scalar t) x)
            (RicSec x)) =
      scalar t x *
        ((G.metric t).inner x
          (DifferentialGeometry.Geometry.Curvature.gradientAt (I := I) G t
            (traceFreeRicciNormSq scalar ricciNormSq t) x)
          (DifferentialGeometry.Geometry.Curvature.gradientAt (I := I) G t (scalar t) x) +
            ((2 : Real) / 3) * scalar t x * gradScalarNormSq t x) := by
  let R : M -> Real := scalar t
  let normFun : M -> Real :=
    fun y : M => DifferentialGeometry.Geometry.Curvature.normSq02 (I := I) (G.metric t) y
                   (RicSec y)
  let sqFun : M -> Real := fun y : M => R y * R y
  have hraw :=
    ricciMixed_eq_gradNorm (I := I) G scalar RicSec nablaRicSec duRicNorm
      t x basis gInv hinv hmc hRicNabla hdu
  have htfFun :
      traceFreeRicciNormSq scalar ricciNormSq t =
        fun y : M => normFun y - ((1 / 3 : Real) • sqFun) y := by
    funext y
    simp [traceFreeRicciNormSq, traceFreeRicciNormSqOf, traceFreeRicciNormSqAtOf,
      normFun, sqFun, R, hricNorm y]
    ring
  have hsqDiff : MDifferentiableAt I 𝓘(Real, Real) sqFun x := by
    exact hscalarDiff.mul hscalarDiff
  have hthirdDiff : MDifferentiableAt I 𝓘(Real, Real)
      ((1 / 3 : Real) • sqFun) x := by
    exact hsqDiff.const_smul (1 / 3 : Real)
  have hgradSq :
      DifferentialGeometry.Geometry.Curvature.gradientAt (I := I) G t sqFun x =
        (2 * R x) • DifferentialGeometry.Geometry.Curvature.gradientAt (I := I) G t R x := by
    unfold DifferentialGeometry.Geometry.Curvature.gradientAt
    exact DifferentialGeometry.Geometry.Operator.gradientFun_mul_self (I := I) (G.metric t)
      hscalarDiff
  have hgradSqFun :
      DifferentialGeometry.Geometry.Operator.gradientFun (I := I) (G.metric t) sqFun x =
        (2 * R x) • DifferentialGeometry.Geometry.Operator.gradientFun (I := I) (G.metric t) R
          x := by
    simpa [DifferentialGeometry.Geometry.Curvature.gradientAt] using hgradSq
  have hgradTf :
      DifferentialGeometry.Geometry.Curvature.gradientAt (I := I) G t
          (traceFreeRicciNormSq scalar ricciNormSq t) x =
        DifferentialGeometry.Geometry.Curvature.gradientAt (I := I) G t normFun x -
          (((2 : Real) / 3) * R x) •
            DifferentialGeometry.Geometry.Curvature.gradientAt (I := I) G t R x := by
    rw [htfFun]
    unfold DifferentialGeometry.Geometry.Curvature.gradientAt
    rw [DifferentialGeometry.Geometry.Operator.gradientFun_sub (I := I) (G.metric t) hnormDiff
      hthirdDiff]
    rw [DifferentialGeometry.Geometry.Operator.gradientFun_const_smul (I := I) (G.metric t)
      (1 / 3 : Real) hsqDiff]
    change
      DifferentialGeometry.Geometry.Operator.gradientFun (I := I) (G.metric t) normFun x -
          (1 / 3 : Real) • DifferentialGeometry.Geometry.Operator.gradientFun (I := I)
            (G.metric t) sqFun x =
        DifferentialGeometry.Geometry.Operator.gradientFun (I := I) (G.metric t) normFun x -
          (((2 : Real) / 3) * R x) •
            DifferentialGeometry.Geometry.Operator.gradientFun (I := I) (G.metric t) R x
    rw [hgradSqFun]
    simp [smul_smul, R]
    ring_nf
  have hgradNorm :
      DifferentialGeometry.Geometry.Curvature.gradientAt (I := I) G t normFun x =
        DifferentialGeometry.Geometry.Curvature.gradientAt (I := I) G t
            (traceFreeRicciNormSq scalar ricciNormSq t) x +
          (((2 : Real) / 3) * R x) •
            DifferentialGeometry.Geometry.Curvature.gradientAt (I := I) G t R x := by
    rw [hgradTf]
    abel
  calc
    2 * scalar t x *
        inner0S (I := I) (G.metric t) x 3 (nablaRicSec x)
          (Tensor0SSpace.product
            (DifferentialGeometry.Geometry.Operator.differential1FormFun (I := I) (scalar t) x)
            (RicSec x))
        = scalar t x *
            (2 * inner0S (I := I) (G.metric t) x 3 (nablaRicSec x)
              (Tensor0SSpace.product
                (DifferentialGeometry.Geometry.Operator.differential1FormFun (I := I) (scalar t)
                  x)
                (RicSec x))) := by ring
    _ = scalar t x *
            (G.metric t).inner x
              (DifferentialGeometry.Geometry.Curvature.gradientAt (I := I) G t normFun x)
              (DifferentialGeometry.Geometry.Curvature.gradientAt (I := I) G t (scalar t) x) := by
            rw [hraw]
    _ = scalar t x *
        ((G.metric t).inner x
          (DifferentialGeometry.Geometry.Curvature.gradientAt (I := I) G t
            (traceFreeRicciNormSq scalar ricciNormSq t) x)
          (DifferentialGeometry.Geometry.Curvature.gradientAt (I := I) G t (scalar t) x) +
            ((2 : Real) / 3) * scalar t x * gradScalarNormSq t x) := by
          rw [hgradNorm]
          simp [R, DifferentialGeometry.Geometry.Curvature.gradientAt, hgradScalarSq, smul_eq_mul,
            mul_assoc, mul_comm]

omit [Module.Finite ℝ E] in
theorem ricciGradCoupleSq_exp_mixed
    [FiniteDimensional Real E]
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (G : DifferentialGeometry.Geometry.Curvature.MetricConnectionFamily (I := I) (M := M) Real)
    (scalar ricciNormSq nablaRicNormSq gradScalarNormSq : Real -> M -> Real)
    (Ric : Real -> (x : M) ->
      Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) 2 x)
    (nablaRic : Real -> (x : M) ->
      Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) 3 x)
    (t : Real) (x : M)
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (gInv : Idx -> Idx -> Real)
    (hinv : MetricInverseInBasis (I := I) (G.metric t) x basis gInv)
    (hnabla :
      nablaRicNormSq t x =
        normSq0S (I := I) (G.metric t) x 3 (nablaRic t x))
    (hric :
      ricciNormSq t x =
        normSq0S (I := I) (G.metric t) x 2 (Ric t x))
    (hgradScalarSq :
      gradScalarNormSq t x =
        (G.metric t).inner x
          (DifferentialGeometry.Geometry.Curvature.gradientAt (I := I) G t (scalar t) x)
          (DifferentialGeometry.Geometry.Curvature.gradientAt (I := I) G t (scalar t) x))
    (hmixed :
      2 * scalar t x *
          inner0S (I := I) (G.metric t) x 3 (nablaRic t x)
            (Tensor0SSpace.product
              (DifferentialGeometry.Geometry.Operator.differential1FormFun (I := I) (scalar t) x)
              (Ric t x)) =
        scalar t x *
          ((G.metric t).inner x
            (DifferentialGeometry.Geometry.Curvature.gradientAt (I := I) G t
              (traceFreeRicciNormSq scalar ricciNormSq t) x)
            (DifferentialGeometry.Geometry.Curvature.gradientAt (I := I) G t (scalar t) x) +
              ((2 : Real) / 3) * scalar t x * gradScalarNormSq t x)) :
    ricciGradCoupleSq (I := I) (fun s : Real => G.metric s)
        scalar Ric nablaRic t x =
      scalar t x ^ 2 * nablaRicNormSq t x -
        scalar t x *
          ((G.metric t).inner x
            (DifferentialGeometry.Geometry.Curvature.gradientAt (I := I) G t
              (traceFreeRicciNormSq scalar ricciNormSq t) x)
            (DifferentialGeometry.Geometry.Curvature.gradientAt (I := I) G t (scalar t) x) +
              ((2 : Real) / 3) * scalar t x * gradScalarNormSq t x) +
        gradScalarNormSq t x * ricciNormSq t x := by
  rw [ricciGradCoupleSq_exp_inner (I := I) G scalar ricciNormSq
    nablaRicNormSq gradScalarNormSq Ric nablaRic t x basis gInv hinv
    hnabla hric hgradScalarSq]
  rw [hmixed]

def pinchDriftTerm
    (G : DifferentialGeometry.Geometry.Curvature.MetricConnectionFamily (I := I) (M := M) Real)
    (scalar ricciNormSq : Real -> M -> Real)
    (epsilon : Real) : Real -> M -> Real :=
  fun t x =>
    2 * (1 - epsilon) / scalar t x *
      (G.metric t).inner x
        (DifferentialGeometry.Geometry.Curvature.gradientAt (I := I) G t (scalar t) x)
        (DifferentialGeometry.Geometry.Curvature.gradientAt (I := I) G t
          (quotField (M := M) (traceFreeRicciNormSq scalar ricciNormSq)
            scalar (1 : Real) (2 - epsilon) t) x)

def pinchSquareTerm
    (scalar coupleSq : Real -> M -> Real)
    (epsilon : Real) : Real -> M -> Real :=
  fun t x => -2 / scalar t x ^ (4 - epsilon) * coupleSq t x

def pinchGradTerm
    (scalar ricciNormSq gradScalarNormSq : Real -> M -> Real)
    (epsilon : Real) : Real -> M -> Real :=
  fun t x =>
    -epsilon * (1 - epsilon) / scalar t x ^ (4 - epsilon) *
      traceFreeRicciNormSq scalar ricciNormSq t x * gradScalarNormSq t x

def pinchReactTerm
    (scalar ricciNormSq Q : Real -> M -> Real)
    (epsilon : Real) : Real -> M -> Real :=
  fun t x =>
    -2 / scalar t x ^ (3 - epsilon) *
      (Q t x -
        epsilon * ricciNormSq t x * traceFreeRicciNormSq scalar ricciNormSq t x)

def pinchEvolutionRHS
    (G : DifferentialGeometry.Geometry.Curvature.MetricConnectionFamily (I := I) (M := M) Real)
    (scalar ricciNormSq gradScalarNormSq coupleSq Q : Real -> M -> Real)
    (epsilon : Real) : Real -> M -> Real :=
  fun t x =>
    pinchDriftTerm (I := I) G scalar ricciNormSq epsilon t x +
      pinchSquareTerm scalar coupleSq epsilon t x +
      pinchGradTerm scalar ricciNormSq gradScalarNormSq epsilon t x +
      pinchReactTerm scalar ricciNormSq Q epsilon t x

omit [Module.Finite ℝ E] in
theorem pinchDrift_exp
    [FiniteDimensional Real E]
    [hVectorBundle : VectorBundle Real E (TangentSpace I : M -> Type _)]
    (G : DifferentialGeometry.Geometry.Curvature.MetricConnectionFamily (I := I) (M := M) Real)
    (scalar ricciNormSq gradScalarNormSq : Real -> M -> Real)
    (epsilon t : Real) (x : M)
    (hscalar : 0 < scalar t x)
    (htfDiff : MDifferentiableAt I 𝓘(Real, Real)
      (traceFreeRicciNormSq scalar ricciNormSq t) x)
    (hscalarDiff : MDifferentiableAt I 𝓘(Real, Real) (scalar t) x)
    (hgradScalarSq :
      gradScalarNormSq t x =
        (G.metric t).inner x
          (DifferentialGeometry.Geometry.Curvature.gradientAt (I := I) G t (scalar t) x)
          (DifferentialGeometry.Geometry.Curvature.gradientAt (I := I) G t (scalar t) x)) :
    pinchDriftTerm (I := I) G scalar ricciNormSq epsilon t x =
      2 * (1 - epsilon) *
        (((G.metric t).inner x
            (DifferentialGeometry.Geometry.Curvature.gradientAt (I := I) G t
              (traceFreeRicciNormSq scalar ricciNormSq t) x)
            (DifferentialGeometry.Geometry.Curvature.gradientAt (I := I) G t (scalar t) x)) /
            scalar t x ^ (3 - epsilon) -
          (2 - epsilon) *
            traceFreeRicciNormSq scalar ricciNormSq t x *
            gradScalarNormSq t x / scalar t x ^ (4 - epsilon)) := by
  let _ := hVectorBundle
  let phi : M -> Real := traceFreeRicciNormSq scalar ricciNormSq t
  let R : M -> Real := scalar t
  let Rpow : M -> Real := fun y => R y ^ (-(2 - epsilon))
  have hRpowDiff : MDifferentiableAt I 𝓘(Real, Real) Rpow x := by
    exact DifferentialGeometry.Geometry.Operator.mdifferentiableAt_rpow
      (I := I) (-(2 - epsilon)) hscalarDiff hscalar
  have hmul :
      DifferentialGeometry.Geometry.Curvature.gradientAt (I := I) G t (fun y : M => phi y * Rpow y)
        x =
        phi x • DifferentialGeometry.Geometry.Curvature.gradientAt (I := I) G t Rpow x +
          Rpow x • DifferentialGeometry.Geometry.Curvature.gradientAt (I := I) G t phi x := by
    exact DifferentialGeometry.Geometry.Curvature.gradientAt_mul (I := I) G t
      (f := phi) (h := Rpow) (x := x) htfDiff hRpowDiff
  have hpow :
      DifferentialGeometry.Geometry.Curvature.gradientAt (I := I) G t Rpow x =
        (-(2 - epsilon) * R x ^ (-(2 - epsilon) - 1)) •
          DifferentialGeometry.Geometry.Curvature.gradientAt (I := I) G t R x := by
    exact DifferentialGeometry.Geometry.Curvature.gradientAt_rpow (I := I) G t
      (f := R) (x := x) (-(2 - epsilon)) hscalarDiff hscalar
  have hfield :
      quotField (M := M) (traceFreeRicciNormSq scalar ricciNormSq)
          scalar (1 : Real) (2 - epsilon) t =
        fun y : M => phi y * Rpow y := by
    funext y
    simp [quotField, phi, R, Rpow]
  have hpow3 :
      scalar t x ^ (3 - epsilon) =
        scalar t x * scalar t x ^ (2 - epsilon) := by
    rw [show 3 - epsilon = 1 + (2 - epsilon) by ring]
    rw [Real.rpow_add hscalar]
    simp
  have hpow4 :
      scalar t x ^ (4 - epsilon) =
        scalar t x * scalar t x ^ (3 - epsilon) := by
    rw [show 4 - epsilon = 1 + (3 - epsilon) by ring]
    rw [Real.rpow_add hscalar]
    simp
  have hnegpow :
      Rpow x = (scalar t x ^ (2 - epsilon))⁻¹ := by
    simpa [R, Rpow] using Real.rpow_neg hscalar.le (2 - epsilon)
  have hnegpow1 :
      scalar t x ^ (-(2 - epsilon) - 1) =
        (scalar t x ^ (3 - epsilon))⁻¹ := by
    rw [show -(2 - epsilon) - 1 = -(3 - epsilon) by ring]
    simpa using Real.rpow_neg hscalar.le (3 - epsilon)
  have hinnerSymm :
      (G.metric t).inner x
          (DifferentialGeometry.Geometry.Curvature.gradientAt (I := I) G t (scalar t) x)
          (DifferentialGeometry.Geometry.Curvature.gradientAt (I := I) G t
            (traceFreeRicciNormSq scalar ricciNormSq t) x) =
        (G.metric t).inner x
          (DifferentialGeometry.Geometry.Curvature.gradientAt (I := I) G t
            (traceFreeRicciNormSq scalar ricciNormSq t) x)
          (DifferentialGeometry.Geometry.Curvature.gradientAt (I := I) G t (scalar t) x) :=
    (G.metric t).symm x _ _
  unfold pinchDriftTerm
  rw [hfield]
  rw [hmul, hpow]
  rw [hgradScalarSq]
  rw [hnegpow, hnegpow1]
  rw [hpow3, hpow4]
  simp only [div_eq_mul_inv, DifferentialGeometry.Geometry.Curvature.gradientAt_eq,
    DifferentialGeometry.Geometry.Operator.gradientFun_eq,
    DifferentialGeometry.Geometry.Operator.metricSharp_def, neg_sub, mul_inv_rev, map_add,
      map_smul, smul_eq_mul,
    phi, R]
  unfold DifferentialGeometry.Geometry.Curvature.gradientAt
    DifferentialGeometry.Geometry.Operator.gradientFun
    DifferentialGeometry.Geometry.Operator.metricSharp at hinnerSymm
  rw [hinnerSymm]
  field_simp [hscalar.ne']
  rw [hpow3]
  ring_nf

omit [Module.Finite ℝ E] in
omit [IsManifold I 1 M] in
theorem quotient_heat_rhs_eq_pinch_evolution_rhs_of_parts
    [FiniteDimensional Real E]
    (G : DifferentialGeometry.Geometry.Curvature.MetricConnectionFamily (I := I) (M := M) Real)
    (scalar ricciNormSq nablaRicNormSq gradScalarNormSq
      coupleSq Q : Real -> M -> Real)
    (epsilon t : Real) (x : M)
    (hscalar : 0 < scalar t x)
    (hgradScalarSq :
      gradScalarNormSq t x =
        (G.metric t).inner x
          (DifferentialGeometry.Geometry.Curvature.gradientAt (I := I) G t (scalar t) x)
          (DifferentialGeometry.Geometry.Curvature.gradientAt (I := I) G t (scalar t) x))
    (hdrift :
      pinchDriftTerm (I := I) G scalar ricciNormSq epsilon t x =
        2 * (1 - epsilon) *
          (((G.metric t).inner x
              (DifferentialGeometry.Geometry.Curvature.gradientAt (I := I) G t
                (traceFreeRicciNormSq scalar ricciNormSq t) x)
              (DifferentialGeometry.Geometry.Curvature.gradientAt (I := I) G t (scalar t) x)) /
              scalar t x ^ (3 - epsilon) -
            (2 - epsilon) *
              traceFreeRicciNormSq scalar ricciNormSq t x *
              gradScalarNormSq t x / scalar t x ^ (4 - epsilon)))
    (hcouple :
      coupleSq t x =
        scalar t x ^ 2 * nablaRicNormSq t x -
          scalar t x *
            ((G.metric t).inner x
              (DifferentialGeometry.Geometry.Curvature.gradientAt (I := I) G t
                (traceFreeRicciNormSq scalar ricciNormSq t) x)
              (DifferentialGeometry.Geometry.Curvature.gradientAt (I := I) G t (scalar t) x) +
                ((2 : Real) / 3) * scalar t x * gradScalarNormSq t x) +
          gradScalarNormSq t x * ricciNormSq t x) :
    quotHeatRHS (I := I) G
        (traceFreeRicciNormSq scalar ricciNormSq) scalar
        (traceFreeRicciNormSqHeatTerm scalar ricciNormSq nablaRicNormSq gradScalarNormSq Q)
        (scalarHeatTerm ricciNormSq) (1 : Real) (2 - epsilon) t x =
      pinchEvolutionRHS (I := I) G scalar ricciNormSq gradScalarNormSq
        coupleSq Q epsilon t x := by
  have hdiv :=
    quotHeatRHSDiv_eq (I := I) G
      (traceFreeRicciNormSq scalar ricciNormSq) scalar
      (traceFreeRicciNormSqHeatTerm scalar ricciNormSq nablaRicNormSq gradScalarNormSq Q)
      (scalarHeatTerm ricciNormSq) (1 : Real) (2 - epsilon)
      (t := t) (x := x) hscalar
  rw [← hdiv]
  have hpow32 :
      scalar t x ^ (3 - epsilon) =
        scalar t x * scalar t x ^ (2 - epsilon) := by
    rw [show 3 - epsilon = 1 + (2 - epsilon) by ring]
    rw [Real.rpow_add hscalar]
    simp
  have hpow43 :
      scalar t x ^ (4 - epsilon) =
        scalar t x * scalar t x ^ (3 - epsilon) := by
    rw [show 4 - epsilon = 1 + (3 - epsilon) by ring]
    rw [Real.rpow_add hscalar]
    simp
  have hpow2_ne : scalar t x ^ (2 - epsilon) ≠ 0 :=
    (Real.rpow_pos_of_pos hscalar (2 - epsilon)).ne'
  have hpow3_ne : scalar t x ^ (3 - epsilon) ≠ 0 :=
    (Real.rpow_pos_of_pos hscalar (3 - epsilon)).ne'
  have hpow4_ne : scalar t x ^ (4 - epsilon) ≠ 0 :=
    (Real.rpow_pos_of_pos hscalar (4 - epsilon)).ne'
  have hpow32_inv :
      (scalar t x ^ (3 - epsilon))⁻¹ =
        (scalar t x)⁻¹ * (scalar t x ^ (2 - epsilon))⁻¹ := by
    rw [hpow32]
    simp [mul_inv_rev, mul_comm]
  have hpow43_inv :
      (scalar t x ^ (4 - epsilon))⁻¹ =
        (scalar t x)⁻¹ * (scalar t x ^ (3 - epsilon))⁻¹ := by
    rw [hpow43]
    simp [mul_inv_rev, mul_comm]
  unfold quotHeatRHSDiv pinchEvolutionRHS pinchSquareTerm pinchGradTerm
    pinchReactTerm traceFreeRicciNormSqHeatTerm scalarHeatTerm
  rw [hdrift, hcouple]
  rw [hgradScalarSq]
  unfold traceFreeRicciNormSq traceFreeRicciNormSqOf traceFreeRicciNormSqAtOf
  ring_nf
  rw [hpow32, hpow43]
  simp [hpow32_inv]
  field_simp [hscalar.ne']
  ring_nf

omit [Module.Finite ℝ E] in
theorem quotient_heat_rhs_eq_pinch_evolution_rhs
    [FiniteDimensional Real E]
    [VectorBundle Real E (TangentSpace I : M -> Type _)]
    (G : DifferentialGeometry.Geometry.Curvature.MetricConnectionFamily (I := I) (M := M) Real)
    (scalar ricciNormSq nablaRicNormSq gradScalarNormSq
      coupleSq Q : Real -> M -> Real)
    (epsilon t : Real) (x : M)
    (hscalar : 0 < scalar t x)
    (hgradScalarSq :
      gradScalarNormSq t x =
        (G.metric t).inner x
          (DifferentialGeometry.Geometry.Curvature.gradientAt (I := I) G t (scalar t) x)
          (DifferentialGeometry.Geometry.Curvature.gradientAt (I := I) G t (scalar t) x))
    (htfDiff : MDifferentiableAt I 𝓘(Real, Real)
      (traceFreeRicciNormSq scalar ricciNormSq t) x)
    (hscalarDiff : MDifferentiableAt I 𝓘(Real, Real) (scalar t) x)
    (hcouple :
      coupleSq t x =
        scalar t x ^ 2 * nablaRicNormSq t x -
          scalar t x *
            ((G.metric t).inner x
              (DifferentialGeometry.Geometry.Curvature.gradientAt (I := I) G t
                (traceFreeRicciNormSq scalar ricciNormSq t) x)
              (DifferentialGeometry.Geometry.Curvature.gradientAt (I := I) G t (scalar t) x) +
                ((2 : Real) / 3) * scalar t x * gradScalarNormSq t x) +
          gradScalarNormSq t x * ricciNormSq t x) :
    quotHeatRHS (I := I) G
        (traceFreeRicciNormSq scalar ricciNormSq) scalar
        (traceFreeRicciNormSqHeatTerm scalar ricciNormSq nablaRicNormSq gradScalarNormSq Q)
        (scalarHeatTerm ricciNormSq) (1 : Real) (2 - epsilon) t x =
      pinchEvolutionRHS (I := I) G scalar ricciNormSq gradScalarNormSq
        coupleSq Q epsilon t x := by
  refine quotient_heat_rhs_eq_pinch_evolution_rhs_of_parts (I := I) G scalar ricciNormSq
    nablaRicNormSq gradScalarNormSq coupleSq Q epsilon t x
    hscalar hgradScalarSq ?_ hcouple
  exact pinchDrift_exp (I := I) G scalar ricciNormSq gradScalarNormSq
    epsilon t x hscalar htfDiff hscalarDiff hgradScalarSq

omit [Module.Finite ℝ E] in
theorem pinch_quotient_evolution_of_coupling_identity
    [FiniteDimensional Real E]
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    [VectorBundle Real E (TangentSpace I : M -> Type _)]
    (G : DifferentialGeometry.Geometry.Curvature.MetricConnectionFamily (I := I) (M := M) Real)
    (scalar ricciNormSq nablaRicNormSq gradScalarNormSq
      coupleSq Q : Real -> M -> Real)
    (epsilon : Real)
    (hsetup : PinchEvolutionOn (I := I) (D := D) G
      scalar ricciNormSq nablaRicNormSq gradScalarNormSq Q epsilon)
    (hscalar : forall (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D)
      x,
      0 < scalar (t : Real) x)
    (hgradScalarSq : forall (t :
      DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D) x,
      gradScalarNormSq (t : Real) x =
        (G.metric (t : Real)).inner x
          (DifferentialGeometry.Geometry.Curvature.gradientAt (I := I) G (t : Real)
            (scalar (t : Real)) x)
          (DifferentialGeometry.Geometry.Curvature.gradientAt (I := I) G (t : Real)
            (scalar (t : Real)) x))
    (htfDiff : forall (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D)
      x,
      MDifferentiableAt I 𝓘(Real, Real)
        (traceFreeRicciNormSq scalar ricciNormSq (t : Real)) x)
    (hscalarDiff : forall (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime
      D) x,
      MDifferentiableAt I 𝓘(Real, Real) (scalar (t : Real)) x)
    (hcouple : forall (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D)
      x,
      coupleSq (t : Real) x =
        scalar (t : Real) x ^ 2 * nablaRicNormSq (t : Real) x -
          scalar (t : Real) x *
            ((G.metric (t : Real)).inner x
              (DifferentialGeometry.Geometry.Curvature.gradientAt (I := I) G (t : Real)
                (traceFreeRicciNormSq scalar ricciNormSq (t : Real)) x)
              (DifferentialGeometry.Geometry.Curvature.gradientAt (I := I) G (t : Real)
                (scalar (t : Real)) x) +
                ((2 : Real) / 3) * scalar (t : Real) x *
                  gradScalarNormSq (t : Real) x) +
          gradScalarNormSq (t : Real) x * ricciNormSq (t : Real) x) :
    forall (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D) (x : M),
      HasDerivWithinAt
        (fun s : Real =>
          quotField (M := M) (traceFreeRicciNormSq scalar ricciNormSq)
            scalar (1 : Real) (2 - epsilon) s x)
        (quotLap (I := I) G (traceFreeRicciNormSq scalar ricciNormSq)
            scalar (1 : Real) (2 - epsilon) (t : Real) x +
          pinchEvolutionRHS (I := I) G scalar ricciNormSq gradScalarNormSq
            coupleSq Q epsilon (t : Real) x)
        D.carrier
        (t : Real) := by
  intro t x
  have h := hsetup t x
  have hrhs :=
    quotient_heat_rhs_eq_pinch_evolution_rhs (I := I) G scalar ricciNormSq nablaRicNormSq
      gradScalarNormSq coupleSq Q epsilon (t : Real) x
      (hscalar t x) (hgradScalarSq t x) (htfDiff t x)
      (hscalarDiff t x) (hcouple t x)
  rw [hrhs] at h
  exact h

omit [Module.Finite ℝ E] in
theorem pinch_quotient_evolution_of_mixed_term_identity
    [FiniteDimensional Real E]
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    [VectorBundle Real E (TangentSpace I : M -> Type _)]
    (G : DifferentialGeometry.Geometry.Curvature.MetricConnectionFamily (I := I) (M := M) Real)
    (scalar ricciNormSq nablaRicNormSq gradScalarNormSq Q : Real -> M -> Real)
    (Ric : Real -> (x : M) ->
      Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) 2 x)
    (nablaRic : Real -> (x : M) ->
      Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) 3 x)
    (epsilon : Real)
    (hsetup : PinchEvolutionOn (I := I) (D := D) G
      scalar ricciNormSq nablaRicNormSq gradScalarNormSq Q epsilon)
    (hscalar : forall (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D)
      x,
      0 < scalar (t : Real) x)
    (hgradScalarSq : forall (t :
      DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D) x,
      gradScalarNormSq (t : Real) x =
        (G.metric (t : Real)).inner x
          (DifferentialGeometry.Geometry.Curvature.gradientAt (I := I) G (t : Real)
            (scalar (t : Real)) x)
          (DifferentialGeometry.Geometry.Curvature.gradientAt (I := I) G (t : Real)
            (scalar (t : Real)) x))
    (htfDiff : forall (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D)
      x,
      MDifferentiableAt I 𝓘(Real, Real)
        (traceFreeRicciNormSq scalar ricciNormSq (t : Real)) x)
    (hscalarDiff : forall (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime
      D) x,
      MDifferentiableAt I 𝓘(Real, Real) (scalar (t : Real)) x)
    (basis : forall (_t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D)
      (x : M),
      Module.Basis Idx Real (TangentSpace I x))
    (gInv : forall (_t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D)
      (_x : M),
      Idx -> Idx -> Real)
    (hinv : forall (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D)
      (x : M),
      MetricInverseInBasis (I := I) (G.metric (t : Real)) x
        (basis t x) (gInv t x))
    (hnabla : forall (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D)
      (x : M),
      nablaRicNormSq (t : Real) x =
        normSq0S (I := I) (G.metric (t : Real)) x 3
          (nablaRic (t : Real) x))
    (hric : forall (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D)
      (x : M),
      ricciNormSq (t : Real) x =
        normSq0S (I := I) (G.metric (t : Real)) x 2
          (Ric (t : Real) x))
    (hmixed : forall (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D)
      (x : M),
      2 * scalar (t : Real) x *
          inner0S (I := I) (G.metric (t : Real)) x 3
            (nablaRic (t : Real) x)
            (Tensor0SSpace.product
              (DifferentialGeometry.Geometry.Operator.differential1FormFun (I := I)
                (scalar (t : Real)) x)
              (Ric (t : Real) x)) =
        scalar (t : Real) x *
          ((G.metric (t : Real)).inner x
            (DifferentialGeometry.Geometry.Curvature.gradientAt (I := I) G (t : Real)
              (traceFreeRicciNormSq scalar ricciNormSq (t : Real)) x)
            (DifferentialGeometry.Geometry.Curvature.gradientAt (I := I) G (t : Real)
              (scalar (t : Real)) x) +
              ((2 : Real) / 3) * scalar (t : Real) x *
                gradScalarNormSq (t : Real) x)) :
    forall (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D) (x : M),
      HasDerivWithinAt
        (fun s : Real =>
          quotField (M := M) (traceFreeRicciNormSq scalar ricciNormSq)
            scalar (1 : Real) (2 - epsilon) s x)
        (quotLap (I := I) G (traceFreeRicciNormSq scalar ricciNormSq)
            scalar (1 : Real) (2 - epsilon) (t : Real) x +
          pinchEvolutionRHS (I := I) G scalar ricciNormSq gradScalarNormSq
            (ricciGradCoupleSq (I := I)
              (fun s : Real => G.metric s) scalar Ric nablaRic)
            Q epsilon (t : Real) x)
        D.carrier
        (t : Real) := by
  refine pinch_quotient_evolution_of_coupling_identity (I := I) G scalar ricciNormSq
    nablaRicNormSq gradScalarNormSq
    (ricciGradCoupleSq (I := I)
      (fun s : Real => G.metric s) scalar Ric nablaRic)
    Q epsilon hsetup hscalar hgradScalarSq htfDiff hscalarDiff ?_
  intro t x
  exact ricciGradCoupleSq_exp_mixed (I := I) G scalar ricciNormSq
    nablaRicNormSq gradScalarNormSq Ric nablaRic (t : Real) x
    (basis t x) (gInv t x) (hinv t x) (hnabla t x) (hric t x)
    (hgradScalarSq t x) (hmixed t x)

omit [Module.Finite ℝ E] in
theorem pinch_quotient_evolution_of_tensor_sections
    [FiniteDimensional Real E]
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    [T2Space M]
    [VectorBundle Real E (TangentSpace I : M -> Type _)]
    (G : DifferentialGeometry.Geometry.Curvature.MetricConnectionFamily (I := I) (M := M) Real)
    (scalar ricciNormSq nablaRicNormSq gradScalarNormSq Q : Real -> M -> Real)
    (RicSec : Real ->
      Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        (n := (∞ : WithTop ℕ∞)) 2)
    (nablaRicSec : Real ->
      Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        (n := (∞ : WithTop ℕ∞)) 3)
    (duRicNorm : Real ->
      Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        (n := (∞ : WithTop ℕ∞)) 1)
    (epsilon : Real)
    (hsetup : PinchEvolutionOn (I := I) (D := D) G
      scalar ricciNormSq nablaRicNormSq gradScalarNormSq Q epsilon)
    (hscalar : forall (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D)
      x,
      0 < scalar (t : Real) x)
    (hgradScalarSq : forall (t :
      DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D) x,
      gradScalarNormSq (t : Real) x =
        (G.metric (t : Real)).inner x
          (DifferentialGeometry.Geometry.Curvature.gradientAt (I := I) G (t : Real)
            (scalar (t : Real)) x)
          (DifferentialGeometry.Geometry.Curvature.gradientAt (I := I) G (t : Real)
            (scalar (t : Real)) x))
    (htfDiff : forall (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D)
      x,
      MDifferentiableAt I 𝓘(Real, Real)
        (traceFreeRicciNormSq scalar ricciNormSq (t : Real)) x)
    (hscalarDiff : forall (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime
      D) x,
      MDifferentiableAt I 𝓘(Real, Real) (scalar (t : Real)) x)
    (basis : forall (_t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D)
      (x : M),
      Module.Basis Idx Real (TangentSpace I x))
    (gInv : forall (_t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D)
      (_x : M),
      Idx -> Idx -> Real)
    (hinv : forall (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D)
      (x : M),
      MetricInverseInBasis (I := I) (G.metric (t : Real)) x
        (basis t x) (gInv t x))
    (hnabla : forall (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D)
      (x : M),
      nablaRicNormSq (t : Real) x =
        normSq0S (I := I) (G.metric (t : Real)) x 3
          (nablaRicSec (t : Real) x))
    (hric : forall (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D)
      (x : M),
      ricciNormSq (t : Real) x =
        normSq0S (I := I) (G.metric (t : Real)) x 2
          (RicSec (t : Real) x))
    (hmc : forall (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D),
      DifferentialGeometry.Geometry.Connection.IsMetricCompatible
        (I := I) (G.connection (t : Real)) (G.metric (t : Real)))
    (hRicNabla : forall (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime
      D),
      TotalNabla0SRealizes (𝕜 := Real) (E := E) (H := H) (I := I)
        (M := M) 2 (G.connection (t : Real))
        (RicSec (t : Real)) (nablaRicSec (t : Real)))
    (hdu : forall (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D),
      DifferentialGeometry.Geometry.Operator.DuFieldRealizes (I := I)
        (fun y : M =>
          DifferentialGeometry.Geometry.Curvature.normSq02 (I := I) (G.metric (t : Real)) y
            (RicSec (t : Real) y))
        (duRicNorm (t : Real)))
    (hricNorm : forall (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D)
      y,
      ricciNormSq (t : Real) y =
        DifferentialGeometry.Geometry.Curvature.normSq02 (I := I) (G.metric (t : Real)) y
          (RicSec (t : Real) y))
    (hnormDiff : forall (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime
      D) x,
      MDifferentiableAt I 𝓘(Real, Real)
        (fun y : M =>
          DifferentialGeometry.Geometry.Curvature.normSq02 (I := I) (G.metric (t : Real)) y
            (RicSec (t : Real) y)) x) :
    forall (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D) (x : M),
      HasDerivWithinAt
        (fun s : Real =>
          quotField (M := M) (traceFreeRicciNormSq scalar ricciNormSq)
            scalar (1 : Real) (2 - epsilon) s x)
        (quotLap (I := I) G (traceFreeRicciNormSq scalar ricciNormSq)
            scalar (1 : Real) (2 - epsilon) (t : Real) x +
          pinchEvolutionRHS (I := I) G scalar ricciNormSq gradScalarNormSq
            (ricciGradCoupleSq (I := I)
              (fun s : Real => G.metric s) scalar
              (fun s y => RicSec s y) (fun s y => nablaRicSec s y))
            Q epsilon (t : Real) x)
        D.carrier
        (t : Real) := by
  refine pinch_quotient_evolution_of_mixed_term_identity (I := I) G scalar ricciNormSq
    nablaRicNormSq gradScalarNormSq Q
    (fun s y => RicSec s y) (fun s y => nablaRicSec s y)
    epsilon hsetup hscalar hgradScalarSq htfDiff hscalarDiff
    basis gInv hinv hnabla hric ?_
  intro t x
  exact ricciMixed_eq_tfGrad (I := I) G scalar ricciNormSq
    gradScalarNormSq (RicSec (t : Real)) (nablaRicSec (t : Real))
    (duRicNorm (t : Real)) (t : Real) x (basis t x) (gInv t x)
    (hinv t x) (hmc t) (hRicNabla t) (hdu t) (hricNorm t)
    (hnormDiff t x) (hscalarDiff t x) (hgradScalarSq t x)

end DifferentialGeometry.PDE.RicciFlow
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Preservation/Pinching/Reaction/Hamilton.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Preservation/Pinching/TraceFreeRicci/Evolution.lean ======
section

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow

open scoped Manifold ContDiff BigOperators
open DifferentialGeometry.Tensor0SBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I ∞ M] [IsManifold I 1 M]

omit [TopologicalSpace M] in
theorem trace_free_ricci_norm_sq_heat_equation_of_eigenvalue_reaction
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (scalar scalarLap ricciNormSq ricciNormLap
      nablaRicNormSq gradScalarNormSq ricciTraceCube reaction : Real -> M -> Real)
    (l1 l2 l3 : Real -> M -> Real)
    (hscalarHeat : ScalarEvolutionEquationOn
      (D := D) scalar scalarLap ricciNormSq)
    (hRicHeat : RicciNormHeatEquationOn
      (D := D) ricciNormSq ricciNormLap nablaRicNormSq reaction)
    (hscalar : ∀ t x,
      scalar t x =
        DifferentialGeometry.Geometry.Curvature.ricciEigenScalar3 (l1 t x) (l2 t x) (l3 t x))
    (hnorm : ∀ t x,
      ricciNormSq t x =
        DifferentialGeometry.Geometry.Curvature.ricciEigenNormSq3 (l1 t x) (l2 t x) (l3 t x))
    (hcube : ∀ t x,
      ricciTraceCube t x =
        DifferentialGeometry.Geometry.Curvature.ricciEigenTraceCube3 (l1 t x) (l2 t x) (l3 t x))
    (hreaction : ∀ t x,
      reaction t x = ricciReact3 (l1 t x) (l2 t x) (l3 t x)) :
    TraceFreeRicciNormSqHeatEquationOn
      (D := D)
      (traceFreeRicciNormSq scalar ricciNormSq)
      (traceFreeRicciNormSqLaplacian scalar scalarLap gradScalarNormSq ricciNormLap)
      nablaRicNormSq gradScalarNormSq scalar ricciNormSq
      (cubicQ scalar ricciNormSq ricciTraceCube) := by
  exact trace_free_ricci_norm_sq_heat_equation
    (D := D)
    scalar scalarLap ricciNormSq ricciNormLap
    nablaRicNormSq gradScalarNormSq
    (cubicQ scalar ricciNormSq ricciTraceCube) reaction
    hscalarHeat hRicHeat
    (trace_free_ricci_reaction_relation_of_eigenvalues
      scalar ricciNormSq ricciTraceCube reaction
      l1 l2 l3 hscalar hnorm hcube hreaction)

omit [TopologicalSpace M] in
theorem trace_free_ricci_norm_sq_heat_equation_of_diagonal_reaction
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (scalar scalarLap ricciNormSq ricciNormLap
      nablaRicNormSq gradScalarNormSq ricciTraceCube : Real -> M -> Real)
    (l1 l2 l3 : Real -> M -> Real)
    (hscalarHeat : ScalarEvolutionEquationOn
      (D := D) scalar scalarLap ricciNormSq)
    (hRicHeat : RicciNormHeatEquationOn
      (D := D) ricciNormSq ricciNormLap nablaRicNormSq
        (diagReact3 l1 l2 l3))
    (hscalar : ∀ t x,
      scalar t x =
        DifferentialGeometry.Geometry.Curvature.ricciEigenScalar3 (l1 t x) (l2 t x) (l3 t x))
    (hnorm : ∀ t x,
      ricciNormSq t x =
        DifferentialGeometry.Geometry.Curvature.ricciEigenNormSq3 (l1 t x) (l2 t x) (l3 t x))
    (hcube : ∀ t x,
      ricciTraceCube t x =
        DifferentialGeometry.Geometry.Curvature.ricciEigenTraceCube3 (l1 t x) (l2 t x) (l3 t x)) :
    TraceFreeRicciNormSqHeatEquationOn
      (D := D)
      (traceFreeRicciNormSq scalar ricciNormSq)
      (traceFreeRicciNormSqLaplacian scalar scalarLap gradScalarNormSq ricciNormLap)
      nablaRicNormSq gradScalarNormSq scalar ricciNormSq
      (cubicQ scalar ricciNormSq ricciTraceCube) := by
  exact trace_free_ricci_norm_sq_heat_equation
    (D := D)
    scalar scalarLap ricciNormSq ricciNormLap
    nablaRicNormSq gradScalarNormSq
    (cubicQ scalar ricciNormSq ricciTraceCube)
    (diagReact3 l1 l2 l3)
    hscalarHeat hRicHeat
    (trace_free_ricci_reaction_relation_of_diagonal_components
      (M := M)
      scalar ricciNormSq ricciTraceCube l1 l2 l3 hscalar hnorm hcube)

omit [Module.Finite ℝ E] in
theorem trace_free_ricci_norm_sq_heat_equation_of_frame_evolution
    [FiniteDimensional Real E]
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    [CompleteSpace E]
    {Idx : Type*} [Fintype Idx]
    (S : SolutionOn (I := I) (M := M) D)
    (Rm04 : Real -> DifferentialGeometry.Geometry.Curvature.Tensor04Section (I := I) (M := M))
    (gInv : Real -> DifferentialGeometry.Geometry.Curvature.InverseMetricComponents M Idx)
    (frame : Idx -> (x : M) -> TangentSpace I x)
    (roughLapRic : Real -> M -> Idx -> Idx -> Real)
    (ricciNormLap : Real -> M -> Real)
    (nablaRic : Real -> M -> Idx -> Idx -> Idx -> Real)
    (scalar scalarLap gradScalarNormSq Q : Real -> M -> Real)
    (hscalar : ScalarEvolutionEquationOn
      (D := D) scalar scalarLap
      (ricciNormSqInFrame (I := I) S gInv frame))
    (h_inv : InverseMetricEvolutionEquationInFrame (I := I) S gInv frame Set.univ)
    (h_ricci : RicciEvolutionEquationInFrame
      (I := I) S Rm04 gInv frame roughLapRic)
    (hInvSym : forall t x i j, gInv t x i j = gInv t x j i)
    (hRicSym : forall t x i j,
      ricciCompInFrame (I := I) S frame t x i j =
        ricciCompInFrame (I := I) S frame t x j i)
    (h_lap : DifferentialGeometry.Geometry.Curvature.RicciNormScalarLaplacianExpansionInFrame
      (I := I) (M := M) (Time := Real) ricciNormLap roughLapRic
      (ricciTwoTensorField (I := I) S) gInv frame nablaRic)
    (hRel : TraceFreeRicciReactionRelation
      scalar (ricciNormSqInFrame (I := I) S gInv frame)
      (traceFreeRicciNormSq scalar (ricciNormSqInFrame (I := I) S gInv frame))
      Q (ricciNormCurvatureReactionInFrame (I := I) S Rm04 gInv frame)) :
    TraceFreeRicciNormSqHeatEquationOn
      (D := D)
      (traceFreeRicciNormSq scalar (ricciNormSqInFrame (I := I) S gInv frame))
      (traceFreeRicciNormSqLaplacian scalar scalarLap gradScalarNormSq ricciNormLap)
      (nablaRicciNormSqInFrame (M := M) nablaRic gInv)
      gradScalarNormSq scalar
      (ricciNormSqInFrame (I := I) S gInv frame) Q := by
  exact trace_free_ricci_norm_sq_heat_equation
    (D := D)
    scalar scalarLap
    (ricciNormSqInFrame (I := I) S gInv frame)
    ricciNormLap
    (nablaRicciNormSqInFrame (M := M) nablaRic gInv)
    gradScalarNormSq Q
    (ricciNormCurvatureReactionInFrame (I := I) S Rm04 gInv frame)
    hscalar
    (ricciNormHeatEquationOn_of_solution_canonical_laplacian
      (I := I) S Rm04 gInv frame roughLapRic ricciNormLap nablaRic
      h_inv h_ricci hInvSym hRicSym h_lap)
    hRel

omit [Module.Finite ℝ E] in
theorem trace_free_ricci_norm_sq_heat_equation_of_frame_and_eigenbasis
    [FiniteDimensional Real E]
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    [CompleteSpace E]
    (S : SolutionOn (I := I) (M := M) D)
    (Rm04 : Real -> DifferentialGeometry.Geometry.Curvature.Tensor04Section (I := I) (M := M))
    (gInv : Real -> DifferentialGeometry.Geometry.Curvature.InverseMetricComponents M (Fin 3))
    (frame : Fin 3 -> (x : M) -> TangentSpace I x)
    (heatBasis eigBasis : (t : Real) -> (x : M) ->
      Module.Basis (Fin 3) Real (TangentSpace I x))
    (roughLapRic : Real -> M -> Fin 3 -> Fin 3 -> Real)
    (ricciNormLap : Real -> M -> Real)
    (nablaRic : Real -> M -> Fin 3 -> Fin 3 -> Fin 3 -> Real)
    (scalar scalarLap gradScalarNormSq ricciTraceCube : Real -> M -> Real)
    (l1 l2 l3 : Real -> M -> Real)
    (hscalarHeat : ScalarEvolutionEquationOn
      (D := D) scalar scalarLap
      (ricciNormSqInFrame (I := I) S gInv frame))
    (h_inv : InverseMetricEvolutionEquationInFrame (I := I) S gInv frame Set.univ)
    (h_ricci : RicciEvolutionEquationInFrame
      (I := I) S Rm04 gInv frame roughLapRic)
    (h_lap : DifferentialGeometry.Geometry.Curvature.RicciNormScalarLaplacianExpansionInFrame
      (I := I) (M := M) (Time := Real) ricciNormLap roughLapRic
      (ricciTwoTensorField (I := I) S) gInv frame nablaRic)
    (hheatBasis : ∀ (t : Real) (x : M) (i : Fin 3),
      heatBasis t x i = frame i x)
    (hheat : ∀ (t : Real) (x : M),
      DifferentialGeometry.Geometry.Curvature.OrthonormalBasisAt
        (I := I) (S.base.metric t) x (heatBasis t x))
    (heig : ∀ (t : Real) (x : M),
      DifferentialGeometry.Geometry.Curvature.OrthonormalBasisAt
        (I := I) (S.base.metric t) x (eigBasis t x))
    (htrace : ∀ (t : Real) (x : M),
      DifferentialGeometry.Geometry.Curvature.RiemannFromRicci3DTraceDataAt
        (I := I) (S.base.metric t) (-(S.ricciAt t x))
        (-(scalar t x)) (Rm04 t x) (eigBasis t x))
    (hdiag : ∀ (t : Real) (x : M),
      DifferentialGeometry.Geometry.Curvature.RicciDiagAt (I := I) (S.ricciAt t x)
        (scalar t x) (l1 t x) (l2 t x) (l3 t x) (eigBasis t x))
    (hcube : ∀ t x,
      ricciTraceCube t x =
        DifferentialGeometry.Geometry.Curvature.ricciEigenTraceCube3 (l1 t x) (l2 t x) (l3 t x))
    (hInv : ∀ (t : Real) (x : M) (i j : Fin 3),
      gInv t x i j = DifferentialGeometry.Geometry.Curvature.delta3 i j)
    (hRicSym : ∀ t x i j,
      ricciCompInFrame (I := I) S frame t x i j =
        ricciCompInFrame (I := I) S frame t x j i) :
    TraceFreeRicciNormSqHeatEquationOn
      (D := D)
      (traceFreeRicciNormSq scalar (ricciNormSqInFrame (I := I) S gInv frame))
      (traceFreeRicciNormSqLaplacian scalar scalarLap gradScalarNormSq ricciNormLap)
      (nablaRicciNormSqInFrame (M := M) nablaRic gInv)
      gradScalarNormSq scalar
      (ricciNormSqInFrame (I := I) S gInv frame)
      (cubicQ scalar (ricciNormSqInFrame (I := I) S gInv frame)
        ricciTraceCube) := by
  classical
  have hInvSym : ∀ t x i j, gInv t x i j = gInv t x j i := by
    intro t x i j
    rw [hInv t x i j, hInv t x j i]
    fin_cases i <;> fin_cases j <;> simp [DifferentialGeometry.Geometry.Curvature.delta3]
  have hRel :=
    trace_free_ricci_reaction_relation_of_frame_basis (I := I) S Rm04 gInv frame heatBasis eigBasis
      scalar ricciTraceCube l1 l2 l3 hheatBasis hheat heig htrace hdiag hcube hInv
  exact trace_free_ricci_norm_sq_heat_equation_of_frame_evolution
    (I := I) S Rm04 gInv frame roughLapRic ricciNormLap nablaRic
    scalar scalarLap gradScalarNormSq
    (cubicQ scalar (ricciNormSqInFrame (I := I) S gInv frame)
      ricciTraceCube)
    hscalarHeat h_inv h_ricci hInvSym hRicSym h_lap hRel

omit [Module.Finite ℝ E] in
theorem trace_free_ricci_norm_sq_heat_equation_of_first_trace_and_eigenbasis
    [FiniteDimensional Real E]
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    [CompleteSpace E]
    (S : SolutionOn (I := I) (M := M) D)
    (Rm04 : Real -> DifferentialGeometry.Geometry.Curvature.Tensor04Section (I := I) (M := M))
    (gInv : Real -> DifferentialGeometry.Geometry.Curvature.InverseMetricComponents M (Fin 3))
    (frame : Fin 3 -> (x : M) -> TangentSpace I x)
    (heatBasis eigBasis : (t : Real) -> (x : M) ->
      Module.Basis (Fin 3) Real (TangentSpace I x))
    (roughLapRic : Real -> M -> Fin 3 -> Fin 3 -> Real)
    (ricciNormLap : Real -> M -> Real)
    (nablaRic : Real -> M -> Fin 3 -> Fin 3 -> Fin 3 -> Real)
    (scalar scalarLap gradScalarNormSq ricciTraceCube : Real -> M -> Real)
    (l1 l2 l3 : Real -> M -> Real)
    (hscalarHeat : ScalarEvolutionEquationOn
      (D := D) scalar scalarLap
      (ricciNormSqInFrame (I := I) S gInv frame))
    (h_inv : InverseMetricEvolutionEquationInFrame (I := I) S gInv frame Set.univ)
    (h_ricci : RicciEvolutionEquationInFrame
      (I := I) S Rm04 gInv frame roughLapRic)
    (h_lap : DifferentialGeometry.Geometry.Curvature.RicciNormScalarLaplacianExpansionInFrame
      (I := I) (M := M) (Time := Real) ricciNormLap roughLapRic
      (ricciTwoTensorField (I := I) S) gInv frame nablaRic)
    (hheatBasis : ∀ (t : Real) (x : M) (i : Fin 3),
      heatBasis t x i = frame i x)
    (hheat : ∀ (t : Real) (x : M),
      DifferentialGeometry.Geometry.Curvature.OrthonormalBasisAt
        (I := I) (S.base.metric t) x (heatBasis t x))
    (heig : ∀ (t : Real) (x : M),
      DifferentialGeometry.Geometry.Curvature.OrthonormalBasisAt
        (I := I) (S.base.metric t) x (eigBasis t x))
    (hcurv : ∀ (t : Real) (x : M),
      DifferentialGeometry.Geometry.Curvature.AlgebraicCurvatureSymmetries3
        (DifferentialGeometry.Geometry.Curvature.standardRmCompAt (I := I) (eigBasis t x)
          (Rm04 t x)))
    (hRicFirst : ∀ (t : Real) (x : M),
      DifferentialGeometry.Geometry.Curvature.RicciRealizesRm04FirstTraceAt (I := I)
        (S.ricciAt t x)
        (Rm04 t x) DifferentialGeometry.Geometry.Curvature.delta3 (eigBasis t x))
    (hScalarTrace : ∀ (t : Real) (x : M),
      DifferentialGeometry.Geometry.Curvature.ScalarRealizesRicciTraceAt (I := I) (scalar t x)
        (S.ricciAt t x) DifferentialGeometry.Geometry.Curvature.delta3 (eigBasis t x))
    (hdiag : ∀ (t : Real) (x : M),
      DifferentialGeometry.Geometry.Curvature.RicciDiagAt (I := I) (S.ricciAt t x)
        (scalar t x) (l1 t x) (l2 t x) (l3 t x) (eigBasis t x))
    (hcube : ∀ t x,
      ricciTraceCube t x =
        DifferentialGeometry.Geometry.Curvature.ricciEigenTraceCube3 (l1 t x) (l2 t x) (l3 t x))
    (hInv : ∀ (t : Real) (x : M) (i j : Fin 3),
      gInv t x i j = DifferentialGeometry.Geometry.Curvature.delta3 i j)
    (hRicSym : ∀ t x i j,
      ricciCompInFrame (I := I) S frame t x i j =
        ricciCompInFrame (I := I) S frame t x j i) :
    TraceFreeRicciNormSqHeatEquationOn
      (D := D)
      (traceFreeRicciNormSq scalar (ricciNormSqInFrame (I := I) S gInv frame))
      (traceFreeRicciNormSqLaplacian scalar scalarLap gradScalarNormSq ricciNormLap)
      (nablaRicciNormSqInFrame (M := M) nablaRic gInv)
      gradScalarNormSq scalar
      (ricciNormSqInFrame (I := I) S gInv frame)
      (cubicQ scalar (ricciNormSqInFrame (I := I) S gInv frame)
        ricciTraceCube) := by
  refine trace_free_ricci_norm_sq_heat_equation_of_frame_and_eigenbasis (I := I) S Rm04 gInv frame heatBasis eigBasis
    roughLapRic ricciNormLap nablaRic scalar scalarLap gradScalarNormSq
    ricciTraceCube l1 l2 l3 hscalarHeat h_inv h_ricci h_lap hheatBasis hheat heig
    ?_ hdiag hcube hInv hRicSym
  intro t x
  exact DifferentialGeometry.Geometry.Curvature.traceDataOfFirst (I := I) (M := M) (heig t x)
    (hcurv t x) (hRicFirst t x) (hScalarTrace t x)

omit [Module.Finite ℝ E] in
theorem exists_eigenbasis_and_cubic_trace_with_trace_free_ricci_norm_sq_heat_equation
    [FiniteDimensional Real E]
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    [CompleteSpace E]
    (S : SolutionOn (I := I) (M := M) D)
    (Rm04 : Real -> DifferentialGeometry.Geometry.Curvature.Tensor04Section (I := I) (M := M))
    (gInv : Real -> DifferentialGeometry.Geometry.Curvature.InverseMetricComponents M (Fin 3))
    (frame : Fin 3 -> (x : M) -> TangentSpace I x)
    (heatBasis : (t : Real) -> (x : M) ->
      Module.Basis (Fin 3) Real (TangentSpace I x))
    (roughLapRic : Real -> M -> Fin 3 -> Fin 3 -> Real)
    (ricciNormLap : Real -> M -> Real)
    (nablaRic : Real -> M -> Fin 3 -> Fin 3 -> Fin 3 -> Real)
    (scalar scalarLap gradScalarNormSq : Real -> M -> Real)
    (hscalarHeat : ScalarEvolutionEquationOn
      (D := D) scalar scalarLap
      (ricciNormSqInFrame (I := I) S gInv frame))
    (h_inv : InverseMetricEvolutionEquationInFrame (I := I) S gInv frame Set.univ)
    (h_ricci : RicciEvolutionEquationInFrame
      (I := I) S Rm04 gInv frame roughLapRic)
    (h_lap : DifferentialGeometry.Geometry.Curvature.RicciNormScalarLaplacianExpansionInFrame
      (I := I) (M := M) (Time := Real) ricciNormLap roughLapRic
      (ricciTwoTensorField (I := I) S) gInv frame nablaRic)
    (hheatBasis : ∀ (t : Real) (x : M) (i : Fin 3),
      heatBasis t x i = frame i x)
    (hheat : ∀ (t : Real) (x : M),
      DifferentialGeometry.Geometry.Curvature.OrthonormalBasisAt
        (I := I) (S.base.metric t) x (heatBasis t x))
    (hdim : ∀ (_t : Real) (x : M),
      Module.finrank Real (TangentSpace I x) = 3)
    (hRicSymAt : ∀ (t : Real) (x : M),
      DifferentialGeometry.Geometry.Curvature.RicciSymAt (I := I) (S.ricciAt t x))
    (hcurv : ∀ (t : Real) (x : M)
      (basis : Module.Basis (Fin 3) Real (TangentSpace I x)),
      DifferentialGeometry.Geometry.Curvature.OrthonormalBasisAt (I := I) (S.base.metric t) x basis
        ->
        DifferentialGeometry.Geometry.Curvature.AlgebraicCurvatureSymmetries3
          (DifferentialGeometry.Geometry.Curvature.standardRmCompAt (I := I) basis (Rm04 t x)))
    (hRicFirst : ∀ (t : Real) (x : M)
      (basis : Module.Basis (Fin 3) Real (TangentSpace I x)),
      DifferentialGeometry.Geometry.Curvature.OrthonormalBasisAt (I := I) (S.base.metric t) x basis
        ->
        DifferentialGeometry.Geometry.Curvature.RicciRealizesRm04FirstTraceAt (I := I)
          (S.ricciAt t x)
          (Rm04 t x) DifferentialGeometry.Geometry.Curvature.delta3 basis)
    (hScalarTrace : ∀ (t : Real) (x : M)
      (basis : Module.Basis (Fin 3) Real (TangentSpace I x)),
      DifferentialGeometry.Geometry.Curvature.OrthonormalBasisAt (I := I) (S.base.metric t) x basis
        ->
        DifferentialGeometry.Geometry.Curvature.ScalarRealizesRicciTraceAt (I := I) (scalar t x)
          (S.ricciAt t x) DifferentialGeometry.Geometry.Curvature.delta3 basis)
    (hInv : ∀ (t : Real) (x : M) (i j : Fin 3),
      gInv t x i j = DifferentialGeometry.Geometry.Curvature.delta3 i j)
    (hRicSym : ∀ t x i j,
      ricciCompInFrame (I := I) S frame t x i j =
        ricciCompInFrame (I := I) S frame t x j i) :
    ∃ (eigBasis : (t : Real) -> (x : M) ->
        Module.Basis (Fin 3) Real (TangentSpace I x))
      (l1 l2 l3 ricciTraceCube : Real -> M -> Real),
      (∀ t x,
        DifferentialGeometry.Geometry.Curvature.OrthonormalBasisAt
          (I := I) (S.base.metric t) x (eigBasis t x)) ∧
      (∀ t x,
        DifferentialGeometry.Geometry.Curvature.RicciDiagAt (I := I) (S.ricciAt t x)
          (scalar t x) (l1 t x) (l2 t x) (l3 t x) (eigBasis t x)) ∧
      (∀ t x,
        ricciTraceCube t x =
          DifferentialGeometry.Geometry.Curvature.ricciEigenTraceCube3 (l1 t x) (l2 t x) (l3 t x))
            ∧
      TraceFreeRicciNormSqHeatEquationOn
        (D := D)
        (traceFreeRicciNormSq scalar (ricciNormSqInFrame (I := I) S gInv frame))
        (traceFreeRicciNormSqLaplacian scalar scalarLap gradScalarNormSq ricciNormLap)
        (nablaRicciNormSqInFrame (M := M) nablaRic gInv)
        gradScalarNormSq scalar
        (ricciNormSqInFrame (I := I) S gInv frame)
        (cubicQ scalar (ricciNormSqInFrame (I := I) S gInv frame)
          ricciTraceCube) := by
  classical
  have heigExists : ∀ t x,
      ∃ basis : Module.Basis (Fin 3) Real (TangentSpace I x),
        ∃ l1 l2 l3 : Real,
          DifferentialGeometry.Geometry.Curvature.OrthonormalBasisAt
            (I := I) (S.base.metric t) x basis ∧
          DifferentialGeometry.Geometry.Curvature.RicciDiagAt (I := I) (S.ricciAt t x)
            (DifferentialGeometry.Geometry.Curvature.ricciEigenScalar3 l1 l2 l3) l1 l2 l3
              basis := by
    intro t x
    exact DifferentialGeometry.Geometry.Curvature.ricciEigen3 (I := I) (S.base.metric t)
      (S.ricciAt t x) (hdim t x) (hRicSymAt t x)
  choose eigBasis l1 l2 l3 heig using heigExists
  let cube : Real -> M -> Real := fun t x =>
    ricciCubeInvAt (I := I) (S.base.metric t) (S.ricciAt t x)
  have heigOn : ∀ t x,
      DifferentialGeometry.Geometry.Curvature.OrthonormalBasisAt
        (I := I) (S.base.metric t) x (eigBasis t x) := by
    intro t x
    exact (heig t x).1
  have hdiag0 : ∀ t x,
      DifferentialGeometry.Geometry.Curvature.RicciDiagAt (I := I) (S.ricciAt t x)
        (DifferentialGeometry.Geometry.Curvature.ricciEigenScalar3 (l1 t x) (l2 t x) (l3 t x))
        (l1 t x) (l2 t x) (l3 t x) (eigBasis t x) := by
    intro t x
    exact (heig t x).2
  have hdiag : ∀ t x,
      DifferentialGeometry.Geometry.Curvature.RicciDiagAt (I := I) (S.ricciAt t x)
        (scalar t x) (l1 t x) (l2 t x) (l3 t x) (eigBasis t x) := by
    intro t x
    rcases hdiag0 t x with ⟨hscalar0, hric⟩
    have hscalar :
        scalar t x =
          DifferentialGeometry.Geometry.Curvature.ricciEigenScalar3 (l1 t x) (l2 t x) (l3 t x) :=
      scalar_eq_diag (I := I) (hScalarTrace t x (eigBasis t x) (heigOn t x))
        (hdiag0 t x)
    exact ⟨hscalar, hric⟩
  have hcube : ∀ t x,
      cube t x =
        DifferentialGeometry.Geometry.Curvature.ricciEigenTraceCube3 (l1 t x) (l2 t x)
          (l3 t x) := by
    intro t x
    exact ricciCubeInv_diag (I := I) (S.base.metric t)
      (heigOn t x) (hdiag0 t x)
  refine ⟨eigBasis, l1, l2, l3, cube, heigOn, hdiag, hcube, ?_⟩
  exact trace_free_ricci_norm_sq_heat_equation_of_first_trace_and_eigenbasis (I := I) S Rm04 gInv frame heatBasis eigBasis
    roughLapRic ricciNormLap nablaRic scalar scalarLap gradScalarNormSq
    cube l1 l2 l3 hscalarHeat h_inv h_ricci h_lap hheatBasis hheat heigOn
    (fun t x => hcurv t x (eigBasis t x) (heigOn t x))
    (fun t x => hRicFirst t x (eigBasis t x) (heigOn t x))
    (fun t x => hScalarTrace t x (eigBasis t x) (heigOn t x))
    hdiag hcube hInv hRicSym

omit [Module.Finite ℝ E] in
theorem exists_eigenbasis_with_trace_free_ricci_norm_sq_heat_equation_of_frame_evolution
    [FiniteDimensional Real E]
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    [CompleteSpace E]
    (S : SolutionOn (I := I) (M := M) D)
    (Rm04 : Real -> DifferentialGeometry.Geometry.Curvature.Tensor04Section (I := I) (M := M))
    (gInv : Real -> DifferentialGeometry.Geometry.Curvature.InverseMetricComponents M (Fin 3))
    (frame : Fin 3 -> (x : M) -> TangentSpace I x)
    (heatBasis : (t : Real) -> (x : M) ->
      Module.Basis (Fin 3) Real (TangentSpace I x))
    (roughLapRic : Real -> M -> Fin 3 -> Fin 3 -> Real)
    (ricciNormLap : Real -> M -> Real)
    (nablaRic : Real -> M -> Fin 3 -> Fin 3 -> Fin 3 -> Real)
    (scalar scalarLap gradScalarNormSq : Real -> M -> Real)
    (hscalarHeat : ScalarEvolutionEquationOn
      (D := D) scalar scalarLap
      (ricciNormSqInFrame (I := I) S gInv frame))
    (h_inv : InverseMetricEvolutionEquationInFrame (I := I) S gInv frame Set.univ)
    (h_ricci : RicciEvolutionEquationInFrame
      (I := I) S Rm04 gInv frame roughLapRic)
    (h_lap : DifferentialGeometry.Geometry.Curvature.RicciNormScalarLaplacianExpansionInFrame
      (I := I) (M := M) (Time := Real) ricciNormLap roughLapRic
      (ricciTwoTensorField (I := I) S) gInv frame nablaRic)
    (hheatBasis : ∀ (t : Real) (x : M) (i : Fin 3),
      heatBasis t x i = frame i x)
    (hheat : ∀ (t : Real) (x : M),
      DifferentialGeometry.Geometry.Curvature.OrthonormalBasisAt
        (I := I) (S.base.metric t) x (heatBasis t x))
    (hdim : ∀ (_t : Real) (x : M),
      Module.finrank Real (TangentSpace I x) = 3)
    (hRicSymAt : ∀ (t : Real) (x : M),
      DifferentialGeometry.Geometry.Curvature.RicciSymAt (I := I) (S.ricciAt t x))
    (hcurv : ∀ (t : Real) (x : M)
      (basis : Module.Basis (Fin 3) Real (TangentSpace I x)),
      DifferentialGeometry.Geometry.Curvature.OrthonormalBasisAt (I := I) (S.base.metric t) x basis
        ->
        DifferentialGeometry.Geometry.Curvature.AlgebraicCurvatureSymmetries3
          (DifferentialGeometry.Geometry.Curvature.standardRmCompAt (I := I) basis (Rm04 t x)))
    (hRicFirst : ∀ (t : Real) (x : M)
      (basis : Module.Basis (Fin 3) Real (TangentSpace I x)),
      DifferentialGeometry.Geometry.Curvature.OrthonormalBasisAt (I := I) (S.base.metric t) x basis
        ->
        DifferentialGeometry.Geometry.Curvature.RicciRealizesRm04FirstTraceAt (I := I)
          (S.ricciAt t x)
          (Rm04 t x) DifferentialGeometry.Geometry.Curvature.delta3 basis)
    (hScalarTrace : ∀ (t : Real) (x : M)
      (basis : Module.Basis (Fin 3) Real (TangentSpace I x)),
      DifferentialGeometry.Geometry.Curvature.OrthonormalBasisAt (I := I) (S.base.metric t) x basis
        ->
        DifferentialGeometry.Geometry.Curvature.ScalarRealizesRicciTraceAt (I := I) (scalar t x)
          (S.ricciAt t x) DifferentialGeometry.Geometry.Curvature.delta3 basis)
    (hInv : ∀ (t : Real) (x : M) (i j : Fin 3),
      gInv t x i j = DifferentialGeometry.Geometry.Curvature.delta3 i j)
    (hRicSym : ∀ t x i j,
      ricciCompInFrame (I := I) S frame t x i j =
        ricciCompInFrame (I := I) S frame t x j i) :
    ∃ (eigBasis : (t : Real) -> (x : M) ->
        Module.Basis (Fin 3) Real (TangentSpace I x))
      (l1 l2 l3 : Real -> M -> Real),
      (∀ t x,
        DifferentialGeometry.Geometry.Curvature.OrthonormalBasisAt
          (I := I) (S.base.metric t) x (eigBasis t x)) ∧
      (∀ t x,
        DifferentialGeometry.Geometry.Curvature.RicciDiagAt (I := I) (S.ricciAt t x)
          (scalar t x) (l1 t x) (l2 t x) (l3 t x) (eigBasis t x)) ∧
      TraceFreeRicciNormSqHeatEquationOn
        (D := D)
        (traceFreeRicciNormSq scalar (ricciNormSqInFrame (I := I) S gInv frame))
        (traceFreeRicciNormSqLaplacian scalar scalarLap gradScalarNormSq ricciNormLap)
        (nablaRicciNormSqInFrame (M := M) nablaRic gInv)
        gradScalarNormSq scalar
        (ricciNormSqInFrame (I := I) S gInv frame)
        (cubicQ scalar (ricciNormSqInFrame (I := I) S gInv frame)
          (ricciCube (I := I) S)) := by
  classical
  rcases exists_eigenbasis_and_cubic_trace_with_trace_free_ricci_norm_sq_heat_equation (I := I) S Rm04 gInv frame heatBasis roughLapRic
      ricciNormLap nablaRic scalar scalarLap gradScalarNormSq hscalarHeat h_inv
      h_ricci h_lap hheatBasis hheat hdim hRicSymAt hcurv hRicFirst
      hScalarTrace hInv hRicSym with
    ⟨eigBasis, l1, l2, l3, cube, heig, hdiag, hcube, hheatEq⟩
  have hcubeEq : cube = ricciCube (I := I) S := by
    funext t x
    calc
      cube t x =
          DifferentialGeometry.Geometry.Curvature.ricciEigenTraceCube3 (l1 t x) (l2 t x)
            (l3 t x) :=
            hcube t x
      _ = ricciCube (I := I) S t x := by
            simpa [ricciCube] using
              (ricciCubeInv_diag (I := I) (S.base.metric t)
                (heig t x) (hdiag t x)).symm
  refine ⟨eigBasis, l1, l2, l3, heig, hdiag, ?_⟩
  simpa [hcubeEq] using hheatEq

omit [Module.Finite ℝ E] in
theorem exists_eigenbasis_with_trace_free_ricci_norm_sq_heat_equation_of_reaction_equation
    [FiniteDimensional Real E]
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    [CompleteSpace E]
    (S : SolutionOn (I := I) (M := M) D)
    (Rm04 : Real -> DifferentialGeometry.Geometry.Curvature.Tensor04Section (I := I) (M := M))
    (gInv : Real -> DifferentialGeometry.Geometry.Curvature.InverseMetricComponents M (Fin 3))
    (frame : Fin 3 -> (x : M) -> TangentSpace I x)
    (heatBasis : (t : Real) -> (x : M) ->
      Module.Basis (Fin 3) Real (TangentSpace I x))
    (ricciNormLap : Real -> M -> Real)
    (nablaRic : Real -> M -> Fin 3 -> Fin 3 -> Fin 3 -> Real)
    (scalar scalarLap gradScalarNormSq : Real -> M -> Real)
    (hscalarHeat : ScalarEvolutionEquationOn
      (D := D) scalar scalarLap
      (ricciNormSqInFrame (I := I) S gInv frame))
    (hRicHeat : RicciNormHeatEquationOn
      (D := D)
      (ricciNormSqInFrame (I := I) S gInv frame)
      ricciNormLap
      (nablaRicciNormSqInFrame (M := M) nablaRic gInv)
      (ricciNormCurvatureReactionInFrame (I := I) S Rm04 gInv frame))
    (hheatBasis : ∀ (t : Real) (x : M) (i : Fin 3),
      heatBasis t x i = frame i x)
    (hheat : ∀ (t : Real) (x : M),
      DifferentialGeometry.Geometry.Curvature.OrthonormalBasisAt
        (I := I) (S.base.metric t) x (heatBasis t x))
    (hdim : ∀ (_t : Real) (x : M),
      Module.finrank Real (TangentSpace I x) = 3)
    (hRicSymAt : ∀ (t : Real) (x : M),
      DifferentialGeometry.Geometry.Curvature.RicciSymAt (I := I) (S.ricciAt t x))
    (hcurv : ∀ (t : Real) (x : M)
      (basis : Module.Basis (Fin 3) Real (TangentSpace I x)),
      DifferentialGeometry.Geometry.Curvature.OrthonormalBasisAt (I := I) (S.base.metric t) x basis
        ->
        DifferentialGeometry.Geometry.Curvature.AlgebraicCurvatureSymmetries3
          (DifferentialGeometry.Geometry.Curvature.standardRmCompAt (I := I) basis (Rm04 t x)))
    (hRicFirst : ∀ (t : Real) (x : M)
      (basis : Module.Basis (Fin 3) Real (TangentSpace I x)),
      DifferentialGeometry.Geometry.Curvature.OrthonormalBasisAt (I := I) (S.base.metric t) x basis
        ->
        DifferentialGeometry.Geometry.Curvature.RicciRealizesRm04FirstTraceAt (I := I)
          (S.ricciAt t x)
          (Rm04 t x) DifferentialGeometry.Geometry.Curvature.delta3 basis)
    (hScalarTrace : ∀ (t : Real) (x : M)
      (basis : Module.Basis (Fin 3) Real (TangentSpace I x)),
      DifferentialGeometry.Geometry.Curvature.OrthonormalBasisAt (I := I) (S.base.metric t) x basis
        ->
        DifferentialGeometry.Geometry.Curvature.ScalarRealizesRicciTraceAt (I := I) (scalar t x)
          (S.ricciAt t x) DifferentialGeometry.Geometry.Curvature.delta3 basis)
    (hInv : ∀ (t : Real) (x : M) (i j : Fin 3),
      gInv t x i j = DifferentialGeometry.Geometry.Curvature.delta3 i j) :
    ∃ (eigBasis : (t : Real) -> (x : M) ->
        Module.Basis (Fin 3) Real (TangentSpace I x))
      (l1 l2 l3 : Real -> M -> Real),
      (∀ t x,
        DifferentialGeometry.Geometry.Curvature.OrthonormalBasisAt
          (I := I) (S.base.metric t) x (eigBasis t x)) ∧
      (∀ t x,
        DifferentialGeometry.Geometry.Curvature.RicciDiagAt (I := I) (S.ricciAt t x)
          (scalar t x) (l1 t x) (l2 t x) (l3 t x) (eigBasis t x)) ∧
      TraceFreeRicciNormSqHeatEquationOn
        (D := D)
        (traceFreeRicciNormSq scalar (ricciNormSqInFrame (I := I) S gInv frame))
        (traceFreeRicciNormSqLaplacian scalar scalarLap gradScalarNormSq ricciNormLap)
        (nablaRicciNormSqInFrame (M := M) nablaRic gInv)
        gradScalarNormSq scalar
        (ricciNormSqInFrame (I := I) S gInv frame)
        (cubicQ scalar (ricciNormSqInFrame (I := I) S gInv frame)
          (ricciCube (I := I) S)) := by
  classical
  have heigExists : ∀ t x,
      ∃ basis : Module.Basis (Fin 3) Real (TangentSpace I x),
        ∃ l1 l2 l3 : Real,
          DifferentialGeometry.Geometry.Curvature.OrthonormalBasisAt
            (I := I) (S.base.metric t) x basis ∧
          DifferentialGeometry.Geometry.Curvature.RicciDiagAt (I := I) (S.ricciAt t x)
            (DifferentialGeometry.Geometry.Curvature.ricciEigenScalar3 l1 l2 l3) l1 l2 l3
              basis := by
    intro t x
    exact DifferentialGeometry.Geometry.Curvature.ricciEigen3 (I := I) (S.base.metric t)
      (S.ricciAt t x) (hdim t x) (hRicSymAt t x)
  choose eigBasis l1 l2 l3 heig using heigExists
  have heigOn : ∀ t x,
      DifferentialGeometry.Geometry.Curvature.OrthonormalBasisAt
        (I := I) (S.base.metric t) x (eigBasis t x) := by
    intro t x
    exact (heig t x).1
  have hdiag0 : ∀ t x,
      DifferentialGeometry.Geometry.Curvature.RicciDiagAt (I := I) (S.ricciAt t x)
        (DifferentialGeometry.Geometry.Curvature.ricciEigenScalar3 (l1 t x) (l2 t x) (l3 t x))
        (l1 t x) (l2 t x) (l3 t x) (eigBasis t x) := by
    intro t x
    exact (heig t x).2
  have hdiag : ∀ t x,
      DifferentialGeometry.Geometry.Curvature.RicciDiagAt (I := I) (S.ricciAt t x)
        (scalar t x) (l1 t x) (l2 t x) (l3 t x) (eigBasis t x) := by
    intro t x
    rcases hdiag0 t x with ⟨_hscalar0, hric⟩
    have hscalar :
        scalar t x =
          DifferentialGeometry.Geometry.Curvature.ricciEigenScalar3 (l1 t x) (l2 t x) (l3 t x) :=
      scalar_eq_diag (I := I) (hScalarTrace t x (eigBasis t x) (heigOn t x))
        (hdiag0 t x)
    exact ⟨hscalar, hric⟩
  have hcube : ∀ t x,
      ricciCube (I := I) S t x =
        DifferentialGeometry.Geometry.Curvature.ricciEigenTraceCube3 (l1 t x) (l2 t x)
          (l3 t x) := by
    intro t x
    exact ricciCubeInv_diag (I := I) (S.base.metric t)
      (heigOn t x) (hdiag0 t x)
  have hRel :
      TraceFreeRicciReactionRelation
        scalar
        (ricciNormSqInFrame (I := I) S gInv frame)
        (traceFreeRicciNormSq scalar (ricciNormSqInFrame (I := I) S gInv frame))
        (cubicQ scalar (ricciNormSqInFrame (I := I) S gInv frame)
          (ricciCube (I := I) S))
        (ricciNormCurvatureReactionInFrame (I := I) S Rm04 gInv frame) :=
    trace_free_ricci_reaction_relation_of_first_trace (I := I) S Rm04 gInv frame heatBasis eigBasis
      scalar (ricciCube (I := I) S) l1 l2 l3 hheatBasis hheat heigOn
      (fun t x => hcurv t x (eigBasis t x) (heigOn t x))
      (fun t x => hRicFirst t x (eigBasis t x) (heigOn t x))
      (fun t x => hScalarTrace t x (eigBasis t x) (heigOn t x))
      hdiag hcube hInv
  refine ⟨eigBasis, l1, l2, l3, heigOn, hdiag, ?_⟩
  exact trace_free_ricci_norm_sq_heat_equation
    (D := D)
    scalar scalarLap
    (ricciNormSqInFrame (I := I) S gInv frame)
    ricciNormLap
    (nablaRicciNormSqInFrame (M := M) nablaRic gInv)
    gradScalarNormSq
    (cubicQ scalar (ricciNormSqInFrame (I := I) S gInv frame)
      (ricciCube (I := I) S))
    (ricciNormCurvatureReactionInFrame (I := I) S Rm04 gInv frame)
    hscalarHeat hRicHeat hRel

omit [Module.Finite ℝ E] in
theorem exists_eigenbasis_with_trace_free_ricci_norm_sq_heat_equation_of_scalar_trace
    [FiniteDimensional Real E]
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    [CompleteSpace E]
    (S : SolutionOn (I := I) (M := M) D)
    (Rm04 : Real -> DifferentialGeometry.Geometry.Curvature.Tensor04Section (I := I) (M := M))
    (gInv : Real -> DifferentialGeometry.Geometry.Curvature.InverseMetricComponents M (Fin 3))
    (frame : Fin 3 -> (x : M) -> TangentSpace I x)
    (heatBasis : (t : Real) -> (x : M) ->
      Module.Basis (Fin 3) Real (TangentSpace I x))
    (roughLapRic : Real -> M -> Fin 3 -> Fin 3 -> Real)
    (ricciNormLap : Real -> M -> Real)
    (nablaRic : Real -> M -> Fin 3 -> Fin 3 -> Fin 3 -> Real)
    (scalarLap gradScalarNormSq : Real -> M -> Real)
    (hscalarHeat : ScalarEvolutionEquationOn
      (D := D) S.scalar scalarLap
      (ricciNormSqInFrame (I := I) S gInv frame))
    (h_inv : InverseMetricEvolutionEquationInFrame (I := I) S gInv frame Set.univ)
    (h_ricci : RicciEvolutionEquationInFrame
      (I := I) S Rm04 gInv frame roughLapRic)
    (h_lap : DifferentialGeometry.Geometry.Curvature.RicciNormScalarLaplacianExpansionInFrame
      (I := I) (M := M) (Time := Real) ricciNormLap roughLapRic
      (ricciTwoTensorField (I := I) S) gInv frame nablaRic)
    (hheatBasis : ∀ (t : Real) (x : M) (i : Fin 3),
      heatBasis t x i = frame i x)
    (hheat : ∀ (t : Real) (x : M),
      DifferentialGeometry.Geometry.Curvature.OrthonormalBasisAt
        (I := I) (S.base.metric t) x (heatBasis t x))
    (hdim : ∀ (_t : Real) (x : M),
      Module.finrank Real (TangentSpace I x) = 3)
    (hRicSymAt : ∀ (t : Real) (x : M),
      DifferentialGeometry.Geometry.Curvature.RicciSymAt (I := I) (S.ricciAt t x))
    (hcurv : ∀ (t : Real) (x : M)
      (basis : Module.Basis (Fin 3) Real (TangentSpace I x)),
      DifferentialGeometry.Geometry.Curvature.OrthonormalBasisAt (I := I) (S.base.metric t) x basis
        ->
        DifferentialGeometry.Geometry.Curvature.AlgebraicCurvatureSymmetries3
          (DifferentialGeometry.Geometry.Curvature.standardRmCompAt (I := I) basis (Rm04 t x)))
    (hRicFirst : ∀ (t : Real) (x : M)
      (basis : Module.Basis (Fin 3) Real (TangentSpace I x)),
      DifferentialGeometry.Geometry.Curvature.OrthonormalBasisAt (I := I) (S.base.metric t) x basis
        ->
        DifferentialGeometry.Geometry.Curvature.RicciRealizesRm04FirstTraceAt (I := I)
          (S.ricciAt t x)
          (Rm04 t x) DifferentialGeometry.Geometry.Curvature.delta3 basis)
    (hInv : ∀ (t : Real) (x : M) (i j : Fin 3),
      gInv t x i j = DifferentialGeometry.Geometry.Curvature.delta3 i j)
    (hRicSym : ∀ t x i j,
      ricciCompInFrame (I := I) S frame t x i j =
        ricciCompInFrame (I := I) S frame t x j i) :
    ∃ (eigBasis : (t : Real) -> (x : M) ->
        Module.Basis (Fin 3) Real (TangentSpace I x))
      (l1 l2 l3 : Real -> M -> Real),
      (∀ t x,
        DifferentialGeometry.Geometry.Curvature.OrthonormalBasisAt
          (I := I) (S.base.metric t) x (eigBasis t x)) ∧
      (∀ t x,
        DifferentialGeometry.Geometry.Curvature.RicciDiagAt (I := I) (S.ricciAt t x)
          (S.scalar t x) (l1 t x) (l2 t x) (l3 t x) (eigBasis t x)) ∧
      TraceFreeRicciNormSqHeatEquationOn
        (D := D)
        (traceFreeRicciNormSq S.scalar (ricciNormSqInFrame (I := I) S gInv frame))
        (traceFreeRicciNormSqLaplacian S.scalar scalarLap gradScalarNormSq ricciNormLap)
        (nablaRicciNormSqInFrame (M := M) nablaRic gInv)
        gradScalarNormSq S.scalar
        (ricciNormSqInFrame (I := I) S gInv frame)
        (cubicQ S.scalar (ricciNormSqInFrame (I := I) S gInv frame)
          (ricciCube (I := I) S)) := by
  refine exists_eigenbasis_with_trace_free_ricci_norm_sq_heat_equation_of_frame_evolution (I := I) S Rm04 gInv frame heatBasis roughLapRic
    ricciNormLap nablaRic S.scalar scalarLap gradScalarNormSq hscalarHeat
    h_inv h_ricci h_lap hheatBasis hheat hdim hRicSymAt hcurv hRicFirst ?_
    hInv hRicSym
  intro t x basis horth
  have htr := scalarTrace_delta (I := I) (S.base.metric t)
    (S.ricciAt t x) horth
  simpa [SolutionOn.scalar_eq_metricTrace] using htr

omit [Module.Finite ℝ E] in
theorem exists_eigenbasis_with_trace_free_ricci_norm_sq_heat_equation_of_curvature_trace
    [FiniteDimensional Real E]
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    [CompleteSpace E]
    (S : SolutionOn (I := I) (M := M) D)
    (Rm13 : Real -> DifferentialGeometry.Geometry.Curvature.Tensor13Section (I := I) (M := M))
    (Rm04 : Real -> DifferentialGeometry.Geometry.Curvature.Tensor04Section (I := I) (M := M))
    (gInv : Real -> DifferentialGeometry.Geometry.Curvature.InverseMetricComponents M (Fin 3))
    (frame : Fin 3 -> (x : M) -> TangentSpace I x)
    (heatBasis : (t : Real) -> (x : M) ->
      Module.Basis (Fin 3) Real (TangentSpace I x))
    (roughLapRic : Real -> M -> Fin 3 -> Fin 3 -> Real)
    (ricciNormLap : Real -> M -> Real)
    (nablaRic : Real -> M -> Fin 3 -> Fin 3 -> Fin 3 -> Real)
    (scalarLap gradScalarNormSq : Real -> M -> Real)
    (hscalarHeat : ScalarEvolutionEquationOn
      (D := D) S.scalar scalarLap
      (ricciNormSqInFrame (I := I) S gInv frame))
    (h_inv : InverseMetricEvolutionEquationInFrame (I := I) S gInv frame Set.univ)
    (h_ricci : RicciEvolutionEquationInFrame
      (I := I) S Rm04 gInv frame roughLapRic)
    (h_lap : DifferentialGeometry.Geometry.Curvature.RicciNormScalarLaplacianExpansionInFrame
      (I := I) (M := M) (Time := Real) ricciNormLap roughLapRic
      (ricciTwoTensorField (I := I) S) gInv frame nablaRic)
    (hheatBasis : ∀ (t : Real) (x : M) (i : Fin 3),
      heatBasis t x i = frame i x)
    (hheat : ∀ (t : Real) (x : M),
      DifferentialGeometry.Geometry.Curvature.OrthonormalBasisAt
        (I := I) (S.base.metric t) x (heatBasis t x))
    (hdim : ∀ (_t : Real) (x : M),
      Module.finrank Real (TangentSpace I x) = 3)
    (hRicSymAt : ∀ (t : Real) (x : M),
      DifferentialGeometry.Geometry.Curvature.RicciSymAt (I := I) (S.ricciAt t x))
    (hcurv : ∀ (t : Real) (x : M)
      (basis : Module.Basis (Fin 3) Real (TangentSpace I x)),
      DifferentialGeometry.Geometry.Curvature.OrthonormalBasisAt (I := I) (S.base.metric t) x basis
        ->
        DifferentialGeometry.Geometry.Curvature.AlgebraicCurvatureSymmetries3
          (DifferentialGeometry.Geometry.Curvature.standardRmCompAt (I := I) basis (Rm04 t x)))
    (hRic13 : ∀ t x,
      S.ricciAt t x =
        DifferentialGeometry.Geometry.Curvature.ricciFromRm13At (I := I) (M := M) (Rm13 t x))
    (hLower : ∀ t x,
      DifferentialGeometry.Geometry.Curvature.Rm04LowersRm13At (I := I) (S.base.metric t) x
        (Rm13 t x) (Rm04 t x))
    (hInv : ∀ (t : Real) (x : M) (i j : Fin 3),
      gInv t x i j = DifferentialGeometry.Geometry.Curvature.delta3 i j) :
    ∃ (eigBasis : (t : Real) -> (x : M) ->
        Module.Basis (Fin 3) Real (TangentSpace I x))
      (l1 l2 l3 : Real -> M -> Real),
      (∀ t x,
        DifferentialGeometry.Geometry.Curvature.OrthonormalBasisAt
          (I := I) (S.base.metric t) x (eigBasis t x)) ∧
      (∀ t x,
        DifferentialGeometry.Geometry.Curvature.RicciDiagAt (I := I) (S.ricciAt t x)
          (S.scalar t x) (l1 t x) (l2 t x) (l3 t x) (eigBasis t x)) ∧
      TraceFreeRicciNormSqHeatEquationOn
        (D := D)
        (traceFreeRicciNormSq S.scalar (ricciNormSqInFrame (I := I) S gInv frame))
        (traceFreeRicciNormSqLaplacian S.scalar scalarLap gradScalarNormSq ricciNormLap)
        (nablaRicciNormSqInFrame (M := M) nablaRic gInv)
        gradScalarNormSq S.scalar
        (ricciNormSqInFrame (I := I) S gInv frame)
        (cubicQ S.scalar (ricciNormSqInFrame (I := I) S gInv frame)
          (ricciCube (I := I) S)) := by
  refine exists_eigenbasis_with_trace_free_ricci_norm_sq_heat_equation_of_scalar_trace (I := I) S Rm04 gInv frame heatBasis roughLapRic
    ricciNormLap nablaRic scalarLap gradScalarNormSq hscalarHeat h_inv
    h_ricci h_lap hheatBasis hheat hdim hRicSymAt hcurv ?_ hInv ?_
  · intro t x basis horth
    exact firstTrace_delta (I := I) (S.base.metric t) horth
      (S.ricciAt t x) (Rm13 t x) (Rm04 t x) (hRic13 t x) (hLower t x)
  · intro t x i j
    simpa [ricciCompInFrame] using
      hRicSymAt t x (frame i x) (frame j x)

omit [Module.Finite ℝ E] in
theorem exists_eigenbasis_with_trace_free_ricci_norm_sq_heat_equation_of_levi_civita_curvature
    [FiniteDimensional Real E]
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    [CompleteSpace E] [T2Space M]
    [IsManifold I 2 M] [IsManifold I 3 M]
    (S : SolutionOn (I := I) (M := M) D)
    (Rm13 : Real -> DifferentialGeometry.Geometry.Curvature.Tensor13Section (I := I) (M := M))
    (Rm04 : Real -> DifferentialGeometry.Geometry.Curvature.Tensor04Section (I := I) (M := M))
    (gInv : Real -> DifferentialGeometry.Geometry.Curvature.InverseMetricComponents M (Fin 3))
    (frame : Fin 3 -> (x : M) -> TangentSpace I x)
    (heatBasis : (t : Real) -> (x : M) ->
      Module.Basis (Fin 3) Real (TangentSpace I x))
    (roughLapRic : Real -> M -> Fin 3 -> Fin 3 -> Real)
    (ricciNormLap : Real -> M -> Real)
    (nablaRic : Real -> M -> Fin 3 -> Fin 3 -> Fin 3 -> Real)
    (scalarLap gradScalarNormSq : Real -> M -> Real)
    (hscalarHeat : ScalarEvolutionEquationOn
      (D := D) S.scalar scalarLap
      (ricciNormSqInFrame (I := I) S gInv frame))
    (h_inv : InverseMetricEvolutionEquationInFrame (I := I) S gInv frame Set.univ)
    (h_ricci : RicciEvolutionEquationInFrame
      (I := I) S Rm04 gInv frame roughLapRic)
    (h_lap : DifferentialGeometry.Geometry.Curvature.RicciNormScalarLaplacianExpansionInFrame
      (I := I) (M := M) (Time := Real) ricciNormLap roughLapRic
      (ricciTwoTensorField (I := I) S) gInv frame nablaRic)
    (hheatBasis : ∀ (t : Real) (x : M) (i : Fin 3),
      heatBasis t x i = frame i x)
    (hheat : ∀ (t : Real) (x : M),
      DifferentialGeometry.Geometry.Curvature.OrthonormalBasisAt
        (I := I) (S.base.metric t) x (heatBasis t x))
    (hdim : ∀ (_t : Real) (x : M),
      Module.finrank Real (TangentSpace I x) = 3)
    (hRm13 : ∀ t,
      DifferentialGeometry.Geometry.Curvature.rm13RealizesConnection (I := I)
        (DifferentialGeometry.Geometry.Connection.leviCivitaConnectionOfMetric (I := I)
          (S.base.metric t)) (Rm13 t))
    (hRm04 : ∀ t,
      DifferentialGeometry.Geometry.Curvature.rm04RealizesConnection (I := I) (S.base.metric t)
        (DifferentialGeometry.Geometry.Connection.leviCivitaConnectionOfMetric (I := I)
          (S.base.metric t)) (Rm04 t))
    (hRic13 : ∀ t x,
      S.ricciAt t x =
        DifferentialGeometry.Geometry.Curvature.ricciFromRm13At (I := I) (M := M) (Rm13 t x))
    (hInv : ∀ (t : Real) (x : M) (i j : Fin 3),
      gInv t x i j = DifferentialGeometry.Geometry.Curvature.delta3 i j) :
    ∃ (eigBasis : (t : Real) -> (x : M) ->
        Module.Basis (Fin 3) Real (TangentSpace I x))
      (l1 l2 l3 : Real -> M -> Real),
      (∀ t x,
        DifferentialGeometry.Geometry.Curvature.OrthonormalBasisAt
          (I := I) (S.base.metric t) x (eigBasis t x)) ∧
      (∀ t x,
        DifferentialGeometry.Geometry.Curvature.RicciDiagAt (I := I) (S.ricciAt t x)
          (S.scalar t x) (l1 t x) (l2 t x) (l3 t x) (eigBasis t x)) ∧
      TraceFreeRicciNormSqHeatEquationOn
        (D := D)
        (traceFreeRicciNormSq S.scalar (ricciNormSqInFrame (I := I) S gInv frame))
        (traceFreeRicciNormSqLaplacian S.scalar scalarLap gradScalarNormSq ricciNormLap)
        (nablaRicciNormSqInFrame (M := M) nablaRic gInv)
        gradScalarNormSq S.scalar
        (ricciNormSqInFrame (I := I) S gInv frame)
        (cubicQ S.scalar (ricciNormSqInFrame (I := I) S gInv frame)
          (ricciCube (I := I) S)) := by
  have hRicSymAt : ∀ (t : Real) (x : M),
      DifferentialGeometry.Geometry.Curvature.RicciSymAt (I := I) (S.ricciAt t x) := by
    intro t x
    have hLowerAt :
        DifferentialGeometry.Geometry.Curvature.Rm04LowersRm13At (I := I) (S.base.metric t) x
          (Rm13 t x) (Rm04 t x) :=
      DifferentialGeometry.Geometry.Curvature.rm04LowersRm13At_of_realizes
        (I := I) (g := S.base.metric t)
        (cov := DifferentialGeometry.Geometry.Connection.leviCivitaConnectionOfMetric (I := I)
          (S.base.metric t))
        (Rm13 := Rm13 t) (Rm04 := Rm04 t)
        (hRm13 t) (hRm04 t) x
    have hTrace :
        DifferentialGeometry.Geometry.Curvature.RicciRealizesRm04FirstTraceAt (I := I)
          (S.ricciAt t x)
          (Rm04 t x) DifferentialGeometry.Geometry.Curvature.delta3 (heatBasis t x) :=
      firstTrace_delta (I := I) (S.base.metric t) (hheat t x)
        (S.ricciAt t x) (Rm13 t x) (Rm04 t x) (hRic13 t x) hLowerAt
    exact ricciSym_rm04 (I := I) (heatBasis t x) DifferentialGeometry.Geometry.Curvature.delta3
      (S.ricciAt t x) (Rm04 t x) hTrace
      (DifferentialGeometry.Geometry.Connection.rm04PairSymmAt_of_leviCivita_realizes
        (I := I) (g := S.base.metric t)
        (Rm04 := Rm04 t) (hRm04 := hRm04 t))
      (DifferentialGeometry.Geometry.Connection.rm04OutputSkewAt_of_leviCivita_realizes
        (I := I) (g := S.base.metric t)
        (Rm04 := Rm04 t) (hRm04 := hRm04 t))
      (DifferentialGeometry.Geometry.Connection.rm04InputSkewAt_of_leviCivita_realizes
        (I := I) (g := S.base.metric t)
        (Rm04 := Rm04 t) (hRm04 := hRm04 t))
      delta3_symm
  refine exists_eigenbasis_with_trace_free_ricci_norm_sq_heat_equation_of_curvature_trace (I := I) S Rm13 Rm04 gInv frame heatBasis roughLapRic
    ricciNormLap nablaRic scalarLap gradScalarNormSq hscalarHeat h_inv
    h_ricci h_lap hheatBasis hheat hdim hRicSymAt ?_ hRic13 ?_ hInv
  · intro t x basis _horth
    exact
      DifferentialGeometry.Geometry.Curvature.algebraicCurvatureSymmetries3_standardRmCompAt_of_leviCivita_realizes
        (I := I) (g := S.base.metric t)
        (Rm04 := Rm04 t) (hRm04 := hRm04 t) basis
  · intro t x
    exact DifferentialGeometry.Geometry.Curvature.rm04LowersRm13At_of_realizes
      (I := I) (g := S.base.metric t)
      (cov := DifferentialGeometry.Geometry.Connection.leviCivitaConnectionOfMetric (I := I)
        (S.base.metric t))
      (Rm13 := Rm13 t) (Rm04 := Rm04 t)
      (hRm13 t) (hRm04 t) x

omit [Module.Finite ℝ E] in
theorem exists_eigenbasis_with_trace_free_ricci_norm_sq_heat_equation_of_metric_curvature
    [FiniteDimensional Real E]
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    [CompleteSpace E] [T2Space M]
    [IsManifold I 2 M] [IsManifold I 3 M]
    (S : SolutionOn (I := I) (M := M) D)
    (gInv : Real -> DifferentialGeometry.Geometry.Curvature.InverseMetricComponents M (Fin 3))
    (frame : Fin 3 -> (x : M) -> TangentSpace I x)
    (heatBasis : (t : Real) -> (x : M) ->
      Module.Basis (Fin 3) Real (TangentSpace I x))
    (roughLapRic : Real -> M -> Fin 3 -> Fin 3 -> Real)
    (ricciNormLap : Real -> M -> Real)
    (nablaRic : Real -> M -> Fin 3 -> Fin 3 -> Fin 3 -> Real)
    (scalarLap gradScalarNormSq : Real -> M -> Real)
    (hscalarHeat : ScalarEvolutionEquationOn
      (D := D) S.scalar scalarLap
      (ricciNormSqInFrame (I := I) S gInv frame))
    (h_inv : InverseMetricEvolutionEquationInFrame (I := I) S gInv frame Set.univ)
    (h_ricci : RicciEvolutionEquationInFrame
      (I := I) S S.base.rm04 gInv frame roughLapRic)
    (h_lap : DifferentialGeometry.Geometry.Curvature.RicciNormScalarLaplacianExpansionInFrame
      (I := I) (M := M) (Time := Real) ricciNormLap roughLapRic
      (ricciTwoTensorField (I := I) S) gInv frame nablaRic)
    (hheatBasis : ∀ (t : Real) (x : M) (i : Fin 3),
      heatBasis t x i = frame i x)
    (hheat : ∀ (t : Real) (x : M),
      DifferentialGeometry.Geometry.Curvature.OrthonormalBasisAt
        (I := I) (S.base.metric t) x (heatBasis t x))
    (hdim : ∀ (_t : Real) (x : M),
      Module.finrank Real (TangentSpace I x) = 3)
    (hInv : ∀ (t : Real) (x : M) (i j : Fin 3),
      gInv t x i j = DifferentialGeometry.Geometry.Curvature.delta3 i j) :
    ∃ (eigBasis : (t : Real) -> (x : M) ->
        Module.Basis (Fin 3) Real (TangentSpace I x))
      (l1 l2 l3 : Real -> M -> Real),
      (∀ t x,
        DifferentialGeometry.Geometry.Curvature.OrthonormalBasisAt
          (I := I) (S.base.metric t) x (eigBasis t x)) ∧
      (∀ t x,
        DifferentialGeometry.Geometry.Curvature.RicciDiagAt (I := I) (S.ricciAt t x)
          (S.scalar t x) (l1 t x) (l2 t x) (l3 t x) (eigBasis t x)) ∧
      TraceFreeRicciNormSqHeatEquationOn
        (D := D)
        (traceFreeRicciNormSq S.scalar (ricciNormSqInFrame (I := I) S gInv frame))
        (traceFreeRicciNormSqLaplacian S.scalar scalarLap gradScalarNormSq ricciNormLap)
        (nablaRicciNormSqInFrame (M := M) nablaRic gInv)
        gradScalarNormSq S.scalar
        (ricciNormSqInFrame (I := I) S gInv frame)
        (cubicQ S.scalar (ricciNormSqInFrame (I := I) S gInv frame)
          (ricciCube (I := I) S)) := by
  refine exists_eigenbasis_with_trace_free_ricci_norm_sq_heat_equation_of_levi_civita_curvature (I := I) S S.base.rm13 S.base.rm04 gInv frame heatBasis
    roughLapRic ricciNormLap nablaRic scalarLap gradScalarNormSq hscalarHeat
    h_inv h_ricci h_lap hheatBasis hheat hdim ?_ ?_ ?_ hInv
  · intro t
    with_unfolding_all exact
      (metricCurvatureSections (I := I) (M := M) (S.base.metric t)).rm13Realizes
  · intro t
    with_unfolding_all exact
      (metricCurvatureSections (I := I) (M := M) (S.base.metric t)).rm04Realizes
  · intro t x
    with_unfolding_all exact
      (metricCurvatureSections (I := I) (M := M) (S.base.metric t)).ricciRealizes x

omit [Module.Finite ℝ E] in
theorem exists_eigenbasis_with_trace_free_ricci_norm_sq_heat_equation_of_ricci_norm_heat_equation
    [FiniteDimensional Real E]
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    [CompleteSpace E] [T2Space M]
    [IsManifold I 2 M] [IsManifold I 3 M]
    (S : SolutionOn (I := I) (M := M) D)
    (gInv : Real -> DifferentialGeometry.Geometry.Curvature.InverseMetricComponents M (Fin 3))
    (frame : Fin 3 -> (x : M) -> TangentSpace I x)
    (heatBasis : (t : Real) -> (x : M) ->
      Module.Basis (Fin 3) Real (TangentSpace I x))
    (ricciNormLap : Real -> M -> Real)
    (nablaRic : Real -> M -> Fin 3 -> Fin 3 -> Fin 3 -> Real)
    (scalarLap gradScalarNormSq : Real -> M -> Real)
    (hscalarHeat : ScalarEvolutionEquationOn
      (D := D) S.scalar scalarLap
      (ricciNormSqInFrame (I := I) S gInv frame))
    (hRicHeat : RicciNormHeatEquationOn
      (D := D)
      (ricciNormSqInFrame (I := I) S gInv frame)
      ricciNormLap
      (nablaRicciNormSqInFrame (M := M) nablaRic gInv)
      (ricciNormCurvatureReactionInFrame
        (I := I) S S.base.rm04 gInv frame))
    (hheatBasis : ∀ (t : Real) (x : M) (i : Fin 3),
      heatBasis t x i = frame i x)
    (hheat : ∀ (t : Real) (x : M),
      DifferentialGeometry.Geometry.Curvature.OrthonormalBasisAt
        (I := I) (S.base.metric t) x (heatBasis t x))
    (hdim : ∀ (_t : Real) (x : M),
      Module.finrank Real (TangentSpace I x) = 3)
    (hInv : ∀ (t : Real) (x : M) (i j : Fin 3),
      gInv t x i j = DifferentialGeometry.Geometry.Curvature.delta3 i j) :
    ∃ (eigBasis : (t : Real) -> (x : M) ->
        Module.Basis (Fin 3) Real (TangentSpace I x))
      (l1 l2 l3 : Real -> M -> Real),
      (∀ t x,
        DifferentialGeometry.Geometry.Curvature.OrthonormalBasisAt
          (I := I) (S.base.metric t) x (eigBasis t x)) ∧
      (∀ t x,
        DifferentialGeometry.Geometry.Curvature.RicciDiagAt (I := I) (S.ricciAt t x)
          (S.scalar t x) (l1 t x) (l2 t x) (l3 t x) (eigBasis t x)) ∧
      TraceFreeRicciNormSqHeatEquationOn
        (D := D)
        (traceFreeRicciNormSq S.scalar (ricciNormSqInFrame (I := I) S gInv frame))
        (traceFreeRicciNormSqLaplacian S.scalar scalarLap gradScalarNormSq ricciNormLap)
        (nablaRicciNormSqInFrame (M := M) nablaRic gInv)
        gradScalarNormSq S.scalar
        (ricciNormSqInFrame (I := I) S gInv frame)
        (cubicQ S.scalar (ricciNormSqInFrame (I := I) S gInv frame)
          (ricciCube (I := I) S)) := by
  have hcov : ∀ t,
      CovariantDerivative.ContMDiffCovariantDerivativeLocally
        (I := I) (E := E) (M := M)
        (DifferentialGeometry.Geometry.Connection.leviCivitaConnectionOfMetric (I := I)
          (S.base.metric t)) (1 : WithTop ℕ∞) := by
    intro t
    exact
      DifferentialGeometry.Geometry.Connection.leviCivitaConnectionOfMetric_contMDiffCovariantDerivativeLocally_one
        (I := I) (M := M) (S.base.metric t)
  have hRm13 : ∀ t,
      DifferentialGeometry.Geometry.Curvature.rm13RealizesConnection (I := I)
        (DifferentialGeometry.Geometry.Connection.leviCivitaConnectionOfMetric (I := I)
          (S.base.metric t)) (S.base.rm13 t) := by
    intro t
    with_unfolding_all exact
      (metricCurvatureSections (I := I) (M := M) (S.base.metric t)).rm13Realizes
  have hRm04 : ∀ t,
      DifferentialGeometry.Geometry.Curvature.rm04RealizesConnection (I := I) (S.base.metric t)
        (DifferentialGeometry.Geometry.Connection.leviCivitaConnectionOfMetric (I := I)
          (S.base.metric t)) (S.base.rm04 t) := by
    intro t
    with_unfolding_all exact
      (metricCurvatureSections (I := I) (M := M) (S.base.metric t)).rm04Realizes
  have hRic13 : ∀ t x,
      S.ricciAt t x =
        DifferentialGeometry.Geometry.Curvature.ricciFromRm13At (I := I) (M := M)
          (S.base.rm13 t x) := by
    intro t x
    with_unfolding_all exact
      (metricCurvatureSections (I := I) (M := M) (S.base.metric t)).ricciRealizes x
  have hRicSymAt : ∀ (t : Real) (x : M),
      DifferentialGeometry.Geometry.Curvature.RicciSymAt (I := I) (S.ricciAt t x) := by
    intro t x
    have hLowerAt :
        DifferentialGeometry.Geometry.Curvature.Rm04LowersRm13At (I := I) (S.base.metric t) x
          (S.base.rm13 t x) (S.base.rm04 t x) :=
      DifferentialGeometry.Geometry.Curvature.rm04LowersRm13At_of_realizes
        (I := I) (g := S.base.metric t)
        (cov := DifferentialGeometry.Geometry.Connection.leviCivitaConnectionOfMetric (I := I)
          (S.base.metric t))
        (Rm13 := S.base.rm13 t) (Rm04 := S.base.rm04 t)
        (hRm13 t) (hRm04 t) x
    have hTrace :
        DifferentialGeometry.Geometry.Curvature.RicciRealizesRm04FirstTraceAt (I := I)
          (S.ricciAt t x)
          (S.base.rm04 t x) DifferentialGeometry.Geometry.Curvature.delta3 (heatBasis t x) :=
      firstTrace_delta (I := I) (S.base.metric t) (hheat t x)
        (S.ricciAt t x) (S.base.rm13 t x) (S.base.rm04 t x)
        (hRic13 t x) hLowerAt
    exact ricciSym_rm04 (I := I) (heatBasis t x) DifferentialGeometry.Geometry.Curvature.delta3
      (S.ricciAt t x) (S.base.rm04 t x) hTrace
      (DifferentialGeometry.Geometry.Connection.rm04PairSymmAt_of_leviCivita_realizes
        (I := I) (g := S.base.metric t)
        (Rm04 := S.base.rm04 t) (hRm04 := hRm04 t))
      (DifferentialGeometry.Geometry.Connection.rm04OutputSkewAt_of_leviCivita_realizes
        (I := I) (g := S.base.metric t)
        (Rm04 := S.base.rm04 t) (hRm04 := hRm04 t))
      (DifferentialGeometry.Geometry.Connection.rm04InputSkewAt_of_leviCivita_realizes
        (I := I) (g := S.base.metric t)
        (Rm04 := S.base.rm04 t) (hRm04 := hRm04 t))
      delta3_symm
  refine exists_eigenbasis_with_trace_free_ricci_norm_sq_heat_equation_of_reaction_equation (I := I) S S.base.rm04 gInv frame heatBasis
    ricciNormLap nablaRic S.scalar scalarLap gradScalarNormSq
    hscalarHeat hRicHeat hheatBasis hheat hdim hRicSymAt ?_ ?_ ?_ hInv
  · intro t x basis _horth
    exact
      DifferentialGeometry.Geometry.Curvature.algebraicCurvatureSymmetries3_standardRmCompAt_of_leviCivita_realizes
        (I := I) (g := S.base.metric t)
        (Rm04 := S.base.rm04 t) (hRm04 := hRm04 t) basis
  · intro t x basis horth
    have hLowerAt :
        DifferentialGeometry.Geometry.Curvature.Rm04LowersRm13At (I := I) (S.base.metric t) x
          (S.base.rm13 t x) (S.base.rm04 t x) :=
      DifferentialGeometry.Geometry.Curvature.rm04LowersRm13At_of_realizes
        (I := I) (g := S.base.metric t)
        (cov := DifferentialGeometry.Geometry.Connection.leviCivitaConnectionOfMetric (I := I)
          (S.base.metric t))
        (Rm13 := S.base.rm13 t) (Rm04 := S.base.rm04 t)
        (hRm13 t) (hRm04 t) x
    exact firstTrace_delta (I := I) (S.base.metric t) horth
      (S.ricciAt t x) (S.base.rm13 t x) (S.base.rm04 t x)
      (hRic13 t x) hLowerAt
  · intro t x basis horth
    have htr := scalarTrace_delta (I := I) (S.base.metric t)
      (S.ricciAt t x) horth
    simpa [SolutionOn.scalar_eq_metricTrace] using htr

omit [Module.Finite ℝ E] in
theorem exists_eigenbasis_with_trace_free_ricci_norm_sq_heat_equation_of_metric_compatibility
    [FiniteDimensional Real E]
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    [CompleteSpace E] [T2Space M]
    [IsManifold I 2 M] [IsManifold I 3 M]
    (S : SolutionOn (I := I) (M := M) D)
    (gInv : Real -> DifferentialGeometry.Geometry.Curvature.InverseMetricComponents M (Fin 3))
    (frame : Fin 3 -> (x : M) -> TangentSpace I x)
    (heatBasis : (t : Real) -> (x : M) ->
      Module.Basis (Fin 3) Real (TangentSpace I x))
    (roughLapRic : Real -> M -> Fin 3 -> Fin 3 -> Real)
    (ricciNormLap : Real -> M -> Real)
    (nablaRic : Real -> M -> Fin 3 -> Fin 3 -> Fin 3 -> Real)
    (basis : (x : M) -> Module.Basis (Fin 3) Real (TangentSpace I x))
    (X : (x : M) -> Fin 3 -> ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M -> Type _))
    (A : Real -> Tensor0SField (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) 2)
    (roughA : Real -> (x : M) -> DifferentialGeometry.Geometry.Curvature.Tensor02At (I := I) x)
    (nablaA : Real -> Tensor0SField (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) 3)
    (nabla2A : Real -> Tensor0SField (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) 4)
    (du : Real -> Tensor0SField (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) 1)
    (normSecond : Real -> (y : M) ->
      Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 2 y)
    (scalarLap gradScalarNormSq : Real -> M -> Real)
    (hscalarHeat : ScalarEvolutionEquationOn
      (D := D) S.scalar scalarLap
      (ricciNormSqInFrame (I := I) S gInv frame))
    (h_inv : InverseMetricEvolutionEquationInFrame (I := I) S gInv frame Set.univ)
    (h_ricci : RicciEvolutionEquationInFrame
      (I := I) S S.base.rm04 gInv frame roughLapRic)
    (hheatBasis : ∀ (t : Real) (x : M) (i : Fin 3),
      heatBasis t x i = frame i x)
    (hheat : ∀ (t : Real) (x : M),
      DifferentialGeometry.Geometry.Curvature.OrthonormalBasisAt
        (I := I) (S.base.metric t) x (heatBasis t x))
    (hdim : ∀ (_t : Real) (x : M),
      Module.finrank Real (TangentSpace I x) = 3)
    (hInv : ∀ (t : Real) (x : M) (i j : Fin 3),
      gInv t x i j = DifferentialGeometry.Geometry.Curvature.delta3 i j)
    (hframe : ∀ x i, basis x i = frame i x)
    (hinv : ∀ t x,
      Tensor0SBundle.MetricInverseInBasis (I := I) (M := M)
        (S.base.metric t) x (basis x) (gInv t x))
    (hfields : ∀ x,
      DifferentialGeometry.Geometry.Operator.SmoothBasisFieldsAt (I := I) (basis x) (X x))
    (hlapTrace : ∀ t x,
      ricciNormLap t x =
        DifferentialGeometry.Geometry.Operator.metricTrace0S2InBasis (I := I) (basis x) (gInv t x)
          (normSecond t x) Fin.elim0)
    (hA : ∀ t,
      TotalNabla0SRealizes (𝕜 := Real) (E := E) (H := H) (I := I)
        (M := M) 2 (S.base.connection t) (A t) (nablaA t))
    (h2 : ∀ t,
      TotalNabla0SRealizes (𝕜 := Real) (E := E) (H := H) (I := I)
        (M := M) 3 (S.base.connection t) (nablaA t) (nabla2A t))
    (hdu : ∀ t,
      DifferentialGeometry.Geometry.Operator.DuFieldRealizes (I := I)
        (fun y : M => DifferentialGeometry.Geometry.Curvature.normSq02 (I := I) (S.base.metric t) y
          (A t y))
        (du t))
    (hHess : ∀ t x,
      DifferentialGeometry.Geometry.Operator.HessianRealizesNablaDuAt (I := I)
        (S.base.connection t) (du t)
        (normSecond t) x)
    (hrough : ∀ t x,
      DifferentialGeometry.Geometry.Operator.RoughLap0SRealizesMetricTraceInBasis (I := I)
        (basis x) (gInv t x) (s := 2) (roughA t x) (nabla2A t x))
    (hAComp : ∀ t x i j,
      A t x (DifferentialGeometry.Geometry.Curvature.vec2 (I := I) (frame i x) (frame j x)) =
        ricciTwoTensorField (I := I) S t x (frame i x) (frame j x))
    (hroughComp : ∀ t x i j,
      roughA t x (DifferentialGeometry.Geometry.Curvature.vec2 (I := I) (frame i x) (frame j x)) =
        roughLapRic t x i j)
    (hnablaComp : ∀ t x a i j,
      nablaA t x (DifferentialGeometry.Geometry.Curvature.vec3 (I := I) (frame a x) (frame i x)
        (frame j x)) =
        nablaRic t x a i j) :
    ∃ (eigBasis : (t : Real) -> (x : M) ->
        Module.Basis (Fin 3) Real (TangentSpace I x))
      (l1 l2 l3 : Real -> M -> Real),
      (∀ t x,
        DifferentialGeometry.Geometry.Curvature.OrthonormalBasisAt
          (I := I) (S.base.metric t) x (eigBasis t x)) ∧
      (∀ t x,
        DifferentialGeometry.Geometry.Curvature.RicciDiagAt (I := I) (S.ricciAt t x)
          (S.scalar t x) (l1 t x) (l2 t x) (l3 t x) (eigBasis t x)) ∧
      TraceFreeRicciNormSqHeatEquationOn
        (D := D)
        (traceFreeRicciNormSq S.scalar (ricciNormSqInFrame (I := I) S gInv frame))
        (traceFreeRicciNormSqLaplacian S.scalar scalarLap gradScalarNormSq ricciNormLap)
        (nablaRicciNormSqInFrame (M := M) nablaRic gInv)
        gradScalarNormSq S.scalar
        (ricciNormSqInFrame (I := I) S gInv frame)
        (cubicQ S.scalar (ricciNormSqInFrame (I := I) S gInv frame)
          (ricciCube (I := I) S)) := by
  classical
  have hInvSym : ∀ t x i j, gInv t x i j = gInv t x j i := by
    intro t x i j
    rw [hInv t x i j, hInv t x j i]
    exact delta3_symm i j
  have hcov : ∀ t,
      CovariantDerivative.ContMDiffCovariantDerivativeLocally
        (I := I) (E := E) (M := M)
        (DifferentialGeometry.Geometry.Connection.leviCivitaConnectionOfMetric (I := I)
          (S.base.metric t)) (1 : WithTop ℕ∞) := by
    intro t
    exact
      DifferentialGeometry.Geometry.Connection.leviCivitaConnectionOfMetric_contMDiffCovariantDerivativeLocally_one
        (I := I) (M := M) (S.base.metric t)
  have hRm13 : ∀ t,
      DifferentialGeometry.Geometry.Curvature.rm13RealizesConnection (I := I)
        (DifferentialGeometry.Geometry.Connection.leviCivitaConnectionOfMetric (I := I)
          (S.base.metric t)) (S.base.rm13 t) := by
    intro t
    with_unfolding_all exact
      (metricCurvatureSections (I := I) (M := M) (S.base.metric t)).rm13Realizes
  have hRm04 : ∀ t,
      DifferentialGeometry.Geometry.Curvature.rm04RealizesConnection (I := I) (S.base.metric t)
        (DifferentialGeometry.Geometry.Connection.leviCivitaConnectionOfMetric (I := I)
          (S.base.metric t)) (S.base.rm04 t) := by
    intro t
    with_unfolding_all exact
      (metricCurvatureSections (I := I) (M := M) (S.base.metric t)).rm04Realizes
  have hRic13 : ∀ t x,
      S.ricciAt t x =
        DifferentialGeometry.Geometry.Curvature.ricciFromRm13At (I := I) (M := M)
          (S.base.rm13 t x) := by
    intro t x
    with_unfolding_all exact
      (metricCurvatureSections (I := I) (M := M) (S.base.metric t)).ricciRealizes x
  have hRicSymAt : ∀ (t : Real) (x : M),
      DifferentialGeometry.Geometry.Curvature.RicciSymAt (I := I) (S.ricciAt t x) := by
    intro t x
    have hLowerAt :
        DifferentialGeometry.Geometry.Curvature.Rm04LowersRm13At (I := I) (S.base.metric t) x
          (S.base.rm13 t x) (S.base.rm04 t x) :=
      DifferentialGeometry.Geometry.Curvature.rm04LowersRm13At_of_realizes
        (I := I) (g := S.base.metric t)
        (cov := DifferentialGeometry.Geometry.Connection.leviCivitaConnectionOfMetric (I := I)
          (S.base.metric t))
        (Rm13 := S.base.rm13 t) (Rm04 := S.base.rm04 t)
        (hRm13 t) (hRm04 t) x
    have hTrace :
        DifferentialGeometry.Geometry.Curvature.RicciRealizesRm04FirstTraceAt (I := I)
          (S.ricciAt t x)
          (S.base.rm04 t x) DifferentialGeometry.Geometry.Curvature.delta3 (heatBasis t x) :=
      firstTrace_delta (I := I) (S.base.metric t) (hheat t x)
        (S.ricciAt t x) (S.base.rm13 t x) (S.base.rm04 t x)
        (hRic13 t x) hLowerAt
    exact ricciSym_rm04 (I := I) (heatBasis t x) DifferentialGeometry.Geometry.Curvature.delta3
      (S.ricciAt t x) (S.base.rm04 t x) hTrace
      (DifferentialGeometry.Geometry.Connection.rm04PairSymmAt_of_leviCivita_realizes
        (I := I) (g := S.base.metric t)
        (Rm04 := S.base.rm04 t) (hRm04 := hRm04 t))
      (DifferentialGeometry.Geometry.Connection.rm04OutputSkewAt_of_leviCivita_realizes
        (I := I) (g := S.base.metric t)
        (Rm04 := S.base.rm04 t) (hRm04 := hRm04 t))
      (DifferentialGeometry.Geometry.Connection.rm04InputSkewAt_of_leviCivita_realizes
        (I := I) (g := S.base.metric t)
        (Rm04 := S.base.rm04 t) (hRm04 := hRm04 t))
      delta3_symm
  have hRicSym : ∀ t x i j,
      ricciCompInFrame (I := I) S frame t x i j =
        ricciCompInFrame (I := I) S frame t x j i := by
    intro t x i j
    simpa [ricciCompInFrame] using hRicSymAt t x (frame i x) (frame j x)
  have hRicHeat :
      RicciNormHeatEquationOn
        (D := D) (ricciNormSqInFrame (I := I) S gInv frame)
        ricciNormLap (nablaRicciNormSqInFrame (M := M) nablaRic gInv)
        (ricciNormCurvatureReactionInFrame
          (I := I) S S.base.rm04 gInv frame) :=
    ricci_heat_mc (I := I) S S.base.rm04 gInv frame roughLapRic
      ricciNormLap nablaRic basis X A roughA nablaA nabla2A du normSecond
      h_inv h_ricci hInvSym hRicSym hframe hinv hfields hlapTrace
      hA h2 hdu hHess hrough hAComp hroughComp hnablaComp
  exact exists_eigenbasis_with_trace_free_ricci_norm_sq_heat_equation_of_ricci_norm_heat_equation (I := I) S gInv frame heatBasis ricciNormLap nablaRic
    scalarLap gradScalarNormSq hscalarHeat hRicHeat hheatBasis hheat hdim hInv

end DifferentialGeometry.PDE.RicciFlow
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Preservation/Pinching/TraceFreeRicci/Evolution.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Preservation/Pinching/Evolution/Solution.lean ======
section

open DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow

open scoped Manifold ContDiff BigOperators
open DifferentialGeometry.Tensor0SBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I ∞ M] [IsManifold I 1 M]

def scalarGradientNormSq
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) :
    Real -> M -> Real :=
  fun t x =>
    (S.family.metric t).inner x
      (DifferentialGeometry.Geometry.Curvature.gradientAt (I := I) (flowG (I := I) S) t
        (S.scalar t) x)
      (DifferentialGeometry.Geometry.Curvature.gradientAt (I := I) (flowG (I := I) S) t
        (S.scalar t) x)

def traceFreeRicciNormLaplacian
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    [T2Space M]
    (S : SolutionOn (I := I) (M := M) D) :
    Real -> M -> Real :=
  fun t x =>
    DifferentialGeometry.Geometry.Curvature.laplacianAt (I := I) (flowG (I := I) S) t
      (fun y : M => traceFreeRicciNormSq S.scalar (ricciNorm (I := I) S) t y) x

noncomputable def ricciCovariantDerivativeSection
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    [CompleteSpace E] [T2Space M]
    (S : SolutionOn (I := I) (M := M) D) (t : Real) :
    Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 3 :=
  (CanonicalSpatialDerivs0S.ofSmoothConnection
    (E := E) (H := H) (I := I) (M := M)
    (S.base.connection t)
    (by
      simpa [SolutionFamily.connection, metricCov] using
        metricCov_smooth (I := I) (M := M) (S.base.metric t))
    (S.ricci t)).nablaA

noncomputable def ricciNormDifferentialSection
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    [CompleteSpace E] [T2Space M]
    (S : SolutionOn (I := I) (M := M) D) (t : Real) :
    Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 1 :=
  DifferentialGeometry.Geometry.Operator.duSec (I := I)
    (fun y : M =>
      DifferentialGeometry.Geometry.Curvature.normSq02 (I := I) (S.base.metric t) y (S.ricci t y))
    (by
      exact DifferentialGeometry.Geometry.Curvature.norm02_smooth (I := I) (M := M)
        (S.base.metric t) (S.ricci t))

def ricciGradientCouplingNormSq
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    [CompleteSpace E] [T2Space M]
    (S : SolutionOn (I := I) (M := M) D) :
    Real -> M -> Real :=
  ricciGradCoupleSq (I := I)
    (fun t : Real => S.family.metric t) S.scalar
    (fun t y => S.ricci t y)
    (fun t y => ricciCovariantDerivativeSection (I := I) S t y)

omit [Module.Finite ℝ E] in
theorem pinch_quotient_evolution_of_solution_sections
    [FiniteDimensional Real E]
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    [CompleteSpace E] [T2Space M]
    [VectorBundle Real E (TangentSpace I : M -> Type _)]
    (S : SolutionOn (I := I) (M := M) D)
    (epsilon : Real)
    (hsetup : PinchEvolutionOn (I := I) (D := D) (flowG (I := I) S)
      S.scalar (ricciNorm (I := I) S) (ricciGradSq (I := I) S)
      (scalarGradientNormSq (I := I) S)
      (cubicQ S.scalar (ricciNorm (I := I) S) (ricciCube (I := I) S))
      epsilon)
    (hscalar : forall (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D)
      x,
      0 < S.scalar (t : Real) x)
    (htfDiff : forall (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D)
      x,
      MDifferentiableAt I 𝓘(Real, Real)
        (traceFreeRicciNormSq S.scalar (ricciNorm (I := I) S) (t : Real)) x)
    (hscalarDiff : forall (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime
      D) x,
      MDifferentiableAt I 𝓘(Real, Real) (S.scalar (t : Real)) x) :
    forall (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D) (x : M),
      HasDerivWithinAt
        (fun s : Real =>
          quotField (M := M)
            (traceFreeRicciNormSq S.scalar (ricciNorm (I := I) S))
            S.scalar (1 : Real) (2 - epsilon) s x)
        (quotLap (I := I) (flowG (I := I) S)
            (traceFreeRicciNormSq S.scalar (ricciNorm (I := I) S))
            S.scalar (1 : Real) (2 - epsilon) (t : Real) x +
          pinchEvolutionRHS (I := I) (flowG (I := I) S)
            S.scalar (ricciNorm (I := I) S) (scalarGradientNormSq (I := I) S)
            (ricciGradientCouplingNormSq (I := I) S)
            (cubicQ S.scalar (ricciNorm (I := I) S)
              (ricciCube (I := I) S))
            epsilon (t : Real) x)
        D.carrier
        (t : Real) := by
  classical
  let Idx := DifferentialGeometry.Tensor.Coordinates.CoordinateIdx (𝕜 := Real) E
  let basis :
      forall (_t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D) (x : M),
        Module.Basis Idx Real (TangentSpace I x) :=
    fun _t x => DifferentialGeometry.Tensor.Coordinates.coordinateFrameAtToBasis (I := I) x
  let gInv :
      forall (_t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D)
        (_x : M),
        Idx -> Idx -> Real :=
    fun t x i j => coordInv (I := I) S x (t : Real) x i j
  refine pinch_quotient_evolution_of_tensor_sections (I := I) (Idx := Idx) (G := flowG (I := I) S)
    S.scalar (ricciNorm (I := I) S) (ricciGradSq (I := I) S)
    (scalarGradientNormSq (I := I) S)
    (cubicQ S.scalar (ricciNorm (I := I) S) (ricciCube (I := I) S))
    (fun t => S.ricci t) (fun t => ricciCovariantDerivativeSection (I := I) S t)
    (fun t => ricciNormDifferentialSection (I := I) S t)
    epsilon hsetup hscalar ?_ htfDiff hscalarDiff
    basis gInv ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro t x
    simp [scalarGradientNormSq, flowG]
  · intro t x
    simpa [basis, gInv, flowG] using coordInvReal (I := I) S x (t : Real)
  · intro t x
    simp [ricciGradSq, ricciCovariantDerivativeSection, flowG,
      CanonicalSpatialDerivs0S.ofSmoothConnection]
  · intro t x
    simp [ricciNorm, flowG]
  · intro t
    exact (flowG (I := I) S).metricCompatible (t : Real)
  · intro t
    simpa [ricciCovariantDerivativeSection, flowG] using
      (CanonicalSpatialDerivs0S.ofSmoothConnection
        (E := E) (H := H) (I := I) (M := M)
        (S.base.connection (t : Real))
        (by
          simpa [SolutionFamily.connection, metricCov] using
            metricCov_smooth (I := I) (M := M)
              (S.base.metric (t : Real)))
        (S.ricci (t : Real))).first
  · intro t
    simpa [ricciNormDifferentialSection, flowG] using
      DifferentialGeometry.Geometry.Operator.duSec_realizes (I := I)
        (fun y : M =>
          DifferentialGeometry.Geometry.Curvature.normSq02 (I := I)
            ((flowG (I := I) S).metric (t : Real)) y
            (S.ricci (t : Real) y))
        (by
          simpa [flowG] using
            DifferentialGeometry.Geometry.Curvature.norm02_smooth (I := I) (M := M)
              (S.base.metric (t : Real)) (S.ricci (t : Real)))
  · intro t y
    simp [ricciNorm, DifferentialGeometry.Geometry.Curvature.normSq02,
      DifferentialGeometry.Geometry.Curvature.inner02, flowG]
  · intro t x
    have hf :
        ContMDiff I 𝓘(Real, Real) (∞ : WithTop ℕ∞)
          (fun y : M =>
            DifferentialGeometry.Geometry.Curvature.normSq02 (I := I)
              ((flowG (I := I) S).metric (t : Real)) y
              (S.ricci (t : Real) y)) := by
      simpa [flowG] using
        DifferentialGeometry.Geometry.Curvature.norm02_smooth (I := I) (M := M)
          (S.base.metric (t : Real)) (S.ricci (t : Real))
    exact hf.contMDiffAt.mdifferentiableAt (by simp)

omit [Module.Finite ℝ E] in
theorem ricci_is_symmetric
    [FiniteDimensional Real E]
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    [T2Space M]
    (S : SolutionOn (I := I) (M := M) D)
    (t : Real) (x : M) :
    DifferentialGeometry.Geometry.Curvature.RicciSymAt (I := I) (S.ricciAt t x) := by
  classical
  let basis : Module.Basis (DifferentialGeometry.Tensor.Coordinates.CoordinateIdx (𝕜 := Real) E)
      Real (TangentSpace I x) :=
    DifferentialGeometry.Tensor.Coordinates.coordinateFrameAtToBasis (I := I) x
  let gInv :
      DifferentialGeometry.Tensor.Coordinates.CoordinateIdx (𝕜 := Real) E ->
        DifferentialGeometry.Tensor.Coordinates.CoordinateIdx (𝕜 := Real) E -> Real := fun k l =>
    DifferentialGeometry.Tensor.Coordinates.inverseMetricFlatModelInChartComponent
      (I := I) (S.base.metric t) x k l (extChartAt I x x)
  have hinv :
      MetricInverseInBasis (I := I) (S.base.metric t) x basis gInv := by
    simpa [basis, gInv] using
      Tensor.Coordinates.inverseMetricFlatModelInChart_metricInverseInBasis_center
        (I := I) (S.base.metric t) x
  have hInvSym : ∀ i j, gInv i j = gInv j i :=
    MetricInverseInBasis.symmetric (I := I) (S.base.metric t) x basis gInv hinv
  have hcov :
      CovariantDerivative.ContMDiffCovariantDerivativeLocally
        (I := I) (E := E) (M := M)
        (DifferentialGeometry.Geometry.Connection.leviCivitaConnectionOfMetric (I := I)
          (S.base.metric t)) (1 : WithTop ℕ∞) :=
    DifferentialGeometry.Geometry.Connection.leviCivitaConnectionOfMetric_contMDiffCovariantDerivativeLocally_one
      (I := I) (M := M) (S.base.metric t)
  have hRm13 :
      DifferentialGeometry.Geometry.Curvature.rm13RealizesConnection (I := I)
        (DifferentialGeometry.Geometry.Connection.leviCivitaConnectionOfMetric (I := I)
        (S.base.metric t)) (S.base.rm13 t) := by
    change DifferentialGeometry.Geometry.Curvature.rm13RealizesConnection (I := I)
      (DifferentialGeometry.Geometry.Connection.leviCivitaConnectionOfMetric (I := I)
        (S.base.metric t)) (metricRm13 (I := I) (M := M) (S.base.metric t))
    rw [show metricRm13 (I := I) (M := M) (S.base.metric t) =
        (metricCurvatureSections (I := I) (M := M) (S.base.metric t)).rm13 by rfl]
    exact (metricCurvatureSections (I := I) (M := M) (S.base.metric t)).rm13Realizes
  have hRm04 :
      DifferentialGeometry.Geometry.Curvature.rm04RealizesConnection (I := I) (S.base.metric t)
        (DifferentialGeometry.Geometry.Connection.leviCivitaConnectionOfMetric (I := I)
          (S.base.metric t)) (S.base.rm04 t) := by
    change DifferentialGeometry.Geometry.Curvature.rm04RealizesConnection (I := I)
      (S.base.metric t)
      (DifferentialGeometry.Geometry.Connection.leviCivitaConnectionOfMetric (I := I)
        (S.base.metric t)) (metricRm04 (I := I) (M := M) (S.base.metric t))
    rw [show metricRm04 (I := I) (M := M) (S.base.metric t) =
        (metricCurvatureSections (I := I) (M := M) (S.base.metric t)).rm04 by rfl]
    exact (metricCurvatureSections (I := I) (M := M) (S.base.metric t)).rm04Realizes
  have hRic13 :
      S.ricciAt t x =
        DifferentialGeometry.Geometry.Curvature.ricciFromRm13At (I := I) (M := M)
          (S.base.rm13 t x) := by
    change metricRicciAt (I := I) (M := M) (S.base.metric t) x =
      DifferentialGeometry.Geometry.Curvature.ricciFromRm13At (I := I) (M := M)
        (metricRm13 (I := I) (M := M) (S.base.metric t) x)
    rw [metricRm13_apply]
    exact metricRicciAt_eq_trace (I := I) (M := M) (S.base.metric t) x
  have hLowerAt :
      DifferentialGeometry.Geometry.Curvature.Rm04LowersRm13At (I := I) (S.base.metric t) x
        (S.base.rm13 t x) (S.base.rm04 t x) :=
    DifferentialGeometry.Geometry.Curvature.rm04LowersRm13At_of_realizes
      (I := I) (g := S.base.metric t)
      (cov := DifferentialGeometry.Geometry.Connection.leviCivitaConnectionOfMetric (I := I)
        (S.base.metric t))
      (Rm13 := S.base.rm13 t) (Rm04 := S.base.rm04 t)
      hRm13 hRm04 x
  have hTrace :
      DifferentialGeometry.Geometry.Curvature.RicciRealizesRm04FirstTraceAt (I := I)
        (S.ricciAt t x)
        (S.base.rm04 t x) gInv basis :=
    DifferentialGeometry.Geometry.Curvature.ricciFirstTraceAt_of_rm13 (I := I) (S.base.metric t)
      basis gInv hinv (S.ricciAt t x) (S.base.rm13 t x) (S.base.rm04 t x)
      hRic13 hLowerAt
  exact ricciSym_rm04 (I := I) basis gInv
    (S.ricciAt t x) (S.base.rm04 t x) hTrace
    (DifferentialGeometry.Geometry.Connection.rm04PairSymmAt_of_leviCivita_realizes
      (I := I) (g := S.base.metric t)
      (Rm04 := S.base.rm04 t) (hRm04 := hRm04))
    (DifferentialGeometry.Geometry.Connection.rm04OutputSkewAt_of_leviCivita_realizes
      (I := I) (g := S.base.metric t)
      (Rm04 := S.base.rm04 t) (hRm04 := hRm04))
    (DifferentialGeometry.Geometry.Connection.rm04InputSkewAt_of_leviCivita_realizes
      (I := I) (g := S.base.metric t)
      (Rm04 := S.base.rm04 t) (hRm04 := hRm04))
    hInvSym

omit [Module.Finite ℝ E] in
theorem riemann_from_ricci_trace
    [FiniteDimensional Real E]
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    [T2Space M]
    (S : SolutionOn (I := I) (M := M) D)
    {t : Real} {x : M}
    {basis : Module.Basis (Fin 3) Real (TangentSpace I x)}
    (horth : DifferentialGeometry.Geometry.Curvature.OrthonormalBasisAt
      (I := I) (S.base.metric t) x basis) :
    DifferentialGeometry.Geometry.Curvature.RiemannFromRicci3DTraceDataAt
      (I := I) (S.base.metric t) (-(S.ricciAt t x))
      (-(S.scalar t x)) (S.base.rm04 t x) basis := by
  have hcov :
      CovariantDerivative.ContMDiffCovariantDerivativeLocally
        (I := I) (E := E) (M := M)
        (DifferentialGeometry.Geometry.Connection.leviCivitaConnectionOfMetric (I := I)
          (S.base.metric t)) (1 : WithTop ℕ∞) :=
    DifferentialGeometry.Geometry.Connection.leviCivitaConnectionOfMetric_contMDiffCovariantDerivativeLocally_one
      (I := I) (M := M) (S.base.metric t)
  have hRm13 :
      DifferentialGeometry.Geometry.Curvature.rm13RealizesConnection (I := I)
        (DifferentialGeometry.Geometry.Connection.leviCivitaConnectionOfMetric (I := I)
        (S.base.metric t)) (S.base.rm13 t) := by
    change DifferentialGeometry.Geometry.Curvature.rm13RealizesConnection (I := I)
      (DifferentialGeometry.Geometry.Connection.leviCivitaConnectionOfMetric (I := I)
        (S.base.metric t)) (metricRm13 (I := I) (M := M) (S.base.metric t))
    rw [show metricRm13 (I := I) (M := M) (S.base.metric t) =
        (metricCurvatureSections (I := I) (M := M) (S.base.metric t)).rm13 by rfl]
    exact (metricCurvatureSections (I := I) (M := M) (S.base.metric t)).rm13Realizes
  have hRm04 :
      DifferentialGeometry.Geometry.Curvature.rm04RealizesConnection (I := I) (S.base.metric t)
        (DifferentialGeometry.Geometry.Connection.leviCivitaConnectionOfMetric (I := I)
          (S.base.metric t)) (S.base.rm04 t) := by
    change DifferentialGeometry.Geometry.Curvature.rm04RealizesConnection (I := I)
      (S.base.metric t)
      (DifferentialGeometry.Geometry.Connection.leviCivitaConnectionOfMetric (I := I)
        (S.base.metric t)) (metricRm04 (I := I) (M := M) (S.base.metric t))
    rw [show metricRm04 (I := I) (M := M) (S.base.metric t) =
        (metricCurvatureSections (I := I) (M := M) (S.base.metric t)).rm04 by rfl]
    exact (metricCurvatureSections (I := I) (M := M) (S.base.metric t)).rm04Realizes
  have hRic13 :
      S.ricciAt t x =
        DifferentialGeometry.Geometry.Curvature.ricciFromRm13At (I := I) (M := M)
          (S.base.rm13 t x) := by
    change metricRicciAt (I := I) (M := M) (S.base.metric t) x =
      DifferentialGeometry.Geometry.Curvature.ricciFromRm13At (I := I) (M := M)
        (metricRm13 (I := I) (M := M) (S.base.metric t) x)
    rw [metricRm13_apply]
    exact metricRicciAt_eq_trace (I := I) (M := M) (S.base.metric t) x
  have hLowerAt :
      DifferentialGeometry.Geometry.Curvature.Rm04LowersRm13At (I := I) (S.base.metric t) x
        (S.base.rm13 t x) (S.base.rm04 t x) :=
    DifferentialGeometry.Geometry.Curvature.rm04LowersRm13At_of_realizes
      (I := I) (g := S.base.metric t)
      (cov := DifferentialGeometry.Geometry.Connection.leviCivitaConnectionOfMetric (I := I)
        (S.base.metric t))
      (Rm13 := S.base.rm13 t) (Rm04 := S.base.rm04 t)
      hRm13 hRm04 x
  have hcurv :
      DifferentialGeometry.Geometry.Curvature.AlgebraicCurvatureSymmetries3
        (DifferentialGeometry.Geometry.Curvature.standardRmCompAt (I := I) basis
          (S.base.rm04 t x)) :=
    DifferentialGeometry.Geometry.Curvature.algebraicCurvatureSymmetries3_standardRmCompAt_of_leviCivita_realizes
      (I := I) (g := S.base.metric t)
      (Rm04 := S.base.rm04 t) (hRm04 := hRm04) basis
  have hRicFirst :
      DifferentialGeometry.Geometry.Curvature.RicciRealizesRm04FirstTraceAt (I := I)
        (S.ricciAt t x)
        (S.base.rm04 t x) DifferentialGeometry.Geometry.Curvature.delta3 basis :=
    firstTrace_delta (I := I) (S.base.metric t) horth
      (S.ricciAt t x) (S.base.rm13 t x) (S.base.rm04 t x)
      hRic13 hLowerAt
  have hScalarTrace :
      DifferentialGeometry.Geometry.Curvature.ScalarRealizesRicciTraceAt (I := I) (S.scalar t x)
        (S.ricciAt t x) DifferentialGeometry.Geometry.Curvature.delta3 basis := by
    have htr := scalarTrace_delta (I := I) (S.base.metric t)
      (S.ricciAt t x) horth
    simpa [SolutionOn.scalar_eq_metricTrace] using htr
  exact DifferentialGeometry.Geometry.Curvature.traceDataOfFirst (I := I) (M := M) horth
    hcurv hRicFirst hScalarTrace

omit [Module.Finite ℝ E] in
theorem trace_free_ricci_reaction_relation_of_smooth_solution
    [FiniteDimensional Real E]
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    [CompleteSpace E] [T2Space M]
    (S : SolutionOn (I := I) (M := M) D)
    (hdim : ∀ (_t : Real) (x : M),
      Module.finrank Real (TangentSpace I x) = 3) :
    TraceFreeRicciReactionRelation
      S.scalar (ricciNorm (I := I) S)
      (traceFreeRicciNormSq S.scalar (ricciNorm (I := I) S))
      (cubicQ S.scalar (ricciNorm (I := I) S) (ricciCube (I := I) S))
      (ricciReact (I := I) S) := by
  classical
  intro t x hR
  rcases DifferentialGeometry.Geometry.Curvature.ricciEigen3 (I := I) (S.base.metric t)
      (S.ricciAt t x) (hdim t x) (ricci_is_symmetric (I := I) S t x) with
    ⟨basis, l1, l2, l3, horth, hdiag0⟩
  have hScalarTrace :
      DifferentialGeometry.Geometry.Curvature.ScalarRealizesRicciTraceAt (I := I) (S.scalar t x)
        (S.ricciAt t x) DifferentialGeometry.Geometry.Curvature.delta3 basis := by
    have htr := scalarTrace_delta (I := I) (S.base.metric t)
      (S.ricciAt t x) horth
    simpa [SolutionOn.scalar_eq_metricTrace] using htr
  have hscalar :
      S.scalar t x =
        DifferentialGeometry.Geometry.Curvature.ricciEigenScalar3 l1 l2 l3 :=
    scalar_eq_diag (I := I) hScalarTrace hdiag0
  have hdiag :
      DifferentialGeometry.Geometry.Curvature.RicciDiagAt (I := I) (S.ricciAt t x)
        (S.scalar t x) l1 l2 l3 basis := by
    exact ⟨hscalar, hdiag0.2⟩
  have hcube :
      ricciCube (I := I) S t x =
        DifferentialGeometry.Geometry.Curvature.ricciEigenTraceCube3 l1 l2 l3 :=
    ricciCubeInv_diag (I := I) (S.base.metric t) horth hdiag0
  have hrel := trace_free_ricci_reaction_relation_of_trace_data (I := I) (g := S.base.metric t)
    (Ric := S.ricciAt t x) (Rm04 := S.base.rm04 t x)
    (basis := basis) (riemann_from_ricci_trace (I := I) S horth) hdiag hcube hR
  have hinv :
      MetricInverseInBasis (I := I) (S.base.metric t) x basis
        DifferentialGeometry.Geometry.Curvature.delta3 :=
    DifferentialGeometry.Geometry.Curvature.orthonormal_invBasis3 (I := I) (S.base.metric t) basis
      horth
  have hnorm :
      ricciNormAt (I := I) (S.base.ricciAt t x) basis =
        ricciNorm (I := I) S t x := by
    simpa [ricciNorm, SolutionOn.ricci, SolutionOn.ricciAt] using
      (ricciNorm_inner (I := I) (S.base.metric t)
        (S.base.ricciAt t x) basis hinv)
  have hreact :
      reactAt (I := I) (S.base.ricciAt t x) (S.base.rm04 t x) basis =
        ricciReact (I := I) S t x := by
    simpa [SolutionOn.ricciAt] using
      (reactAt_eq_react (I := I) S horth)
  unfold traceFreeRicciNormSq traceFreeRicciNormSqOf traceFreeRicciNormSqAtOf
  simpa [traceFreeRicciNormSqAt, traceFreeRicciNormSqAtOf, cubicQ,
    SolutionOn.scalar_eq_metricTrace, hnorm, hreact] using hrel

omit [Module.Finite ℝ E] in
theorem ricci_norm_heat_equation_and_laplacian_identity_of_smooth_solution
    [FiniteDimensional Real E]
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    [CompleteSpace E] [SigmaCompactSpace M] [T2Space M]
    (S : SolutionOn (I := I) (M := M) D)
    (_hS : IsSmoothSolutionOn (I := I) (M := M) S) :
    RicciNormHeatEquationOn
      (D := D) (ricciNorm (I := I) S) (ricciNormLap (I := I) S)
      (ricciGradSq (I := I) S) (ricciReact (I := I) S) ∧
    (∀ (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D) x,
      traceFreeRicciNormLaplacian (I := I) S (t : Real) x =
        traceFreeRicciNormSqLaplacian S.scalar
          (fun t x =>
            DifferentialGeometry.Geometry.Curvature.laplacianAt (I := I) (flowG (I := I) S) t
              (S.scalar t) x)
      (scalarGradientNormSq (I := I) S) (ricciNormLap (I := I) S) (t : Real) x) := by
  refine ⟨ricciHeatSmooth (I := I) S _hS, ?_⟩
  intro t x
  have h := trace_free_ricci_norm_sq_laplacian_identity (I := I) S _hS (t : Real) (D.regular_subset t.2) x
  unfold traceFreeRicciNormLaplacian traceFreeRicciNormSqLaplacian
  unfold traceFreeRicciNormSq traceFreeRicciNormSqOf traceFreeRicciNormSqAtOf
  simpa [scalarCurvatureSqLaplacian, scalarGradientNormSq, ricciNormLap,
    flowG] using h

omit [Module.Finite ℝ E] in
theorem trace_free_ricci_norm_laplacian_eq
    [FiniteDimensional Real E]
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    [CompleteSpace E] [SigmaCompactSpace M] [T2Space M]
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSmoothSolutionOn (I := I) (M := M) S) :
    ∀ (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D) x,
      traceFreeRicciNormLaplacian (I := I) S (t : Real) x =
        traceFreeRicciNormSqLaplacian S.scalar
          (fun t x =>
            DifferentialGeometry.Geometry.Curvature.laplacianAt (I := I) (flowG (I := I) S) t
              (S.scalar t) x)
          (scalarGradientNormSq (I := I) S) (ricciNormLap (I := I) S) (t : Real) x :=
  (ricci_norm_heat_equation_and_laplacian_identity_of_smooth_solution (I := I) S hS).2

omit [Module.Finite ℝ E] in
theorem exists_trace_free_ricci_reaction_relation_of_smooth_solution
    [FiniteDimensional Real E]
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    [CompleteSpace E] [SigmaCompactSpace M] [T2Space M]
    (S : SolutionOn (I := I) (M := M) D)
    (_hS : IsSmoothSolutionOn (I := I) (M := M) S)
    (_hdim : ∀ (_t : Real) (x : M),
      Module.finrank Real (TangentSpace I x) = 3) :
    ∃ reaction : Real -> M -> Real,
      RicciNormHeatEquationOn
        (D := D) (ricciNorm (I := I) S) (ricciNormLap (I := I) S)
        (ricciGradSq (I := I) S) reaction ∧
      (∀ (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D) x,
        traceFreeRicciNormLaplacian (I := I) S (t : Real) x =
          traceFreeRicciNormSqLaplacian S.scalar
            (fun t x =>
              DifferentialGeometry.Geometry.Curvature.laplacianAt (I := I) (flowG (I := I) S) t
                (S.scalar t) x)
            (scalarGradientNormSq (I := I) S) (ricciNormLap (I := I) S) (t : Real) x) ∧
      TraceFreeRicciReactionRelation
        S.scalar (ricciNorm (I := I) S)
        (traceFreeRicciNormSq S.scalar (ricciNorm (I := I) S))
        (cubicQ S.scalar (ricciNorm (I := I) S) (ricciCube (I := I) S))
        reaction := by
  rcases ricci_norm_heat_equation_and_laplacian_identity_of_smooth_solution (I := I) S _hS with ⟨hRic, hLap⟩
  exact ⟨ricciReact (I := I) S, hRic, hLap, trace_free_ricci_reaction_relation_of_smooth_solution (I := I) S _hdim⟩

omit [Module.Finite ℝ E] in
theorem exists_trace_free_ricci_norm_sq_heat_equation
    [FiniteDimensional Real E]
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    [CompleteSpace E] [SigmaCompactSpace M] [T2Space M]
    (S : SolutionOn (I := I) (M := M) D)
    (_hS : IsSmoothSolutionOn (I := I) (M := M) S)
    (_hdim : ∀ (_t : Real) (x : M),
      Module.finrank Real (TangentSpace I x) = 3) :
    ∃ (ricciNormLap reaction : Real -> M -> Real),
      RicciNormHeatEquationOn
        (D := D) (ricciNorm (I := I) S) ricciNormLap
        (ricciGradSq (I := I) S) reaction ∧
      (∀ (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D) x,
        traceFreeRicciNormLaplacian (I := I) S (t : Real) x =
          traceFreeRicciNormSqLaplacian S.scalar
            (fun t x =>
              DifferentialGeometry.Geometry.Curvature.laplacianAt (I := I) (flowG (I := I) S) t
                (S.scalar t) x)
            (scalarGradientNormSq (I := I) S) ricciNormLap (t : Real) x) ∧
      TraceFreeRicciReactionRelation
        S.scalar (ricciNorm (I := I) S)
        (traceFreeRicciNormSq S.scalar (ricciNorm (I := I) S))
        (cubicQ S.scalar (ricciNorm (I := I) S) (ricciCube (I := I) S))
        reaction := by
  rcases exists_trace_free_ricci_reaction_relation_of_smooth_solution (I := I) S _hS _hdim with ⟨reaction, hRic, hLap, hRel⟩
  exact ⟨ricciNormLap (I := I) S, reaction, hRic, hLap, hRel⟩

omit [Module.Finite ℝ E] in
theorem trace_free_ricci_norm_sq_heat_equation_of_smooth_solution
    [FiniteDimensional Real E]
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    [CompleteSpace E] [SigmaCompactSpace M] [T2Space M]
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSmoothSolutionOn (I := I) (M := M) S)
    (hdim : ∀ (_t : Real) (x : M),
      Module.finrank Real (TangentSpace I x) = 3) :
    TraceFreeRicciNormSqHeatEquationOn
      (D := D)
      (traceFreeRicciNormSq S.scalar (ricciNorm (I := I) S))
      (traceFreeRicciNormLaplacian (I := I) S)
      (ricciGradSq (I := I) S)
      (scalarGradientNormSq (I := I) S)
      S.scalar
      (ricciNorm (I := I) S)
      (cubicQ S.scalar (ricciNorm (I := I) S) (ricciCube (I := I) S)) := by
  let G : DifferentialGeometry.Geometry.Curvature.MetricConnectionFamily (I := I) (M := M) Real :=
    flowG (I := I) S
  let scalarLap : Real -> M -> Real :=
    fun t x => DifferentialGeometry.Geometry.Curvature.laplacianAt (I := I) G t (S.scalar t) x
  have hmetric : ∀ t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D,
      G.metric (t : Real) = S.family.metric (t : Real) := by
    intro t
    rfl
  have hconnection : ∀ t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D,
      G.connection (t : Real) = S.family.connection (t : Real) := by
    intro t
    rfl
  have hscalar :
      ScalarEvolutionEquationOn (D := D) S.scalar scalarLap
        (ricciNorm (I := I) S) := by
    unfold ricciNorm
    simpa [scalarLap, normSq0S, SolutionOn.ricci] using
      (scalar_evolution_of_smooth_solution
        (I := I) (M := M) S hS G hmetric hconnection)
  have hbridge :
      ∃ (ricciNormLap reaction : Real -> M -> Real),
        RicciNormHeatEquationOn
          (D := D) (ricciNorm (I := I) S) ricciNormLap
          (ricciGradSq (I := I) S) reaction ∧
        (∀ (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D) x,
          traceFreeRicciNormLaplacian (I := I) S (t : Real) x =
            traceFreeRicciNormSqLaplacian S.scalar scalarLap (scalarGradientNormSq (I := I) S) ricciNormLap
              (t : Real) x) ∧
        TraceFreeRicciReactionRelation
          S.scalar (ricciNorm (I := I) S)
          (traceFreeRicciNormSq S.scalar (ricciNorm (I := I) S))
          (cubicQ S.scalar (ricciNorm (I := I) S) (ricciCube (I := I) S))
          reaction := by
    simpa [scalarLap, G] using exists_trace_free_ricci_norm_sq_heat_equation (I := I) S hS hdim
  rcases hbridge with ⟨ricciNormLap, reaction, hRic, hLap, hRel⟩
  have hcore :
      TraceFreeRicciNormSqHeatEquationOn
        (D := D)
        (traceFreeRicciNormSq S.scalar (ricciNorm (I := I) S))
        (traceFreeRicciNormSqLaplacian S.scalar scalarLap (scalarGradientNormSq (I := I) S) ricciNormLap)
        (ricciGradSq (I := I) S)
        (scalarGradientNormSq (I := I) S)
        S.scalar
        (ricciNorm (I := I) S)
        (cubicQ S.scalar (ricciNorm (I := I) S) (ricciCube (I := I) S)) :=
    trace_free_ricci_norm_sq_heat_equation
      (D := D)
      S.scalar scalarLap
      (ricciNorm (I := I) S)
      ricciNormLap
      (ricciGradSq (I := I) S)
      (scalarGradientNormSq (I := I) S)
      (cubicQ S.scalar (ricciNorm (I := I) S) (ricciCube (I := I) S))
      reaction
      hscalar hRic hRel
  intro t x hR
  have hcore' := hcore t x hR
  simpa [hLap t x] using hcore'

omit [Module.Finite ℝ E] in
theorem trace_free_ricci_norm_sq_heat_equation_of_solution
    [FiniteDimensional Real E]
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    [CompleteSpace E] [SigmaCompactSpace M] [T2Space M]
    [I.Boundaryless]
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S)
    (hdim : forall (_t : Real) (x : M),
      Module.finrank Real (TangentSpace I x) = 3) :
    TraceFreeRicciNormSqHeatEquationOn
      (D := D)
      (traceFreeRicciNormSq S.scalar (ricciNorm (I := I) S))
      (traceFreeRicciNormLaplacian (I := I) S)
      (ricciGradSq (I := I) S)
      (scalarGradientNormSq (I := I) S)
      S.scalar
      (ricciNorm (I := I) S)
      (cubicQ S.scalar (ricciNorm (I := I) S) (ricciCube (I := I) S)) := by
  exact trace_free_ricci_norm_sq_heat_equation_of_smooth_solution (I := I) S (smoothOfSolution (I := I) S hS) hdim

omit [Module.Finite ℝ E] in
theorem trace_free_ricci_norm_sq_nonneg
    [FiniteDimensional Real E]
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    [CompleteSpace E] [T2Space M]
    (S : SolutionOn (I := I) (M := M) D)
    (hdim : forall (_t : Real) (x : M),
      Module.finrank Real (TangentSpace I x) = 3) :
    forall t x,
      0 <= traceFreeRicciNormSq S.scalar (ricciNorm (I := I) S) t x := by
  classical
  intro t x
  rcases DifferentialGeometry.Geometry.Curvature.ricciEigen3 (I := I) (S.base.metric t)
      (S.ricciAt t x) (hdim t x) (ricci_is_symmetric (I := I) S t x) with
    ⟨basis, l1, l2, l3, horth, hdiag⟩
  have hscalarTrace :=
    scalarTrace_delta (I := I) (S.base.metric t) (S.ricciAt t x) horth
  have hscalar :
      S.scalar t x = DifferentialGeometry.Geometry.Curvature.ricciEigenScalar3 l1 l2 l3 := by
    calc
      S.scalar t x =
          DifferentialGeometry.Geometry.Operator.metricTracePair0SAt (I := I) (S.family.metric t)
            (S.ricciAt t x) := SolutionOn.scalar_eq_metricTrace (I := I) S t x
      _ = DifferentialGeometry.Geometry.Operator.metricTracePair0SAt (I := I) (S.base.metric t)
            (S.ricciAt t x) := by rfl
      _ = DifferentialGeometry.Geometry.Curvature.ricciEigenScalar3 l1 l2 l3 := by
            exact scalar_eq_diag (I := I) hscalarTrace hdiag
  have hinv :
      MetricInverseInBasis (I := I) (S.base.metric t) x basis
        DifferentialGeometry.Geometry.Curvature.delta3 :=
    DifferentialGeometry.Geometry.Curvature.orthonormal_invBasis3 (I := I) (S.base.metric t)
      basis horth
  have hnorm :
      ricciNorm (I := I) S t x =
        ricciNormAt (I := I) (S.ricciAt t x) basis := by
    calc
      ricciNorm (I := I) S t x =
          normSq0S (I := I) (S.base.metric t) x 2 (S.ricciAt t x) := by
            simp [ricciNorm, SolutionOn.family, SolutionOn.ricci,
              SolutionOn.ricciAt]
      _ = ricciNormAt (I := I) (S.ricciAt t x) basis := by
            exact (ricciNorm_inner (I := I) (S.base.metric t)
              (S.ricciAt t x) basis hinv).symm
  have htf :
      traceFreeRicciNormSq S.scalar (ricciNorm (I := I) S) t x =
        DifferentialGeometry.Geometry.Curvature.tracefreeRicciEigenNormSq3 l1 l2 l3 := by
    rw [traceFreeRicciNormSq, traceFreeRicciNormSqOf, traceFreeRicciNormSqAtOf,
      hscalar, hnorm, ricciNormAt_diag (I := I) hdiag]
    unfold DifferentialGeometry.Geometry.Curvature.tracefreeRicciEigenNormSq3
      DifferentialGeometry.Geometry.Curvature.ricciEigenPairwiseGapSq3
      DifferentialGeometry.Geometry.Curvature.ricciEigenNormSq3
        DifferentialGeometry.Geometry.Curvature.ricciEigenScalar3
    ring
  rw [htf]
  exact DifferentialGeometry.Geometry.Curvature.tracefreeRicciEigenNormSq3_nonneg l1 l2 l3

omit [Module.Finite ℝ E] in
theorem trace_free_ricci_norm_sq_mdifferentiable
    [FiniteDimensional Real E]
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    [CompleteSpace E] [T2Space M]
    [I.Boundaryless]
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S) :
    forall (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D) x,
      MDifferentiableAt I 𝓘(Real, Real)
        (traceFreeRicciNormSq S.scalar (ricciNorm (I := I) S) (t : Real)) x := by
  intro t x
  let hSmooth := smoothOfSolution (I := I) S hS
  have ht : (t : Real) ∈ D.carrier := D.regular_subset t.2
  unfold traceFreeRicciNormSq traceFreeRicciNormSqOf traceFreeRicciNormSqAtOf
  exact (hSmooth.ricciRegular.ricci_norm_space (t : Real) ht x).sub
    (hSmooth.scalarRegular.scalar_sq_div_space (t : Real) ht x)

omit [Module.Finite ℝ E] in
theorem gradient_trace_free_ricci_norm_sq
    [FiniteDimensional Real E]
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    [CompleteSpace E] [T2Space M]
    [I.Boundaryless]
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S) :
    forall (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D) x,
      MDiffAt (T% fun y : M =>
        DifferentialGeometry.Geometry.Operator.gradientFun (I := I)
          ((flowG (I := I) S).metric (t : Real))
          (traceFreeRicciNormSq S.scalar (ricciNorm (I := I) S) (t : Real)) y) x := by
  intro t x
  let hSmooth := smoothOfSolution (I := I) S hS
  have ht : (t : Real) ∈ D.carrier := D.regular_subset t.2
  let f : M -> Real := ricciNorm (I := I) S (t : Real)
  let h : M -> Real := fun y : M => S.scalar (t : Real) y ^ 2 / 3
  have hgrad_eq :
      (fun y : M =>
        DifferentialGeometry.Geometry.Operator.gradientFun (I := I)
          ((flowG (I := I) S).metric (t : Real))
          (traceFreeRicciNormSq S.scalar (ricciNorm (I := I) S) (t : Real)) y) =
        fun y : M =>
          DifferentialGeometry.Geometry.Operator.gradientFun (I := I)
            ((flowG (I := I) S).metric (t : Real)) f y -
          DifferentialGeometry.Geometry.Operator.gradientFun (I := I)
            ((flowG (I := I) S).metric (t : Real)) h y := by
    funext y
    unfold traceFreeRicciNormSq traceFreeRicciNormSqOf traceFreeRicciNormSqAtOf
    dsimp [f, h]
    exact DifferentialGeometry.Geometry.Operator.gradientFun_sub (I := I)
      ((flowG (I := I) S).metric (t : Real))
      (hSmooth.ricciRegular.ricci_norm_space (t : Real) ht y)
      (hSmooth.scalarRegular.scalar_sq_div_space (t : Real) ht y)
  have hnormGrad : MDiffAt (T% fun y : M =>
      DifferentialGeometry.Geometry.Operator.gradientFun (I := I)
        ((flowG (I := I) S).metric (t : Real)) f y) x := by
    simpa [f, flowG, SolutionOn.family] using
      hSmooth.ricciRegular.ricci_norm_grad (t : Real) ht x
  have hthirdGrad : MDiffAt (T% fun y : M =>
      DifferentialGeometry.Geometry.Operator.gradientFun (I := I)
        ((flowG (I := I) S).metric (t : Real)) h y) x := by
    simpa [h, flowG, SolutionOn.family] using
      hSmooth.scalarRegular.scalar_sq_div_grad (t : Real) ht x
  have hcombined : MDiffAt (T% fun y : M =>
      DifferentialGeometry.Geometry.Operator.gradientFun (I := I)
        ((flowG (I := I) S).metric (t : Real)) f y -
      DifferentialGeometry.Geometry.Operator.gradientFun (I := I)
        ((flowG (I := I) S).metric (t : Real)) h y) x := by
    exact mdifferentiableAt_sub_section hnormGrad hthirdGrad
  have hsection_eq :
      (T% fun y : M =>
        DifferentialGeometry.Geometry.Operator.gradientFun (I := I)
          ((flowG (I := I) S).metric (t : Real))
          (traceFreeRicciNormSq S.scalar (ricciNorm (I := I) S) (t : Real)) y) =
        (T% fun y : M =>
          DifferentialGeometry.Geometry.Operator.gradientFun (I := I)
            ((flowG (I := I) S).metric (t : Real)) f y -
          DifferentialGeometry.Geometry.Operator.gradientFun (I := I)
            ((flowG (I := I) S).metric (t : Real)) h y) := by
    funext y
    simpa using congrFun hgrad_eq y
  rw [hsection_eq]
  exact hcombined

omit [Module.Finite ℝ E] in
theorem gradient_scalar_rpow
    [FiniteDimensional Real E]
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    [CompleteSpace E] [T2Space M]
    [I.Boundaryless]
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S)
    (epsilon : Real)
    (hscalar : forall (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D)
      x,
      0 < S.scalar (t : Real) x) :
    forall (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D) y,
      MDiffAt (T% fun z : M =>
        DifferentialGeometry.Geometry.Operator.gradientFun (I := I)
          ((flowG (I := I) S).metric (t : Real))
          (fun w : M => S.scalar (t : Real) w ^ (-(2 - epsilon))) z) y := by
  intro t y
  let hSmooth := smoothOfSolution (I := I) S hS
  have ht : (t : Real) ∈ D.carrier := D.regular_subset t.2
  let p : Real := -(2 - epsilon)
  let f : M -> Real := S.scalar (t : Real)
  let coeff : M -> Real := fun z : M => p * f z ^ (p - 1)
  have hcoeff : MDifferentiableAt I 𝓘(Real, Real) coeff y := by
    have hp :
        MDifferentiableAt I 𝓘(Real, Real)
          (fun z : M => f z ^ (p - 1)) y :=
      DifferentialGeometry.Geometry.Operator.mdifferentiableAt_rpow (I := I) (p - 1)
        (hSmooth.scalarRegular.scalar_space (t : Real) ht y)
        (hscalar t y)
    dsimp [coeff, p]
    dsimp [p] at hp
    exact mdifferentiableAt_const.mul hp
  have hgrad_eq :
      (fun z : M =>
        DifferentialGeometry.Geometry.Operator.gradientFun (I := I)
          ((flowG (I := I) S).metric (t : Real))
          (fun w : M => S.scalar (t : Real) w ^ (-(2 - epsilon))) z) =
        coeff • fun z : M =>
          DifferentialGeometry.Geometry.Operator.gradientFun (I := I)
            ((flowG (I := I) S).metric (t : Real)) f z := by
    funext z
    simpa [p, f, coeff] using
      DifferentialGeometry.Geometry.Operator.gradientFun_rpow (I := I)
        ((flowG (I := I) S).metric (t : Real))
        (p := p)
        (hSmooth.scalarRegular.scalar_space (t : Real) ht z)
        (hscalar t z)
  have hscalarGrad : MDiffAt (T% fun z : M =>
      DifferentialGeometry.Geometry.Operator.gradientFun (I := I)
        ((flowG (I := I) S).metric (t : Real)) f z) y := by
    simpa [f, flowG, SolutionOn.family] using
      hSmooth.scalarRegular.scalar_grad (t : Real) ht y
  have hsmul : MDiffAt (T% (coeff • fun z : M =>
      DifferentialGeometry.Geometry.Operator.gradientFun (I := I)
        ((flowG (I := I) S).metric (t : Real)) f z)) y := by
    exact hcoeff.smul_section hscalarGrad
  have hsection_eq :
      (T% fun z : M =>
        DifferentialGeometry.Geometry.Operator.gradientFun (I := I)
          ((flowG (I := I) S).metric (t : Real))
          (fun w : M => S.scalar (t : Real) w ^ (-(2 - epsilon))) z) =
        (T% (coeff • fun z : M =>
          DifferentialGeometry.Geometry.Operator.gradientFun (I := I)
            ((flowG (I := I) S).metric (t : Real)) f z)) := by
    funext z
    simpa using congrFun hgrad_eq z
  rw [hsection_eq]
  exact hsmul

omit [Module.Finite ℝ E] in
theorem pinch_quotient_evolution_of_solution_components
    [FiniteDimensional Real E]
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    [CompleteSpace E] [SigmaCompactSpace M] [T2Space M]
    [I.Boundaryless]
    [VectorBundle Real E (TangentSpace I : M -> Type _)]
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S)
    (hdim : forall (_t : Real) (x : M),
      Module.finrank Real (TangentSpace I x) = 3)
    (epsilon : Real)
    (hscalar : forall (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D)
      x,
      0 < S.scalar (t : Real) x) :
    forall (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D) (x : M),
      HasDerivWithinAt
        (fun s : Real =>
          quotField (M := M)
            (traceFreeRicciNormSq S.scalar (ricciNorm (I := I) S))
            S.scalar (1 : Real) (2 - epsilon) s x)
        (quotLap (I := I) (flowG (I := I) S)
            (traceFreeRicciNormSq S.scalar (ricciNorm (I := I) S))
            S.scalar (1 : Real) (2 - epsilon) (t : Real) x +
          pinchEvolutionRHS (I := I) (flowG (I := I) S)
            S.scalar (ricciNorm (I := I) S) (scalarGradientNormSq (I := I) S)
            (ricciGradientCouplingNormSq (I := I) S)
            (cubicQ S.scalar (ricciNorm (I := I) S)
              (ricciCube (I := I) S))
            epsilon (t : Real) x)
        D.carrier
        (t : Real) := by
  classical
  let scalarLap : Real -> M -> Real :=
    fun t x =>
      DifferentialGeometry.Geometry.Curvature.laplacianAt (I := I) (flowG (I := I) S) t
        (S.scalar t) x
  have hscalarHeat :
      ScalarEvolutionEquationOn (D := D) S.scalar scalarLap
        (ricciNorm (I := I) S) := by
    intro t x
    have h := scalarEvolution_of_isSolution (I := I) S hS (flowG (I := I) S)
      (by intro t; rfl) (by intro t; rfl) t x
    simpa [scalarLap, ricciNorm, flowG] using h
  have hSmooth := smoothOfSolution (I := I) S hS
  have htfDiff := trace_free_ricci_norm_sq_mdifferentiable (I := I) S hS
  have hscalarDiff :
      forall (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D) x,
        MDifferentiableAt I 𝓘(Real, Real) (S.scalar (t : Real)) x := by
    intro t x
    exact hSmooth.scalarRegular.scalar_space (t : Real)
      (D.regular_subset t.2) x
  have hgradTf := gradient_trace_free_ricci_norm_sq (I := I) S hS
  have hgradScalar :
      forall (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D) x,
        MDiffAt (T% fun y : M =>
          DifferentialGeometry.Geometry.Operator.gradientFun (I := I)
            ((flowG (I := I) S).metric (t : Real))
            (S.scalar (t : Real)) y) x := by
    intro t x
    exact hSmooth.scalarRegular.scalar_grad (t : Real)
      (D.regular_subset t.2) x
  have hgradScalarPow := gradient_scalar_rpow (I := I) S hS epsilon hscalar
  have hsetup : PinchEvolutionOn (I := I) (D := D) (flowG (I := I) S)
      S.scalar (ricciNorm (I := I) S) (ricciGradSq (I := I) S)
      (scalarGradientNormSq (I := I) S)
      (cubicQ S.scalar (ricciNorm (I := I) S) (ricciCube (I := I) S))
      epsilon := by
    refine pinch_quotient_evolution_of_heat_equations (I := I) (G := flowG (I := I) S)
      S.scalar scalarLap (ricciNorm (I := I) S) (traceFreeRicciNormLaplacian (I := I) S)
      (ricciGradSq (I := I) S) (scalarGradientNormSq (I := I) S)
      (cubicQ S.scalar (ricciNorm (I := I) S) (ricciCube (I := I) S))
      epsilon (trace_free_ricci_norm_sq_heat_equation_of_solution (I := I) S hS hdim) hscalarHeat ?_ ?_
      htfDiff hscalarDiff hscalar hgradTf hgradScalar
      hgradScalarPow
    · intro t x
      rfl
    · intro t x
      rfl
  exact pinch_quotient_evolution_of_solution_sections (I := I) S epsilon hsetup hscalar htfDiff
    hscalarDiff

end DifferentialGeometry.PDE.RicciFlow
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Preservation/Pinching/Evolution/Solution.lean ======
