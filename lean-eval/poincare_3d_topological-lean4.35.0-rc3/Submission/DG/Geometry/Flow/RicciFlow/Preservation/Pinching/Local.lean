-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Flow/RicciFlow/Preservation/Pinching/Estimate/Eigenvalue.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Preservation/Pinching/Evolution/Intrinsic.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Preservation/Pinching/Estimate/Pinching.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Preservation/Pinching/Local.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Flow.RicciFlow.Preservation.Pinching.Evolution.Solution
import Submission.DG.Geometry.Flow.RicciFlow.Preservation.PositiveRicci
import Submission.DG.Analysis.Parabolic.MaximumPrinciple.Scalar.Weak
import Submission.DG.Geometry.Flow.RicciFlow.Preservation.Pinching.Definitions

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Preservation/Pinching/Estimate/Eigenvalue.lean ======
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
variable [SigmaCompactSpace M] [T2Space M]

omit [Module.Finite ℝ E] [IsManifold I 1 M] [SigmaCompactSpace M] [T2Space M] in
theorem pinchEigen3Unordered_of_ricci_nonneg_and_shifted_pinch
    {g : SmoothRiemannianMetric I M}
    {x : M}
    {Ric : DifferentialGeometry.Geometry.Curvature.Tensor02At (I := I) (M := M) x}
    {scalar delta l1 l2 l3 : Real}
    {basis : Module.Basis (Fin 3) Real (TangentSpace I x)}
    (horth : DifferentialGeometry.Geometry.Curvature.OrthonormalBasisAt (I := I) g x basis)
    (hdiag : DifferentialGeometry.Geometry.Curvature.RicciDiagAt
      (I := I) Ric scalar l1 l2 l3 basis)
    (hnonneg : DifferentialGeometry.Geometry.Curvature.RicciNonnegAt (I := I) Ric)
    (hpinch : ∀ v : TangentSpace I x,
      0 <= Ric (DifferentialGeometry.Geometry.Curvature.vec2 (I := I) v v)
          - delta * scalar * g.inner x v v)
    (hdelta0 : 0 <= delta) :
    DifferentialGeometry.Geometry.Curvature.PinchEigen3Unordered l1 l2 l3 delta := by
  classical
  have hscalar : scalar = DifferentialGeometry.Geometry.Curvature.ricciEigenScalar3 l1 l2 l3 :=
    hdiag.1
  have h00 :
      Ric (DifferentialGeometry.Geometry.Curvature.vec2 (I := I) (basis 0) (basis 0)) = l1 := by
    simpa [DifferentialGeometry.Geometry.Curvature.ricciCompAt_apply,
      DifferentialGeometry.Geometry.Curvature.ricciDiag3] using
      hdiag.2 0 0
  have h11 :
      Ric (DifferentialGeometry.Geometry.Curvature.vec2 (I := I) (basis 1) (basis 1)) = l2 := by
    simpa [DifferentialGeometry.Geometry.Curvature.ricciCompAt_apply,
      DifferentialGeometry.Geometry.Curvature.ricciDiag3] using
      hdiag.2 1 1
  have h22 :
      Ric (DifferentialGeometry.Geometry.Curvature.vec2 (I := I) (basis 2) (basis 2)) = l3 := by
    simpa [DifferentialGeometry.Geometry.Curvature.ricciCompAt_apply,
      DifferentialGeometry.Geometry.Curvature.ricciDiag3] using
      hdiag.2 2 2
  have hg00 : g.inner x (basis 0) (basis 0) = 1 := by
    simpa [DifferentialGeometry.Geometry.Curvature.delta3] using horth 0 0
  have hg11 : g.inner x (basis 1) (basis 1) = 1 := by
    simpa [DifferentialGeometry.Geometry.Curvature.delta3] using horth 1 1
  have hg22 : g.inner x (basis 2) (basis 2) = 1 := by
    simpa [DifferentialGeometry.Geometry.Curvature.delta3] using horth 2 2
  have hnonneg1 : 0 <= l1 := by
    simpa [h00] using hnonneg (basis 0)
  have hnonneg2 : 0 <= l2 := by
    simpa [h11] using hnonneg (basis 1)
  have hnonneg3 : 0 <= l3 := by
    simpa [h22] using hnonneg (basis 2)
  have hlower1 : delta * DifferentialGeometry.Geometry.Curvature.ricciEigenScalar3 l1 l2 l3 <=
    l1 := by
    have hpin := hpinch (basis 0)
    rw [h00, hg00, hscalar] at hpin
    nlinarith
  have hlower2 : delta * DifferentialGeometry.Geometry.Curvature.ricciEigenScalar3 l1 l2 l3 <=
    l2 := by
    have hpin := hpinch (basis 1)
    rw [h11, hg11, hscalar] at hpin
    nlinarith
  have hlower3 : delta * DifferentialGeometry.Geometry.Curvature.ricciEigenScalar3 l1 l2 l3 <=
    l3 := by
    have hpin := hpinch (basis 2)
    rw [h22, hg22, hscalar] at hpin
    nlinarith
  exact
    { nonneg1 := hnonneg1
      nonneg2 := hnonneg2
      nonneg3 := hnonneg3
      delta_nonneg := hdelta0
      lower1 := hlower1
      lower2 := hlower2
      lower3 := hlower3 }

omit [Module.Finite ℝ E] in
omit [SigmaCompactSpace M] in
theorem pinchEigen3Unordered_of_pinchTensor_nonneg
    [Module.Finite ℝ E]
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    {delta t : Real} {x : M}
    {l1 l2 l3 : Real}
    {basis : Module.Basis (Fin 3) Real (TangentSpace I x)}
    (horth : DifferentialGeometry.Geometry.Curvature.OrthonormalBasisAt
      (I := I) (S.base.metric t) x basis)
    (hdiag : DifferentialGeometry.Geometry.Curvature.RicciDiagAt
      (I := I) (S.ricciAt t x) (S.scalar t x) l1 l2 l3 basis)
    (hric :
      DifferentialGeometry.PDE.RicciFlow.TwoTensorNonnegativeAt (I := I) (M := M)
        (DifferentialGeometry.PDE.RicciFlow.twoTensorSecToFamily (I := I) (M := M) S.ricci t)
          x)
    (hpinch :
      DifferentialGeometry.PDE.RicciFlow.TwoTensorNonnegativeAt (I := I) (M := M)
        (pinchTensor (I := I) (M := M)
          (fun t : Real => S.base.metric t)
          (DifferentialGeometry.PDE.RicciFlow.twoTensorSecToFamily (I := I) (M := M) S.ricci)
          S.scalar delta t) x)
    (hdelta0 : 0 <= delta) :
    DifferentialGeometry.Geometry.Curvature.PinchEigen3Unordered l1 l2 l3 delta := by
  refine pinchEigen3Unordered_of_ricci_nonneg_and_shifted_pinch
    (I := I) (M := M) horth hdiag ?_ ?_ hdelta0
  · intro v
    simpa [DifferentialGeometry.PDE.RicciFlow.twoTensorSecToFamily, SolutionOn.ricciAt] using
      hric v
  · intro v
    simpa [pinchTensor, DifferentialGeometry.PDE.RicciFlow.twoTensorSecToFamily,
      SolutionOn.ricciAt]
      using hpinch v

omit [Module.Finite ℝ E] in
omit [SigmaCompactSpace M] in
theorem cubic_reaction_sub_pinching_term_nonneg_at
    [Module.Finite ℝ E]
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    {delta epsilon t : Real} {x : M}
    (hdim : Module.finrank Real (TangentSpace I x) = 3)
    (hdelta0 : 0 <= delta)
    (hepsilon : epsilon <= 2 * delta ^ 2)
    (hric :
      DifferentialGeometry.PDE.RicciFlow.TwoTensorNonnegativeAt
        (I := I) (M := M)
        (DifferentialGeometry.PDE.RicciFlow.twoTensorSecToFamily (I := I) (M := M) S.ricci t)
          x)
    (hpinch :
      DifferentialGeometry.PDE.RicciFlow.TwoTensorNonnegativeAt
        (I := I) (M := M)
        (pinchTensor (I := I) (M := M)
          (fun t : Real => S.base.metric t)
          (DifferentialGeometry.PDE.RicciFlow.twoTensorSecToFamily (I := I) (M := M) S.ricci)
          S.scalar delta t) x) :
    0 <=
      cubicQ S.scalar (ricciNorm (I := I) S) (ricciCube (I := I) S) t x
        - epsilon * ricciNorm (I := I) S t x *
          traceFreeRicciNormSq S.scalar (ricciNorm (I := I) S) t x := by
  classical
  rcases DifferentialGeometry.Geometry.Curvature.ricciEigen3 (I := I) (S.base.metric t)
      (S.ricciAt t x) hdim (ricci_is_symmetric (I := I) S t x) with
    ⟨basis, l1, l2, l3, horth, hdiag0⟩
  have hScalarTrace :
      DifferentialGeometry.Geometry.Curvature.ScalarRealizesRicciTraceAt (I := I)
        (S.scalar t x) (S.ricciAt t x) DifferentialGeometry.Geometry.Curvature.delta3 basis := by
    have htr := scalarTrace_delta (I := I) (S.base.metric t)
      (S.ricciAt t x) horth
    simpa [SolutionOn.scalar_eq_metricTrace] using htr
  have hscalar :
      S.scalar t x = DifferentialGeometry.Geometry.Curvature.ricciEigenScalar3 l1 l2 l3 :=
    scalar_eq_diag (I := I) hScalarTrace hdiag0
  have hscalarMetric :
      DifferentialGeometry.Geometry.Operator.metricTracePair0SAt (I := I)
          (S.base.metric t) (S.base.ricciAt t x) =
        DifferentialGeometry.Geometry.Curvature.ricciEigenScalar3 l1 l2 l3 := by
    simpa [SolutionOn.scalar_eq_metricTrace, SolutionOn.ricciAt] using hscalar
  have hdiag :
      DifferentialGeometry.Geometry.Curvature.RicciDiagAt (I := I) (S.ricciAt t x)
        (S.scalar t x) l1 l2 l3 basis := by
    exact ⟨hscalar, hdiag0.2⟩
  have hctx :
      DifferentialGeometry.Geometry.Curvature.PinchEigen3Unordered l1 l2 l3 delta :=
    pinchEigen3Unordered_of_pinchTensor_nonneg
      (I := I) (M := M) S horth hdiag hric hpinch hdelta0
  have hcube :
      ricciCube (I := I) S t x =
        DifferentialGeometry.Geometry.Curvature.ricciEigenTraceCube3 l1 l2 l3 := by
    simpa [ricciCube] using
      (ricciCubeInv_diag (I := I) (S.base.metric t) horth hdiag0)
  have hinv :
      MetricInverseInBasis (I := I) (S.base.metric t) x basis
        DifferentialGeometry.Geometry.Curvature.delta3 :=
    DifferentialGeometry.Geometry.Curvature.orthonormal_invBasis3 (I := I)
      (S.base.metric t) basis horth
  have hnorm :
      ricciNorm (I := I) S t x =
        DifferentialGeometry.Geometry.Curvature.ricciEigenNormSq3 l1 l2 l3 := by
    have hinner :
        ricciNormAt (I := I) (S.ricciAt t x) basis =
          ricciNorm (I := I) S t x := by
      simpa [ricciNorm, SolutionOn.ricci, SolutionOn.ricciAt] using
        (ricciNorm_inner (I := I) (S.base.metric t)
          (S.ricciAt t x) basis hinv)
    have hdiagNorm :
        ricciNormAt (I := I) (S.ricciAt t x) basis =
          DifferentialGeometry.Geometry.Curvature.ricciEigenNormSq3 l1 l2 l3 :=
      ricciNormAt_diag (I := I) hdiag0
    rw [← hinner]
    exact hdiagNorm
  have hq :=
    DifferentialGeometry.Geometry.Curvature.PinchEigen3Unordered.q_sub_nonneg hctx hepsilon
  have hq_fields :
      0 <=
        cubicQAt
            (DifferentialGeometry.Geometry.Curvature.ricciEigenScalar3 l1 l2 l3)
            (DifferentialGeometry.Geometry.Curvature.ricciEigenNormSq3 l1 l2 l3)
            (DifferentialGeometry.Geometry.Curvature.ricciEigenTraceCube3 l1 l2 l3) -
          epsilon * DifferentialGeometry.Geometry.Curvature.ricciEigenNormSq3 l1 l2 l3 *
            traceFreeRicciNormSqAt
              (DifferentialGeometry.Geometry.Curvature.ricciEigenScalar3 l1 l2 l3)
              (DifferentialGeometry.Geometry.Curvature.ricciEigenNormSq3 l1 l2 l3) := by
    simpa [cubicQ_eigen, trace_free_ricci_norm_sq_eigenvalues] using hq
  simpa [cubicQ, traceFreeRicciNormSq, traceFreeRicciNormSqOf,
    traceFreeRicciNormSqAtOf, SolutionOn.scalar_eq_metricTrace,
    hscalarMetric, hnorm, hcube] using hq_fields

end DifferentialGeometry.PDE.RicciFlow
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Preservation/Pinching/Estimate/Eigenvalue.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Preservation/Pinching/Evolution/Intrinsic.lean ======
section

open DifferentialGeometry.Geometry.Curvature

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

omit [Module.Finite ℝ E] in
theorem pinch_quotient_evolution_of_solution
    [Module.Finite ℝ E]
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    [CompleteSpace E] [SigmaCompactSpace M] [T2Space M]
    [I.Boundaryless]
    [VectorBundle Real E (TangentSpace I : M -> Type _)]
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S)
    (hdim : forall (_t : Real) (x : M),
      Module.finrank Real (TangentSpace I x) = 3)
    {epsilon : Real}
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
  exact pinch_quotient_evolution_of_solution_components (I := I) S hS hdim epsilon hscalar

omit [Module.Finite ℝ E] in
theorem trace_free_ricci_norm_sq_heat_equation_of_diagonal_frame_components
    [Module.Finite ℝ E]
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    [CompleteSpace E] (S : SolutionOn (I := I) (M := M) D)
    (Rm04 : Real -> DifferentialGeometry.Geometry.Curvature.Tensor04Section (I := I) (M := M))
    (gInv : Real -> DifferentialGeometry.Geometry.Curvature.InverseMetricComponents M (Fin 3))
    (frame : Fin 3 -> (x : M) -> TangentSpace I x)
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
    (hscalar : ∀ t x,
      scalar t x =
        DifferentialGeometry.Geometry.Curvature.ricciEigenScalar3 (l1 t x) (l2 t x) (l3 t x))
    (hcube : ∀ t x,
      ricciTraceCube t x =
        DifferentialGeometry.Geometry.Curvature.ricciEigenTraceCube3 (l1 t x) (l2 t x) (l3 t x))
    (hInv : ∀ (t : Real) (x : M) (i j : Fin 3),
      gInv t x i j = DifferentialGeometry.Geometry.Curvature.delta3 i j)
    (hRic : ∀ (t : Real) (x : M) (i j : Fin 3),
      ricciCompInFrame (I := I) S frame t x i j =
        DifferentialGeometry.Geometry.Curvature.ricciDiag3 (l1 t x) (l2 t x) (l3 t x) i j)
    (hRm : ∀ (t : Real) (x : M) (i j k l : Fin 3),
      DifferentialGeometry.Geometry.Curvature.rm04Comp (I := I) (Rm04 t) frame x i k j l =
        DifferentialGeometry.Geometry.Curvature.standardRmDiag3 (-(l1 t x)) (-(l2 t x)) (-(l3 t x))
          i k j l) :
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
  have hRicSym : ∀ t x i j,
      ricciCompInFrame (I := I) S frame t x i j =
        ricciCompInFrame (I := I) S frame t x j i := by
    intro t x i j
    rw [hRic t x i j, hRic t x j i]
    fin_cases i <;> fin_cases j <;> simp [DifferentialGeometry.Geometry.Curvature.ricciDiag3]
  exact trace_free_ricci_norm_sq_heat_equation_of_frame_evolution
    (I := I) S Rm04 gInv frame roughLapRic ricciNormLap nablaRic
    scalar scalarLap gradScalarNormSq
    (cubicQ scalar (ricciNormSqInFrame (I := I) S gInv frame)
      ricciTraceCube)
    hscalarHeat h_inv h_ricci hInvSym hRicSym h_lap
    (trace_free_ricci_reaction_relation_of_diagonal_frame_components (I := I) S Rm04 gInv frame scalar ricciTraceCube
      l1 l2 l3 hscalar hcube hInv hRic hRm)

omit [Module.Finite ℝ E] in
theorem trace_free_ricci_norm_sq_heat_equation_of_curvature_trace
    [Module.Finite ℝ E]
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    [CompleteSpace E] (S : SolutionOn (I := I) (M := M) D)
    (Rm04 : Real -> DifferentialGeometry.Geometry.Curvature.Tensor04Section (I := I) (M := M))
    (gInv : Real -> DifferentialGeometry.Geometry.Curvature.InverseMetricComponents M (Fin 3))
    (frame : Fin 3 -> (x : M) -> TangentSpace I x)
    (basis : (t : Real) -> (x : M) ->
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
    (hbasis : ∀ (t : Real) (x : M) (i : Fin 3),
      basis t x i = frame i x)
    (htrace : ∀ (t : Real) (x : M),
      DifferentialGeometry.Geometry.Curvature.RiemannFromRicci3DTraceDataAt
        (I := I) (S.base.metric t) (-(S.ricciAt t x))
        (-(scalar t x)) (Rm04 t x) (basis t x))
    (hscalar : ∀ t x,
      scalar t x =
        DifferentialGeometry.Geometry.Curvature.ricciEigenScalar3 (l1 t x) (l2 t x) (l3 t x))
    (hcube : ∀ t x,
      ricciTraceCube t x =
        DifferentialGeometry.Geometry.Curvature.ricciEigenTraceCube3 (l1 t x) (l2 t x) (l3 t x))
    (hInv : ∀ (t : Real) (x : M) (i j : Fin 3),
      gInv t x i j = DifferentialGeometry.Geometry.Curvature.delta3 i j)
    (hRic : ∀ (t : Real) (x : M) (i j : Fin 3),
      ricciCompInFrame (I := I) S frame t x i j =
        DifferentialGeometry.Geometry.Curvature.ricciDiag3 (l1 t x) (l2 t x) (l3 t x) i j) :
    TraceFreeRicciNormSqHeatEquationOn
      (D := D)
      (traceFreeRicciNormSq scalar (ricciNormSqInFrame (I := I) S gInv frame))
      (traceFreeRicciNormSqLaplacian scalar scalarLap gradScalarNormSq ricciNormLap)
      (nablaRicciNormSqInFrame (M := M) nablaRic gInv)
      gradScalarNormSq scalar
      (ricciNormSqInFrame (I := I) S gInv frame)
      (cubicQ scalar (ricciNormSqInFrame (I := I) S gInv frame)
        ricciTraceCube) := by
  have hRel :=
    trace_free_ricci_reaction_relation_of_curvature_trace (I := I) S Rm04 gInv frame basis scalar ricciTraceCube
      l1 l2 l3 hbasis htrace hscalar hcube hInv hRic
  exact trace_free_ricci_norm_sq_heat_equation_of_frame_evolution
    (I := I) S Rm04 gInv frame roughLapRic ricciNormLap nablaRic
    scalar scalarLap gradScalarNormSq
    (cubicQ scalar (ricciNormSqInFrame (I := I) S gInv frame)
      ricciTraceCube)
    hscalarHeat h_inv h_ricci
    (by
      intro t x i j
      rw [hInv t x i j, hInv t x j i]
      fin_cases i <;> fin_cases j <;> simp [DifferentialGeometry.Geometry.Curvature.delta3])
    (by
      intro t x i j
      rw [hRic t x i j, hRic t x j i]
      fin_cases i <;> fin_cases j <;> simp [DifferentialGeometry.Geometry.Curvature.ricciDiag3])
    h_lap hRel

omit [Module.Finite ℝ E] in
theorem trace_free_ricci_norm_sq_heat_equation_of_first_trace_frame
    [Module.Finite ℝ E]
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    [CompleteSpace E] (S : SolutionOn (I := I) (M := M) D)
    (Rm04 : Real -> DifferentialGeometry.Geometry.Curvature.Tensor04Section (I := I) (M := M))
    (gInv : Real -> DifferentialGeometry.Geometry.Curvature.InverseMetricComponents M (Fin 3))
    (frame : Fin 3 -> (x : M) -> TangentSpace I x)
    (basis : (t : Real) -> (x : M) ->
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
    (hbasis : ∀ (t : Real) (x : M) (i : Fin 3),
      basis t x i = frame i x)
    (horth : ∀ (t : Real) (x : M),
      DifferentialGeometry.Geometry.Curvature.OrthonormalBasisAt
        (I := I) (S.base.metric t) x (basis t x))
    (hcurv : ∀ (t : Real) (x : M),
      DifferentialGeometry.Geometry.Curvature.AlgebraicCurvatureSymmetries3
        (DifferentialGeometry.Geometry.Curvature.standardRmCompAt (I := I) (basis t x) (Rm04 t x)))
    (hRicTrace : ∀ (t : Real) (x : M),
      DifferentialGeometry.Geometry.Curvature.RicciRealizesRm04FirstTraceAt
        (I := I) (S.ricciAt t x) (Rm04 t x) DifferentialGeometry.Geometry.Curvature.delta3
        (basis t x))
    (hScalarTrace : ∀ (t : Real) (x : M),
      DifferentialGeometry.Geometry.Curvature.ScalarRealizesRicciTraceAt
        (I := I) (scalar t x) (S.ricciAt t x) DifferentialGeometry.Geometry.Curvature.delta3
        (basis t x))
    (hscalar : ∀ t x,
      scalar t x =
        DifferentialGeometry.Geometry.Curvature.ricciEigenScalar3 (l1 t x) (l2 t x) (l3 t x))
    (hcube : ∀ t x,
      ricciTraceCube t x =
        DifferentialGeometry.Geometry.Curvature.ricciEigenTraceCube3 (l1 t x) (l2 t x) (l3 t x))
    (hInv : ∀ (t : Real) (x : M) (i j : Fin 3),
      gInv t x i j = DifferentialGeometry.Geometry.Curvature.delta3 i j)
    (hRic : ∀ (t : Real) (x : M) (i j : Fin 3),
      ricciCompInFrame (I := I) S frame t x i j =
        DifferentialGeometry.Geometry.Curvature.ricciDiag3 (l1 t x) (l2 t x) (l3 t x) i j) :
    TraceFreeRicciNormSqHeatEquationOn
      (D := D)
      (traceFreeRicciNormSq scalar (ricciNormSqInFrame (I := I) S gInv frame))
      (traceFreeRicciNormSqLaplacian scalar scalarLap gradScalarNormSq ricciNormLap)
      (nablaRicciNormSqInFrame (M := M) nablaRic gInv)
      gradScalarNormSq scalar
      (ricciNormSqInFrame (I := I) S gInv frame)
      (cubicQ scalar (ricciNormSqInFrame (I := I) S gInv frame)
        ricciTraceCube) := by
  have hRel :=
    trace_free_ricci_reaction_relation_of_first_trace_frame (I := I) S Rm04 gInv frame basis scalar ricciTraceCube
      l1 l2 l3 hbasis horth hcurv hRicTrace hScalarTrace hscalar hcube hInv hRic
  exact trace_free_ricci_norm_sq_heat_equation_of_frame_evolution
    (I := I) S Rm04 gInv frame roughLapRic ricciNormLap nablaRic
    scalar scalarLap gradScalarNormSq
    (cubicQ scalar (ricciNormSqInFrame (I := I) S gInv frame)
      ricciTraceCube)
    hscalarHeat h_inv h_ricci
    (by
      intro t x i j
      rw [hInv t x i j, hInv t x j i]
      fin_cases i <;> fin_cases j <;> simp [DifferentialGeometry.Geometry.Curvature.delta3])
    (by
      intro t x i j
      rw [hRic t x i j, hRic t x j i]
      fin_cases i <;> fin_cases j <;> simp [DifferentialGeometry.Geometry.Curvature.ricciDiag3])
    h_lap hRel

end DifferentialGeometry.PDE.RicciFlow
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Preservation/Pinching/Evolution/Intrinsic.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Preservation/Pinching/Estimate/Pinching.lean ======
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

def pinchWeight (scalar : Real -> M -> Real) (epsilon : Real) :
    Real -> M -> Real :=
  fun t x => scalar t x ^ (-epsilon)

def PinchEstimateOn
    (tracefreeRicciNormSq scalar weight : Real -> M -> Real)
    (C : Real) (U : Set Real) : Prop :=
  ∀ t : Real, t ∈ U -> ∀ x : M,
    tracefreeRicciNormSq t x / scalar t x ^ 2 ≤ C * weight t x

def pinchQuotient
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    [T2Space M]
    (S : SolutionOn (I := I) (M := M) D) (epsilon : Real) :
    Real -> M -> Real :=
  quotField (M := M)
    (traceFreeRicciNormSq S.scalar (ricciNorm (I := I) S))
    S.scalar (1 : Real) (2 - epsilon)

def pinchDriftVector
    (G : DifferentialGeometry.Geometry.Curvature.MetricConnectionFamily (I := I) (M := M) Real)
    (scalar : Real -> M -> Real) (epsilon : Real) :
    Real -> (x : M) -> TangentSpace I x :=
  fun t x =>
    (2 * (1 - epsilon) / scalar t x) •
      DifferentialGeometry.Geometry.Curvature.gradientAt (I := I) G t (scalar t) x

omit [Module.Finite ℝ E] [IsManifold I 1 M] in
theorem pinchDriftTerm_eq_inner_drift
    [Module.Finite ℝ E]
    (G : DifferentialGeometry.Geometry.Curvature.MetricConnectionFamily (I := I) (M := M) Real)
    (scalar ricciNormSq : Real -> M -> Real)
    (epsilon t : Real) (x : M) :
    pinchDriftTerm (I := I) G scalar ricciNormSq epsilon t x =
      (G.metric t).inner x
        (pinchDriftVector (I := I) G scalar epsilon t x)
        (DifferentialGeometry.Geometry.Curvature.gradientAt (I := I) G t
          (quotField (M := M) (traceFreeRicciNormSq scalar ricciNormSq)
            scalar (1 : Real) (2 - epsilon) t) x) := by
  simp [pinchDriftTerm, pinchDriftVector]

omit [TopologicalSpace M] in
theorem pinchEstimateOn_of_pinchQuotient_bound
    {tracefreeRicciNormSq scalar : Real -> M -> Real}
    {epsilon C : Real} {U : Set Real}
    (hscalar : ∀ t : Real, t ∈ U -> ∀ x : M, 0 < scalar t x)
    (hP : ∀ t : Real, t ∈ U -> ∀ x : M,
      quotField (M := M) tracefreeRicciNormSq scalar
        (1 : Real) (2 - epsilon) t x ≤ C) :
    PinchEstimateOn (M := M) tracefreeRicciNormSq scalar
      (pinchWeight (M := M) scalar epsilon) C U := by
  intro t ht x
  have hR : 0 < scalar t x := hscalar t ht x
  have hweight_nonneg : 0 <= scalar t x ^ (-epsilon) :=
    le_of_lt (Real.rpow_pos_of_pos hR (-epsilon))
  have hmul :=
    mul_le_mul_of_nonneg_right (hP t ht x) hweight_nonneg
  have hpow :
      scalar t x ^ (-(2 - epsilon)) * scalar t x ^ (-epsilon) =
        scalar t x ^ (-(2 : Real)) := by
    rw [← Real.rpow_add hR]
    ring_nf
  have hneg2 :
      scalar t x ^ (-(2 : Real)) =
        (scalar t x ^ (2 : Real))⁻¹ := by
    exact Real.rpow_neg hR.le (2 : Real)
  have hquot :
      quotField (M := M) tracefreeRicciNormSq scalar
          (1 : Real) (2 - epsilon) t x *
          scalar t x ^ (-epsilon) =
        tracefreeRicciNormSq t x / scalar t x ^ 2 := by
    unfold quotField
    rw [Real.rpow_one, mul_assoc, hpow, hneg2]
    simp [div_eq_mul_inv]
  rw [hquot] at hmul
  unfold pinchWeight
  exact hmul

omit [TopologicalSpace M] in
theorem pinchSquareTerm_nonpos
    (scalar coupleSq : Real -> M -> Real) (epsilon t : Real) (x : M)
    (hR : 0 < scalar t x) (hcouple : 0 <= coupleSq t x) :
    pinchSquareTerm scalar coupleSq epsilon t x <= 0 := by
  have hden : 0 <= scalar t x ^ (4 - epsilon) :=
    le_of_lt (Real.rpow_pos_of_pos hR (4 - epsilon))
  have hcoef : -2 / scalar t x ^ (4 - epsilon) <= 0 :=
    div_nonpos_of_nonpos_of_nonneg (by norm_num) hden
  simpa [pinchSquareTerm] using
    mul_nonpos_of_nonpos_of_nonneg hcoef hcouple

omit [TopologicalSpace M] in
theorem pinchGradTerm_nonpos
    (scalar ricciNormSq gradScalarNormSq : Real -> M -> Real)
    (epsilon t : Real) (x : M)
    (hR : 0 < scalar t x) (heps0 : 0 < epsilon) (heps1 : epsilon < 1)
    (htf : 0 <= traceFreeRicciNormSq scalar ricciNormSq t x)
    (hgrad : 0 <= gradScalarNormSq t x) :
    pinchGradTerm scalar ricciNormSq gradScalarNormSq epsilon t x <= 0 := by
  have hden : 0 <= scalar t x ^ (4 - epsilon) :=
    le_of_lt (Real.rpow_pos_of_pos hR (4 - epsilon))
  have heps_prod : 0 <= epsilon * (1 - epsilon) :=
    mul_nonneg (le_of_lt heps0) (by linarith)
  have hcoef :
      -epsilon * (1 - epsilon) / scalar t x ^ (4 - epsilon) <= 0 := by
    have hneg : -epsilon * (1 - epsilon) <= 0 := by
      nlinarith
    exact div_nonpos_of_nonpos_of_nonneg hneg hden
  have htfgrad :
      0 <= traceFreeRicciNormSq scalar ricciNormSq t x * gradScalarNormSq t x :=
    mul_nonneg htf hgrad
  have hmain :
      (-epsilon * (1 - epsilon) / scalar t x ^ (4 - epsilon)) *
          (traceFreeRicciNormSq scalar ricciNormSq t x * gradScalarNormSq t x) <= 0 :=
    mul_nonpos_of_nonpos_of_nonneg hcoef htfgrad
  have hterm :
      pinchGradTerm scalar ricciNormSq gradScalarNormSq epsilon t x =
        (-epsilon * (1 - epsilon) / scalar t x ^ (4 - epsilon)) *
          (traceFreeRicciNormSq scalar ricciNormSq t x * gradScalarNormSq t x) := by
    simp [pinchGradTerm, mul_assoc]
  rw [hterm]
  exact hmain

omit [TopologicalSpace M] in
theorem pinchReactTerm_nonpos
    (scalar ricciNormSq Q : Real -> M -> Real)
    (epsilon t : Real) (x : M)
    (hR : 0 < scalar t x)
    (hreact :
      0 <= Q t x -
        epsilon * ricciNormSq t x * traceFreeRicciNormSq scalar ricciNormSq t x) :
    pinchReactTerm scalar ricciNormSq Q epsilon t x <= 0 := by
  have hden : 0 <= scalar t x ^ (3 - epsilon) :=
    le_of_lt (Real.rpow_pos_of_pos hR (3 - epsilon))
  have hcoef : -2 / scalar t x ^ (3 - epsilon) <= 0 :=
    div_nonpos_of_nonpos_of_nonneg (by norm_num) hden
  simpa [pinchReactTerm] using
    mul_nonpos_of_nonpos_of_nonneg hcoef hreact

omit [Module.Finite ℝ E] in
theorem cubic_reaction_sub_pinching_term_nonneg
    [Module.Finite ℝ E]
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    [T2Space M]
    (S : SolutionOn (I := I) (M := M) D)
    {T delta epsilon t : Real} {x : M}
    (hdim : ∀ x : M, Module.finrank Real (TangentSpace I x) = 3)
    (hdelta0 : 0 < delta)
    (hepsilon : epsilon <= 2 * delta ^ 2)
    (ht : t ∈ Set.Icc 0 T)
    (hric :
      DifferentialGeometry.PDE.RicciFlow.TwoTensorFamilyNonnegativeOn (I := I) (M := M)
        (DifferentialGeometry.PDE.RicciFlow.twoTensorSecToFamily (I := I) (M := M) S.ricci)
        (Set.Icc 0 T))
    (hpinch :
      PinchPres (I := I) (M := M)
        (fun t : Real => S.base.metric t)
        (DifferentialGeometry.PDE.RicciFlow.twoTensorSecToFamily (I := I) (M := M) S.ricci)
        S.scalar T delta) :
    0 <=
      cubicQ S.scalar (ricciNorm (I := I) S) (ricciCube (I := I) S) t x
        - epsilon * ricciNorm (I := I) S t x *
          traceFreeRicciNormSq S.scalar (ricciNorm (I := I) S) t x := by
  exact cubic_reaction_sub_pinching_term_nonneg_at (I := I) S
    (hdim x) (le_of_lt hdelta0) hepsilon
    (hric t ht x) (hpinch t ht x)

omit [Module.Finite ℝ E] in
theorem scalar_gradient_norm_sq_nonneg
    [Module.Finite ℝ E]
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (t : Real) (x : M) :
    0 <= scalarGradientNormSq (I := I) S t x := by
  let v :=
    DifferentialGeometry.Geometry.Curvature.gradientAt (I := I) (flowG (I := I) S) t (S.scalar t) x
  change 0 <= (S.family.metric t).inner x v v
  by_cases hv : v = 0
  · simp [hv]
  · exact le_of_lt ((S.family.metric t).pos x v hv)

omit [Module.Finite ℝ E] in
theorem ricci_gradient_coupling_norm_sq_nonneg
    [Module.Finite ℝ E]
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    [CompleteSpace E] [T2Space M]
    (S : SolutionOn (I := I) (M := M) D)
    (t : Real) (x : M) :
    0 <= ricciGradientCouplingNormSq (I := I) S t x := by
  simpa [ricciGradientCouplingNormSq, ricciGradCoupleSq, normSq0S, inner0S] using
    (tensor0SMetricData (I := I) (S.family.metric t) x 3).inner_nonneg
      (ricciGradCoupleAt (I := I)
        (S.scalar t x) (S.ricci t x)
        (ricciCovariantDerivativeSection (I := I) S t x)
        (DifferentialGeometry.Geometry.Operator.differential1FormFun (I := I) (S.scalar t) x))

omit [Module.Finite ℝ E] [IsManifold I 1 M] in
theorem pinch_evolution_rhs_le_drift
    [Module.Finite ℝ E]
    (G : DifferentialGeometry.Geometry.Curvature.MetricConnectionFamily (I := I) (M := M) Real)
    (scalar ricciNormSq gradScalarNormSq coupleSq Q : Real -> M -> Real)
    (epsilon t : Real) (x : M)
    (hR : 0 < scalar t x) (heps0 : 0 < epsilon) (heps1 : epsilon < 1)
    (hcouple : 0 <= coupleSq t x)
    (hgrad : 0 <= gradScalarNormSq t x)
    (htf : 0 <= traceFreeRicciNormSq scalar ricciNormSq t x)
    (hreact :
      0 <= Q t x -
        epsilon * ricciNormSq t x * traceFreeRicciNormSq scalar ricciNormSq t x) :
    pinchEvolutionRHS (I := I) G scalar ricciNormSq gradScalarNormSq
        coupleSq Q epsilon t x <=
      pinchDriftTerm (I := I) G scalar ricciNormSq epsilon t x := by
  have hsquare :=
    pinchSquareTerm_nonpos (M := M) scalar coupleSq epsilon t x hR hcouple
  have hgradTerm :=
    pinchGradTerm_nonpos (M := M) scalar ricciNormSq gradScalarNormSq
      epsilon t x hR heps0 heps1 htf hgrad
  have hreactTerm :=
    pinchReactTerm_nonpos (M := M) scalar ricciNormSq Q epsilon t x hR hreact
  unfold pinchEvolutionRHS
  nlinarith

omit [Module.Finite ℝ E] in
theorem pinch_evolution_rhs_le_drift_of_solution
    [Module.Finite ℝ E]
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    [CompleteSpace E] [T2Space M]
    (S : SolutionOn (I := I) (M := M) D)
    {T delta epsilon t : Real} {x : M}
    (hdim : ∀ x : M, Module.finrank Real (TangentSpace I x) = 3)
    (hR : 0 < S.scalar t x)
    (hdelta0 : 0 < delta)
    (heps0 : 0 < epsilon) (heps1 : epsilon < 1)
    (hepsilon : epsilon <= 2 * delta ^ 2)
    (ht : t ∈ Set.Icc 0 T)
    (hric :
      DifferentialGeometry.PDE.RicciFlow.TwoTensorFamilyNonnegativeOn (I := I) (M := M)
        (DifferentialGeometry.PDE.RicciFlow.twoTensorSecToFamily (I := I) (M := M) S.ricci)
        (Set.Icc 0 T))
    (hpinch :
      PinchPres (I := I) (M := M)
        (fun t : Real => S.base.metric t)
        (DifferentialGeometry.PDE.RicciFlow.twoTensorSecToFamily (I := I) (M := M) S.ricci)
        S.scalar T delta) :
    pinchEvolutionRHS (I := I) (flowG (I := I) S)
        S.scalar (ricciNorm (I := I) S) (scalarGradientNormSq (I := I) S)
        (ricciGradientCouplingNormSq (I := I) S)
        (cubicQ S.scalar (ricciNorm (I := I) S) (ricciCube (I := I) S))
        epsilon t x <=
      pinchDriftTerm (I := I) (flowG (I := I) S)
        S.scalar (ricciNorm (I := I) S) epsilon t x := by
  exact pinch_evolution_rhs_le_drift (I := I) (M := M)
    (flowG (I := I) S) S.scalar (ricciNorm (I := I) S)
    (scalarGradientNormSq (I := I) S) (ricciGradientCouplingNormSq (I := I) S)
    (cubicQ S.scalar (ricciNorm (I := I) S) (ricciCube (I := I) S))
    epsilon t x hR heps0 heps1
    (ricci_gradient_coupling_norm_sq_nonneg (I := I) S t x)
    (scalar_gradient_norm_sq_nonneg (I := I) S t x)
    (trace_free_ricci_norm_sq_nonneg (I := I) S (fun tt y => hdim y) t x)
    (cubic_reaction_sub_pinching_term_nonneg (I := I) S hdim hdelta0
      hepsilon ht hric hpinch)

omit [Module.Finite ℝ E] in
theorem pinchQuotient_parabolic_nonpos
    [Module.Finite ℝ E]
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    [CompleteSpace E] [SigmaCompactSpace M] [T2Space M]
    [I.Boundaryless]
    [hVectorBundle : VectorBundle Real E (TangentSpace I : M -> Type _)]
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSmoothSolutionOn (I := I) (M := M) S)
    {omega T delta epsilon : Real} (h0ω : 0 < omega)
    (hD : D = DifferentialGeometry.Geometry.Curvature.RealTimeInterval.closedOpen 0 omega h0ω)
    (hTω : T < omega)
    (hdim : ∀ x : M, Module.finrank Real (TangentSpace I x) = 3)
    (hscalar : ∀ t : Real, t ∈ D.carrier -> ∀ x : M, 0 < S.scalar t x)
    (hdelta0 : 0 < delta)
    (heps0 : 0 < epsilon) (heps1 : epsilon < 1)
    (hepsilon : epsilon <= 2 * delta ^ 2)
    (hric :
      DifferentialGeometry.PDE.RicciFlow.TwoTensorFamilyNonnegativeOn (I := I) (M := M)
        (DifferentialGeometry.PDE.RicciFlow.twoTensorSecToFamily (I := I) (M := M) S.ricci)
        (Set.Icc 0 T))
    (hpinch :
      PinchPres (I := I) (M := M)
        (fun t : Real => S.base.metric t)
        (DifferentialGeometry.PDE.RicciFlow.twoTensorSecToFamily (I := I) (M := M) S.ricci)
        S.scalar T delta) :
    ∀ t : Real, t ∈ Set.Icc 0 T -> 0 < t -> ∀ x : M,
      DifferentialGeometry.Analysis.Parabolic.parabolicOperatorWithDrift (I := I)
        (flowG (I := I) S) T
        (pinchDriftVector (I := I) (flowG (I := I) S) S.scalar epsilon)
        (pinchQuotient (I := I) S epsilon) t x <= 0 := by
  intro t ht htpos x
  have hTpos : 0 < T := lt_of_lt_of_le htpos ht.2
  have htreg : t ∈ D.regular := by
    rw [hD]
    exact ⟨htpos, lt_of_le_of_lt ht.2 hTω⟩
  let τ : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D := ⟨t, htreg⟩
  have hIcc_subset : Set.Icc 0 T ⊆ D.carrier := by
    intro s hs
    rw [hD]
    exact ⟨hs.1, lt_of_le_of_lt hs.2 hTω⟩
  have hderivD :=
    pinch_quotient_evolution_of_solution (I := I) (M := M) (epsilon := epsilon) S hS.isSolution
      (fun _ x => hdim x)
      (fun τ y => hscalar (τ : Real) (D.regular_subset τ.2) y) τ x
  have hderivIcc := hderivD.mono hIcc_subset
  have huniq : UniqueDiffWithinAt Real (Set.Icc 0 T) t :=
    (uniqueDiffOn_Icc hTpos).uniqueDiffWithinAt ht
  have hderiv :
      derivWithin (fun s : Real => pinchQuotient (I := I) S epsilon s x)
          (Set.Icc 0 T) t =
        quotLap (I := I) (flowG (I := I) S)
          (traceFreeRicciNormSq S.scalar (ricciNorm (I := I) S))
          S.scalar (1 : Real) (2 - epsilon) t x +
        pinchEvolutionRHS (I := I) (flowG (I := I) S)
          S.scalar (ricciNorm (I := I) S) (scalarGradientNormSq (I := I) S)
          (ricciGradientCouplingNormSq (I := I) S)
          (cubicQ S.scalar (ricciNorm (I := I) S) (ricciCube (I := I) S))
          epsilon t x := by
    simpa [pinchQuotient, τ] using hderivIcc.derivWithin huniq
  have hheat :
      DifferentialGeometry.Geometry.Curvature.heatOperatorWithDrift (I := I) (flowG (I := I) S) t
          (pinchDriftVector (I := I) (flowG (I := I) S) S.scalar epsilon t)
          (pinchQuotient (I := I) S epsilon t) x =
        quotLap (I := I) (flowG (I := I) S)
          (traceFreeRicciNormSq S.scalar (ricciNorm (I := I) S))
          S.scalar (1 : Real) (2 - epsilon) t x +
        pinchDriftTerm (I := I) (flowG (I := I) S)
          S.scalar (ricciNorm (I := I) S) epsilon t x := by
    unfold DifferentialGeometry.Geometry.Curvature.heatOperatorWithDrift
      DifferentialGeometry.Geometry.Curvature.driftTerm
      pinchQuotient quotLap
    rw [← pinchDriftTerm_eq_inner_drift (I := I) (M := M)
      (flowG (I := I) S) S.scalar (ricciNorm (I := I) S) epsilon t x]
  have hbook :=
    pinch_evolution_rhs_le_drift_of_solution (I := I) (M := M) S hdim
      (hscalar t (hIcc_subset ht) x) hdelta0 heps0 heps1 hepsilon
      ht hric hpinch
  unfold DifferentialGeometry.Analysis.Parabolic.parabolicOperatorWithDrift
  rw [hderiv, hheat]
  linarith

omit [Module.Finite ℝ E] in
theorem pinchQuotient_initial_continuous
    [Module.Finite ℝ E]
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    [CompleteSpace E] [T2Space M]
    [hVectorBundle : VectorBundle Real E (TangentSpace I : M -> Type _)]
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSmoothSolutionOn (I := I) (M := M) S)
    (epsilon : Real)
    (h0D : (0 : Real) ∈ D.carrier)
    (hscalar0 : ∀ x : M, 0 < S.scalar 0 x) :
    Continuous (fun x : M => pinchQuotient (I := I) S epsilon 0 x) := by
  let _ := hVectorBundle
  rw [continuous_iff_continuousAt]
  intro x
  have hnorm : ContinuousAt (fun y : M => ricciNorm (I := I) S 0 y) x :=
    (hS.ricciRegular.ricci_norm_space 0 h0D x).continuousAt
  have hscalarAt : ContinuousAt (fun y : M => S.scalar 0 y) x :=
    (hS.scalarRegular.scalar_space 0 h0D x).continuousAt
  have htf : ContinuousAt
      (fun y : M => traceFreeRicciNormSq S.scalar (ricciNorm (I := I) S) 0 y) x := by
    unfold traceFreeRicciNormSq traceFreeRicciNormSqOf traceFreeRicciNormSqAtOf
    change ContinuousAt ((fun y : M => ricciNorm (I := I) S 0 y) -
      (fun y : M => S.scalar 0 y) ^ 2 * fun _ : M => (3 : ℝ)⁻¹) x
    exact hnorm.sub ((hscalarAt.pow 2).mul continuousAt_const)
  have hpow : ContinuousAt (fun y : M => S.scalar 0 y ^ (-(2 - epsilon))) x :=
    hscalarAt.rpow_const (Or.inl (ne_of_gt (hscalar0 x)))
  unfold pinchQuotient quotField
  simp only [Real.rpow_one]
  refine (htf.mul hpow).congr ?_
  exact Filter.Eventually.of_forall fun _ => rfl

theorem compact_nonneg_upper_bound
    [CompactSpace M] (f : M -> Real) (hf : Continuous f) :
    ∃ C : Real, 0 <= C ∧ ∀ x : M, f x <= C := by
  classical
  by_cases hne : Nonempty M
  · have hcompact : IsCompact (Set.univ : Set M) := isCompact_univ
    rcases hcompact.exists_isMaxOn
        (show (Set.univ : Set M).Nonempty from ⟨Classical.choice hne, trivial⟩)
        hf.continuousOn with
      ⟨x0, _hx0, hmax⟩
    refine ⟨max 0 (f x0), le_max_left _ _, ?_⟩
    intro x
    exact le_trans (hmax trivial) (le_max_right _ _)
  · refine ⟨0, le_rfl, ?_⟩
    intro x
    exact False.elim (hne ⟨x⟩)

omit [Module.Finite ℝ E] in
theorem pinchQuotient_initial_bound
    [Module.Finite ℝ E]
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    [CompleteSpace E] [CompactSpace M] [T2Space M]
    [hVectorBundle : VectorBundle Real E (TangentSpace I : M -> Type _)]
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSmoothSolutionOn (I := I) (M := M) S)
    (epsilon : Real)
    (h0D : (0 : Real) ∈ D.carrier)
    (hscalar0 : ∀ x : M, 0 < S.scalar 0 x) :
    ∃ C : Real,
      0 <= C ∧ ∀ x : M,
        pinchQuotient (I := I) S epsilon 0 x <= C :=
  compact_nonneg_upper_bound (M := M)
    (fun x : M => pinchQuotient (I := I) S epsilon 0 x)
    (pinchQuotient_initial_continuous (I := I) S hS epsilon h0D hscalar0)

private theorem continuousOn_of_restrict
    {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    {s : Set α} {f : α -> β}
    (h : Continuous (s.domRestrict f)) :
    ContinuousOn f s := by
  intro x hx
  exact (continuousWithinAt_iff_continuousAt_domRestrict f hx).mpr h.continuousAt

omit [Module.Finite ℝ E] in
private theorem ricciComp_coordCont
    [Module.Finite ℝ E]
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    [CompleteSpace E] [T2Space M]
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSmoothSolutionOn (I := I) (M := M) S)
    (x0 : M) (i j : DifferentialGeometry.Tensor.Coordinates.CoordinateIdx (𝕜 := Real) E) :
    ContinuousOn
      (fun p : Real × M =>
        ricciCompInFrame (I := I) S
          (DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt (I := I) x0) p.1 p.2 i j)
      (D.carrier ×ˢ DifferentialGeometry.Tensor.Coordinates.coordinateFrameSet (I := I) x0) := by
  classical
  let K : Set Real := D.carrier
  let u : Set M := DifferentialGeometry.Tensor.Coordinates.coordinateFrameSet (I := I) x0
  let frame := DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt (I := I) x0
  let P := {p : Real × M // p ∈ K ×ˢ u}
  have hcomp : Continuous (fun q : P =>
      ricciCompInFrame (I := I) S frame q.1.1 q.1.2 i j) := by
    have hframe_i : Continuous (fun q : P =>
        (⟨q.1.2, frame i q.1.2⟩ : TangentBundle I M)) := by
      have hlocal : ContinuousOn (fun y : M =>
          (⟨y, frame i y⟩ : TangentBundle I M)) u := by
        simpa [frame, u] using
          ((DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt_isLocalFrame (I := I)
            x0).contMDiffOn i).continuousOn
      exact hlocal.comp_continuous
        (continuous_snd.comp continuous_subtype_val) (fun q => q.2.2)
    have hframe_j : Continuous (fun q : P =>
        (⟨q.1.2, frame j q.1.2⟩ : TangentBundle I M)) := by
      have hlocal : ContinuousOn (fun y : M =>
          (⟨y, frame j y⟩ : TangentBundle I M)) u := by
        simpa [frame, u] using
          ((DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt_isLocalFrame (I := I)
            x0).contMDiffOn j).continuousOn
      exact hlocal.comp_continuous
        (continuous_snd.comp continuous_subtype_val) (fun q => q.2.2)
    have hA := hS.ricciRegular.ricciTensorFamilyContinuousOnSet
    have heval :=
      DifferentialGeometry.Geometry.Curvature.tensor0SFamilyContinuousOnSet.eval_continuous
      (I := I) (M := M) (s := 2) (K := K)
      (A := fun t x => S.ricci t x) hA
      (P := P)
      (τ := fun q : P => q.1.1)
      (b := fun q : P => q.1.2)
      (continuous_fst.comp continuous_subtype_val)
      (fun q : P => q.2.1)
      (continuous_snd.comp continuous_subtype_val)
      (v := fun a : Fin 2 => fun q : P =>
        if a = 0 then frame i q.1.2 else frame j q.1.2)
      (by
        intro a
        fin_cases a
        · simpa using hframe_i
        · simpa using hframe_j)
    change Continuous (fun q : P =>
      S.base.ricciAt q.1.1 q.1.2 (fun a : Fin 2 =>
        if a = 0 then frame i q.1.2 else frame j q.1.2))
    exact heval
  simpa [K, u, P, frame] using
    continuousOn_of_restrict
      (s := D.carrier ×ˢ DifferentialGeometry.Tensor.Coordinates.coordinateFrameSet (I := I) x0)
      (f := fun p : Real × M =>
        ricciCompInFrame (I := I) S
          (DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt (I := I) x0) p.1 p.2 i j)
      hcomp

omit [Module.Finite ℝ E] in
private theorem ricciNorm_coordCont
    [Module.Finite ℝ E]
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    [CompleteSpace E] [T2Space M]
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSmoothSolutionOn (I := I) (M := M) S)
    (x0 : M) :
    ContinuousOn (fun p : Real × M => ricciNorm (I := I) S p.1 p.2)
      (D.carrier ×ˢ DifferentialGeometry.Tensor.Coordinates.coordinateFrameSet (I := I) x0) := by
  classical
  let Idx := DifferentialGeometry.Tensor.Coordinates.CoordinateIdx (𝕜 := Real) E
  let frame := DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt (I := I) x0
  let gInv := coordInv (I := I) S x0
  let U := D.carrier ×ˢ DifferentialGeometry.Tensor.Coordinates.coordinateFrameSet (I := I) x0
  have hInv : ∀ i j : Idx,
      ContinuousOn (fun p : Real × M => gInv p.1 p.2 i j) U := by
    intro i j
    simpa [gInv, U] using
      coordInvContOn (I := I) S hS.isSolution x0 i j
  have hRic : ∀ i j : Idx,
      ContinuousOn (fun p : Real × M =>
        ricciCompInFrame (I := I) S frame p.1 p.2 i j) U := by
    intro i j
    simpa [frame, U] using
      ricciComp_coordCont (I := I) S hS x0 i j
  have hRaised : ∀ i j : Idx,
      ContinuousOn (fun p : Real × M =>
        raisedRicciCompInFrame (I := I) S gInv frame p.1 p.2 i j) U := by
    intro i j
    simp only [raisedRicciCompInFrame_apply]
    refine continuousOn_finsetSum _ (fun a _ => ?_)
    refine continuousOn_finsetSum _ (fun b _ => ?_)
    exact ((hInv i a).mul (hInv j b)).mul (hRic a b)
  have hFrameNorm : ContinuousOn (fun p : Real × M =>
      ricciNormSqInFrame (I := I) S gInv frame p.1 p.2) U := by
    simp only [ricciNormSqInFrame_apply]
    refine continuousOn_finsetSum _ (fun i _ => ?_)
    refine continuousOn_finsetSum _ (fun j _ => ?_)
    exact (hRic i j).mul (hRaised i j)
  refine hFrameNorm.congr ?_
  intro p hp
  have hbasis :
      ∀ i : Idx,
        (DifferentialGeometry.Tensor.Coordinates.coordinateFrameAtBasis (I := I) x0 hp.2) i =
          frame i p.2 := by
    intro i
    simp [frame, DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt_basis_apply]
  have hnorm :=
    ricciNormSq_basis (I := I) S gInv frame
      (t := p.1) (x := p.2)
      (basis := DifferentialGeometry.Tensor.Coordinates.coordinateFrameAtBasis (I := I) x0 hp.2)
      (hinv := by
        simpa [gInv, coordInv] using
          DifferentialGeometry.Tensor.Coordinates.gInvBasisAt (I := I) (S.family.metric p.1) x0
            hp.2)
      hbasis
  simpa [ricciNorm, U] using hnorm.symm

omit [Module.Finite ℝ E] in
private theorem ricciNorm_slabCont
    [Module.Finite ℝ E]
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    [CompleteSpace E] [T2Space M]
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSmoothSolutionOn (I := I) (M := M) S)
    {omega T : Real} (h0ω : 0 < omega)
    (hD : D = DifferentialGeometry.Geometry.Curvature.RealTimeInterval.closedOpen 0 omega h0ω)
    (hTω : T < omega) :
    ContinuousOn (fun p : Real × M => ricciNorm (I := I) S p.1 p.2)
      (DifferentialGeometry.Analysis.Parabolic.spacetimeSlab (M := M) T) := by
  classical
  refine continuousOn_of_locally_continuousOn ?_
  intro p hp
  let u : Set (Real × M) :=
    Set.univ ×ˢ DifferentialGeometry.Tensor.Coordinates.coordinateFrameSet (I := I) p.2
  refine ⟨u, ?_, ?_, ?_⟩
  · exact isOpen_univ.prod
      (DifferentialGeometry.Tensor.Coordinates.coordinateFrameSet_open (I := I) p.2)
  · exact ⟨trivial, DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt_mem (I := I) p.2⟩
  · have hlocal := ricciNorm_coordCont (I := I) S hS p.2
    refine hlocal.mono ?_
    intro q hq
    rcases hq with ⟨hslab, _hu_time, hu_space⟩
    have hslab' : q.1 ∈ Set.Icc 0 T ∧ q.2 ∈ (Set.univ : Set M) := by
      simpa [DifferentialGeometry.Analysis.Parabolic.spacetimeSlab] using hslab
    constructor
    · rw [hD]
      exact ⟨hslab'.1.1, lt_of_le_of_lt hslab'.1.2 hTω⟩
    · exact hu_space

omit [Module.Finite ℝ E] in
theorem pinchQuotient_slab_continuous_of_ricciNorm
    [Module.Finite ℝ E]
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    [CompleteSpace E] [T2Space M]
    [hVectorBundle : VectorBundle Real E (TangentSpace I : M -> Type _)]
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSmoothSolutionOn (I := I) (M := M) S)
    {omega T epsilon C : Real} (h0ω : 0 < omega)
    (hD : D = DifferentialGeometry.Geometry.Curvature.RealTimeInterval.closedOpen 0 omega h0ω)
    (hTω : T < omega)
    (hscalar : ∀ t : Real, t ∈ D.carrier -> ∀ x : M, 0 < S.scalar t x)
    (hricciNorm_cont :
      ContinuousOn (fun p : Real × M => ricciNorm (I := I) S p.1 p.2)
        (DifferentialGeometry.Analysis.Parabolic.spacetimeSlab (M := M) T)) :
    ContinuousOn
      (fun p : Real × M => C - pinchQuotient (I := I) S epsilon p.1 p.2)
      (DifferentialGeometry.Analysis.Parabolic.spacetimeSlab (M := M) T) := by
  let _ := hVectorBundle
  have hscalar_cont : ContinuousOn (fun p : Real × M => S.scalar p.1 p.2)
      (DifferentialGeometry.Analysis.Parabolic.spacetimeSlab (M := M) T) := by
    unfold DifferentialGeometry.Analysis.Parabolic.spacetimeSlab
    exact SolutionOn.scalar_continuousOn (I := I) (M := M) S
      hS.scalarSTCont T
      (by
        intro t ht
        rw [hD]
        exact ⟨ht.1, lt_of_le_of_lt ht.2 hTω⟩)
  have hscalar_ne : ∀ p : Real × M, p ∈ DifferentialGeometry.Analysis.Parabolic.spacetimeSlab
    (M := M) T ->
      S.scalar p.1 p.2 ≠ 0 ∨ 0 ≤ -(2 - epsilon) := by
    intro p hp
    have hp' : p.1 ∈ Set.Icc 0 T ∧ p.2 ∈ (Set.univ : Set M) := by
      simpa [DifferentialGeometry.Analysis.Parabolic.spacetimeSlab] using hp
    have hpD : p.1 ∈ D.carrier := by
      rw [hD]
      exact ⟨hp'.1.1, lt_of_le_of_lt hp'.1.2 hTω⟩
    exact Or.inl (ne_of_gt (hscalar p.1 hpD p.2))
  have htf_cont : ContinuousOn
      (fun p : Real × M =>
        traceFreeRicciNormSq S.scalar (ricciNorm (I := I) S) p.1 p.2)
      (DifferentialGeometry.Analysis.Parabolic.spacetimeSlab (M := M) T) := by
    unfold traceFreeRicciNormSq traceFreeRicciNormSqOf traceFreeRicciNormSqAtOf
    change ContinuousOn ((fun p : Real × M => ricciNorm (I := I) S p.1 p.2) -
      (fun p : Real × M => S.scalar p.1 p.2) ^ 2 *
        fun _ : Real × M => (3 : ℝ)⁻¹)
      (DifferentialGeometry.Analysis.Parabolic.spacetimeSlab (M := M) T)
    exact hricciNorm_cont.sub ((hscalar_cont.pow 2).mul continuousOn_const)
  have hpow_cont : ContinuousOn
      (fun p : Real × M => S.scalar p.1 p.2 ^ (-(2 - epsilon)))
      (DifferentialGeometry.Analysis.Parabolic.spacetimeSlab (M := M) T) :=
    hscalar_cont.rpow_const hscalar_ne
  have hquot_cont : ContinuousOn
      (fun p : Real × M => pinchQuotient (I := I) S epsilon p.1 p.2)
      (DifferentialGeometry.Analysis.Parabolic.spacetimeSlab (M := M) T) := by
    unfold pinchQuotient quotField
    simp only [Real.rpow_one]
    refine (htf_cont.mul hpow_cont).congr ?_
    exact fun _ _ => rfl
  exact continuousOn_const.sub hquot_cont

omit [Module.Finite ℝ E] in
theorem pinchQuotient_space_pos
    [Module.Finite ℝ E]
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    [CompleteSpace E] [T2Space M]
    [I.Boundaryless]
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSmoothSolutionOn (I := I) (M := M) S)
    (epsilon : Real)
    (hscalar : ∀ (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D) x,
      0 < S.scalar (t : Real) x) :
    ∀ (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D) x,
      MDifferentiableAt I 𝓘(Real, Real)
        (pinchQuotient (I := I) S epsilon (t : Real)) x := by
  intro t x
  let p : Real := -(2 - epsilon)
  have htf := trace_free_ricci_norm_sq_mdifferentiable (I := I) S hS.isSolution t x
  have ht : (t : Real) ∈ D.carrier := D.regular_subset t.2
  have hscalarDiff :
      MDifferentiableAt I 𝓘(Real, Real) (S.scalar (t : Real)) x :=
    hS.scalarRegular.scalar_space (t : Real) ht x
  have hpow :
      MDifferentiableAt I 𝓘(Real, Real)
        (fun y : M => S.scalar (t : Real) y ^ p) x :=
    DifferentialGeometry.Geometry.Operator.mdifferentiableAt_rpow (I := I) p hscalarDiff
      (hscalar t x)
  have hprod :
      MDifferentiableAt I 𝓘(Real, Real)
        (fun y : M => traceFreeRicciNormSq S.scalar (ricciNorm (I := I) S) (t : Real) y *
          S.scalar (t : Real) y ^ p) x :=
    htf.mul hpow
  convert hprod using 1
  funext y
  simp [pinchQuotient, quotField, p]

omit [Module.Finite ℝ E] in
theorem pinchQuotient_grad_pos
    [Module.Finite ℝ E]
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    [CompleteSpace E] [T2Space M]
    [I.Boundaryless]
    [VectorBundle Real E (TangentSpace I : M -> Type _)]
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSmoothSolutionOn (I := I) (M := M) S)
    (epsilon : Real)
    (hscalar : ∀ (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D) x,
      0 < S.scalar (t : Real) x) :
    ∀ (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D) x,
      MDiffAt (T% fun y : M =>
        DifferentialGeometry.Geometry.Operator.gradientFun (I := I)
          ((flowG (I := I) S).metric (t : Real))
          (pinchQuotient (I := I) S epsilon (t : Real)) y) x := by
  intro t x
  let f : M -> Real := traceFreeRicciNormSq S.scalar (ricciNorm (I := I) S) (t : Real)
  let h : M -> Real := fun y : M => S.scalar (t : Real) y ^ (-(2 - epsilon))
  have hfDiff : ∀ y : M, MDifferentiableAt I 𝓘(Real, Real) f y := by
    intro y
    simpa [f] using trace_free_ricci_norm_sq_mdifferentiable (I := I) S hS.isSolution t y
  have hhDiff : ∀ y : M, MDifferentiableAt I 𝓘(Real, Real) h y := by
    intro y
    have ht : (t : Real) ∈ D.carrier := D.regular_subset t.2
    exact DifferentialGeometry.Geometry.Operator.mdifferentiableAt_rpow (I := I) (-(2 - epsilon))
      (hS.scalarRegular.scalar_space (t : Real) ht y) (hscalar t y)
  have hgradf : MDiffAt (T% fun y : M =>
      DifferentialGeometry.Geometry.Operator.gradientFun (I := I)
        ((flowG (I := I) S).metric (t : Real)) f y) x := by
    simpa [f] using gradient_trace_free_ricci_norm_sq (I := I) S hS.isSolution t x
  have hgradh : MDiffAt (T% fun y : M =>
      DifferentialGeometry.Geometry.Operator.gradientFun (I := I)
        ((flowG (I := I) S).metric (t : Real)) h y) x := by
    simpa [h] using gradient_scalar_rpow (I := I) S hS.isSolution epsilon hscalar t x
  have hterm1 : MDiffAt (T% (f • fun y : M =>
      DifferentialGeometry.Geometry.Operator.gradientFun (I := I)
        ((flowG (I := I) S).metric (t : Real)) h y)) x :=
    (hfDiff x).smul_section hgradh
  have hterm2 : MDiffAt (T% (h • fun y : M =>
      DifferentialGeometry.Geometry.Operator.gradientFun (I := I)
        ((flowG (I := I) S).metric (t : Real)) f y)) x :=
    (hhDiff x).smul_section hgradf
  have hsum : MDiffAt (T% fun y : M =>
      f y • DifferentialGeometry.Geometry.Operator.gradientFun (I := I)
        ((flowG (I := I) S).metric (t : Real)) h y +
      h y • DifferentialGeometry.Geometry.Operator.gradientFun (I := I)
        ((flowG (I := I) S).metric (t : Real)) f y) x :=
    by simpa using mdifferentiableAt_add_section hterm1 hterm2
  have hgrad_eq :
      (T% fun y : M =>
        DifferentialGeometry.Geometry.Operator.gradientFun (I := I)
          ((flowG (I := I) S).metric (t : Real))
          (pinchQuotient (I := I) S epsilon (t : Real)) y) =
      (T% fun y : M =>
        f y • DifferentialGeometry.Geometry.Operator.gradientFun (I := I)
          ((flowG (I := I) S).metric (t : Real)) h y +
        h y • DifferentialGeometry.Geometry.Operator.gradientFun (I := I)
          ((flowG (I := I) S).metric (t : Real)) f y) := by
    have hfun_eq :
        pinchQuotient (I := I) S epsilon (t : Real) =
          fun y : M => f y * h y := by
      funext y
      simp [pinchQuotient, quotField, f, h]
    funext y
    rw [hfun_eq]
    simpa [f, h] using
      DifferentialGeometry.Geometry.Operator.gradientFun_mul (I := I)
        ((flowG (I := I) S).metric (t : Real))
        (hfDiff y) (hhDiff y)
  rw [hgrad_eq]
  exact hsum

omit [Module.Finite ℝ E] in
theorem pinchQuot_slab_bound
    [Module.Finite ℝ E]
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    [CompleteSpace E] [CompactSpace M] [SigmaCompactSpace M] [T2Space M]
    [I.Boundaryless]
    [VectorBundle Real E (TangentSpace I : M -> Type _)]
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSmoothSolutionOn (I := I) (M := M) S)
    {omega T delta epsilon C : Real} (h0ω : 0 < omega)
    (hD : D = DifferentialGeometry.Geometry.Curvature.RealTimeInterval.closedOpen 0 omega h0ω)
    (hTω : T < omega)
    (hdim : ∀ x : M, Module.finrank Real (TangentSpace I x) = 3)
    (hscalar : ∀ t : Real, t ∈ D.carrier -> ∀ x : M, 0 < S.scalar t x)
    (hdelta0 : 0 < delta)
    (heps0 : 0 < epsilon) (heps1 : epsilon < 1)
    (hepsilon : epsilon <= 2 * delta ^ 2)
    (hric :
      DifferentialGeometry.PDE.RicciFlow.TwoTensorFamilyNonnegativeOn (I := I) (M := M)
        (DifferentialGeometry.PDE.RicciFlow.twoTensorSecToFamily (I := I) (M := M) S.ricci)
        (Set.Icc 0 T))
    (hpinch :
      PinchPres (I := I) (M := M)
        (fun t : Real => S.base.metric t)
        (DifferentialGeometry.PDE.RicciFlow.twoTensorSecToFamily (I := I) (M := M) S.ricci)
        S.scalar T delta)
    (hinit : ∀ x : M, pinchQuotient (I := I) S epsilon 0 x <= C)
    (hw_cont : ContinuousOn
      (fun p : Real × M => C - pinchQuotient (I := I) S epsilon p.1 p.2)
      (DifferentialGeometry.Analysis.Parabolic.spacetimeSlab (M := M) T)) :
    ∀ t : Real, t ∈ Set.Icc 0 T -> ∀ x : M,
      pinchQuotient (I := I) S epsilon t x <= C := by
  classical
  have hsub :
      ∀ t : Real, t ∈ Set.Icc 0 T -> 0 < t -> ∀ x : M,
        DifferentialGeometry.Analysis.Parabolic.parabolicOperatorWithDrift (I := I)
          (flowG (I := I) S) T
          (pinchDriftVector (I := I) (flowG (I := I) S) S.scalar epsilon)
          (pinchQuotient (I := I) S epsilon) t x <= 0 :=
    pinchQuotient_parabolic_nonpos (I := I) (M := M) S hS h0ω hD
      hTω hdim hscalar hdelta0 heps0 heps1 hepsilon hric hpinch
  have hw_time : ∀ t : Real, t ∈ Set.Icc 0 T -> 0 < t ->
      ∀ x : M, DifferentiableWithinAt Real
        (fun s : Real => C - pinchQuotient (I := I) S epsilon s x)
        (Set.Icc 0 T) t := by
    intro t ht htpos x
    have hIcc_subset : Set.Icc 0 T ⊆ D.carrier := by
      intro s hs
      rw [hD]
      exact ⟨hs.1, lt_of_le_of_lt hs.2 hTω⟩
    have hTpos : 0 < T := lt_of_lt_of_le htpos ht.2
    have htreg : t ∈ D.regular := by
      rw [hD]
      exact ⟨htpos, lt_of_le_of_lt ht.2 hTω⟩
    let τ : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D := ⟨t, htreg⟩
    have hderivD :=
      pinch_quotient_evolution_of_solution (I := I) (M := M) (epsilon := epsilon) S hS.isSolution
        (fun _ x => hdim x)
        (fun τ y => hscalar (τ : Real) (D.regular_subset τ.2) y) τ x
    have hderivIcc := hderivD.mono hIcc_subset
    have hu :
        DifferentiableWithinAt Real
          (fun s : Real => pinchQuotient (I := I) S epsilon s x)
          (Set.Icc 0 T) t := by
      simpa [pinchQuotient, τ] using hderivIcc.differentiableWithinAt
    exact (differentiableWithinAt_const C).sub hu
  have hw_mdiff : ∀ t : Real, t ∈ Set.Icc 0 T -> 0 < t ->
      ∀ x : M, MDifferentiableAt I 𝓘(Real, Real)
        (fun y : M => C - pinchQuotient (I := I) S epsilon t y) x := by
    intro t ht htpos x
    have htreg : t ∈ D.regular := by
      rw [hD]
      exact ⟨htpos, lt_of_le_of_lt ht.2 hTω⟩
    let τ : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D := ⟨t, htreg⟩
    have hP :=
      pinchQuotient_space_pos (I := I) S hS epsilon
        (fun τ y => hscalar (τ : Real) (D.regular_subset τ.2) y) τ x
    change MDifferentiableAt I 𝓘(Real, Real)
      ((fun _ : M => C) - pinchQuotient (I := I) S epsilon t) x
    simpa only [τ] using mdifferentiableAt_const.sub hP
  have hw_grad : ∀ t : Real, t ∈ Set.Icc 0 T -> 0 < t ->
      ∀ x : M, MDiffAt (T% fun y : M =>
        DifferentialGeometry.Geometry.Operator.gradientFun (I := I) ((flowG (I := I) S).metric t)
          (fun z : M => C - pinchQuotient (I := I) S epsilon t z) y) x := by
    intro t ht htpos x
    have htreg : t ∈ D.regular := by
      rw [hD]
      exact ⟨htpos, lt_of_le_of_lt ht.2 hTω⟩
    let τ : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D := ⟨t, htreg⟩
    have hPgrad :=
      pinchQuotient_grad_pos (I := I) S hS epsilon
        (fun τ y => hscalar (τ : Real) (D.regular_subset τ.2) y) τ x
    have hPdiff : ∀ y : M, MDifferentiableAt I 𝓘(Real, Real)
        (pinchQuotient (I := I) S epsilon t) y := by
      intro y
      simpa [τ] using
        pinchQuotient_space_pos (I := I) S hS epsilon
          (fun τ y => hscalar (τ : Real) (D.regular_subset τ.2) y) τ y
    have hgrad_plain :
        (fun y : M =>
          DifferentialGeometry.Geometry.Operator.gradientFun (I := I)
            ((flowG (I := I) S).metric t)
            (fun z : M => C - pinchQuotient (I := I) S epsilon t z) y) =
        (fun y : M =>
          - DifferentialGeometry.Geometry.Operator.gradientFun (I := I)
            ((flowG (I := I) S).metric t)
            (pinchQuotient (I := I) S epsilon t) y) := by
      funext y
      calc
        DifferentialGeometry.Geometry.Operator.gradientFun (I := I) ((flowG (I := I) S).metric t)
            (fun z : M => C - pinchQuotient (I := I) S epsilon t z) y =
          DifferentialGeometry.Geometry.Operator.gradientFun (I := I)
            ((flowG (I := I) S).metric t)
              (fun _ : M => C) y -
            DifferentialGeometry.Geometry.Operator.gradientFun (I := I)
              ((flowG (I := I) S).metric t)
              (pinchQuotient (I := I) S epsilon t) y := by
            exact DifferentialGeometry.Geometry.Operator.gradientFun_sub (I := I)
              ((flowG (I := I) S).metric t)
              mdifferentiableAt_const (hPdiff y)
        _ = - DifferentialGeometry.Geometry.Operator.gradientFun (I := I)
          ((flowG (I := I) S).metric t)
              (pinchQuotient (I := I) S epsilon t) y := by
            rw [DifferentialGeometry.Geometry.Operator.gradientFun_const]
            simp
    have hgrad_eq :
        (T% fun y : M =>
          DifferentialGeometry.Geometry.Operator.gradientFun (I := I)
            ((flowG (I := I) S).metric t)
            (fun z : M => C - pinchQuotient (I := I) S epsilon t z) y) =
        (T% fun y : M =>
          - DifferentialGeometry.Geometry.Operator.gradientFun (I := I)
            ((flowG (I := I) S).metric t)
            (pinchQuotient (I := I) S epsilon t) y) := by
      funext y
      simpa using congrFun hgrad_plain y
    rw [hgrad_eq]
    simpa [τ] using mdifferentiableAt_neg_section hPgrad
  have hoperator_neg : ∀ t : Real, t ∈ Set.Icc 0 T -> 0 < t ->
      ∀ x : M,
        DifferentialGeometry.Analysis.Parabolic.parabolicOperatorWithDrift (I := I)
          (flowG (I := I) S) T
          (pinchDriftVector (I := I) (flowG (I := I) S) S.scalar epsilon)
          (fun s y => C - pinchQuotient (I := I) S epsilon s y) t x =
        - DifferentialGeometry.Analysis.Parabolic.parabolicOperatorWithDrift (I := I)
          (flowG (I := I) S) T
          (pinchDriftVector (I := I) (flowG (I := I) S) S.scalar epsilon)
          (pinchQuotient (I := I) S epsilon) t x := by
    intro t ht htpos x
    have hTpos : 0 < T := lt_of_lt_of_le htpos ht.2
    have hIcc_subset : Set.Icc 0 T ⊆ D.carrier := by
      intro s hs
      rw [hD]
      exact ⟨hs.1, lt_of_le_of_lt hs.2 hTω⟩
    have htreg : t ∈ D.regular := by
      rw [hD]
      exact ⟨htpos, lt_of_le_of_lt ht.2 hTω⟩
    let τ : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D := ⟨t, htreg⟩
    have hderivD :=
      pinch_quotient_evolution_of_solution (I := I) (M := M) (epsilon := epsilon) S hS.isSolution
        (fun _ x => hdim x)
        (fun τ y => hscalar (τ : Real) (D.regular_subset τ.2) y) τ x
    have hu_time :
        DifferentiableWithinAt Real
          (fun s : Real => pinchQuotient (I := I) S epsilon s x)
          (Set.Icc 0 T) t := by
      simpa [pinchQuotient, τ] using
        (hderivD.mono hIcc_subset).differentiableWithinAt
    have hu_space : ∀ y : M, MDifferentiableAt I 𝓘(Real, Real)
        (pinchQuotient (I := I) S epsilon t) y := by
      intro y
      simpa [τ] using
        pinchQuotient_space_pos (I := I) S hS epsilon
          (fun τ y => hscalar (τ : Real) (D.regular_subset τ.2) y) τ y
    have hu_grad : MDiffAt (T% fun y : M =>
        DifferentialGeometry.Geometry.Operator.gradientFun (I := I) ((flowG (I := I) S).metric t)
          (pinchQuotient (I := I) S epsilon t) y) x := by
      simpa [τ] using
        pinchQuotient_grad_pos (I := I) S hS epsilon
          (fun τ y => hscalar (τ : Real) (D.regular_subset τ.2) y) τ x
    exact DifferentialGeometry.Analysis.Parabolic.parabolic_const_sub (I := I) (flowG (I := I) S) T
      (pinchDriftVector (I := I) (flowG (I := I) S) S.scalar epsilon)
      (pinchQuotient (I := I) S epsilon) C t x
      ((uniqueDiffOn_Icc hTpos).uniqueDiffWithinAt ht)
      hu_time hu_space hu_grad
  exact DifferentialGeometry.Analysis.Parabolic.scalar_sub_const_positive_region (I := I)
    (flowG (I := I) S) T
    (pinchDriftVector (I := I) (flowG (I := I) S) S.scalar epsilon)
    (pinchQuotient (I := I) S epsilon) C
    hw_cont hw_time hw_mdiff hw_grad hinit hsub hoperator_neg

def carrierZeroExt
    (D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval) (f : Real -> M -> Real) :
    Real -> M -> Real := by
  classical
  exact fun t x => if t ∈ D.carrier then f t x else 0

def carrierScalarExt
    (D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval) (scalar : Real -> M -> Real) :
    Real -> M -> Real := by
  classical
  exact fun t x => if t ∈ D.carrier then scalar t x else 1

def carrierWeightExt
    (D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval) (scalar : Real -> M -> Real)
    (epsilon : Real) : Real -> M -> Real := by
  classical
  exact fun t x =>
    if t ∈ D.carrier then pinchWeight (M := M) scalar epsilon t x else 0

omit [TopologicalSpace M] in
theorem pinchEstimate_ext
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    {tracefreeRicciNormSq scalar : Real -> M -> Real}
    {epsilon C : Real}
    (h : PinchEstimateOn (M := M) tracefreeRicciNormSq scalar
      (pinchWeight (M := M) scalar epsilon) C D.carrier) :
    PinchEstimateOn (M := M)
      (carrierZeroExt (M := M) D tracefreeRicciNormSq)
      (carrierScalarExt (M := M) D scalar)
      (carrierWeightExt (M := M) D scalar epsilon) C Set.univ := by
  intro t _ht x
  by_cases htD : t ∈ D.carrier
  · simpa [carrierZeroExt, carrierScalarExt, carrierWeightExt, htD] using
      h t htD x
  · simp [carrierZeroExt, carrierScalarExt, carrierWeightExt, htD]

omit [Module.Finite ℝ E] in
theorem exists_pinching_estimate_of_smooth_solution
    [Module.Finite ℝ E]
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    [CompleteSpace E] [CompactSpace M] [SigmaCompactSpace M] [T2Space M]
    [I.Boundaryless]
    [VectorBundle Real E (TangentSpace I : M -> Type _)]
    [hContMDiffOne : ContMDiffVectorBundle (1 : WithTop ℕ∞) E
      (TangentSpace I : M -> Type _) I]
    [hContMDiffTop : ContMDiffVectorBundle (∞ : WithTop ℕ∞) E
      (TangentSpace I : M -> Type _) I]
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSmoothSolutionOn (I := I) (M := M) S)
    {omega : Real} (h0ω : 0 < omega)
    (hD : D = DifferentialGeometry.Geometry.Curvature.RealTimeInterval.closedOpen 0 omega h0ω)
    (hdim : ∀ x : M, Module.finrank Real (TangentSpace I x) = 3)
    (hscalar : ∀ t : Real, t ∈ D.carrier -> ∀ x : M, 0 < S.scalar t x)
    (hpinch :
      ∃ delta : Real,
        0 < delta ∧ delta < (1 : Real) / 3 ∧
          ∀ T : Real, 0 ≤ T -> T < omega ->
            PinchPres (I := I) (M := M)
              (fun t : Real => S.base.metric t)
              (DifferentialGeometry.PDE.RicciFlow.twoTensorSecToFamily (I := I) (M := M)
                S.ricci)
              S.scalar T delta)
    (hric :
      ∀ T : Real, 0 ≤ T -> T < omega ->
        DifferentialGeometry.PDE.RicciFlow.TwoTensorFamilyNonnegativeOn (I := I) (M := M)
          (DifferentialGeometry.PDE.RicciFlow.twoTensorSecToFamily (I := I) (M := M) S.ricci)
          (Set.Icc 0 T)) :
    ∃ epsilon C : Real,
      0 < epsilon ∧ epsilon < 1 ∧ 0 ≤ C ∧
        PinchEstimateOn (M := M)
          (traceFreeRicciNormSq S.scalar (ricciNorm (I := I) S))
          S.scalar (pinchWeight (M := M) S.scalar epsilon) C D.carrier := by
  let _ := hContMDiffOne
  let _ := hContMDiffTop
  classical
  rcases hpinch with ⟨delta, hdelta0, _hdelta13, hpinchAll⟩
  let epsilon : Real := min ((1 : Real) / 2) (delta ^ 2)
  have hdelta_sq_pos : 0 < delta ^ 2 := sq_pos_of_ne_zero hdelta0.ne'
  have heps0 : 0 < epsilon := by
    dsimp [epsilon]
    exact lt_min (by norm_num) hdelta_sq_pos
  have heps1 : epsilon < 1 := by
    dsimp [epsilon]
    exact lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hepsilon : epsilon <= 2 * delta ^ 2 := by
    dsimp [epsilon]
    have hsq_nonneg : 0 <= delta ^ 2 := sq_nonneg delta
    nlinarith [min_le_right ((1 : Real) / 2) (delta ^ 2)]
  have h0D : (0 : Real) ∈ D.carrier := by
    rw [hD]
    exact ⟨le_rfl, h0ω⟩
  obtain ⟨C, hC0, hCinit⟩ :=
    pinchQuotient_initial_bound (I := I) (M := M) S hS epsilon h0D
      (hscalar 0 h0D)
  refine ⟨epsilon, C, heps0, heps1, hC0, ?_⟩
  apply pinchEstimateOn_of_pinchQuotient_bound (M := M)
    (tracefreeRicciNormSq := traceFreeRicciNormSq S.scalar (ricciNorm (I := I) S))
    (scalar := S.scalar) (epsilon := epsilon) (C := C)
    (U := D.carrier) hscalar
  intro t htD x
  have htD' : t ∈ (DifferentialGeometry.Geometry.Curvature.RealTimeInterval.closedOpen 0 omega
    h0ω).carrier := by
    simpa [hD] using htD
  have ht0 : 0 <= t := htD'.1
  have htω : t < omega := htD'.2
  by_cases htpos : 0 < t
  · have hricT := hric t ht0 htω
    have hpinchT := hpinchAll t ht0 htω
    have hricciNorm_cont : ContinuousOn
        (fun p : Real × M => ricciNorm (I := I) S p.1 p.2)
        (DifferentialGeometry.Analysis.Parabolic.spacetimeSlab (M := M) t) :=
      ricciNorm_slabCont (I := I) (M := M) S hS h0ω hD htω
    have hw_cont : ContinuousOn
        (fun p : Real × M =>
          C - pinchQuotient (I := I) S epsilon p.1 p.2)
        (DifferentialGeometry.Analysis.Parabolic.spacetimeSlab (M := M) t) :=
      pinchQuotient_slab_continuous_of_ricciNorm (I := I) (M := M)
        S hS h0ω hD htω hscalar hricciNorm_cont
    have hbound :=
      pinchQuot_slab_bound (I := I) (M := M) S hS h0ω hD htω
        hdim hscalar hdelta0 heps0 heps1 hepsilon hricT hpinchT
        hCinit hw_cont
    simpa [pinchQuotient] using hbound t ⟨ht0, le_rfl⟩ x
  · have ht_le0 : t <= 0 := not_lt.mp htpos
    have ht_eq : t = 0 := le_antisymm ht_le0 ht0
    subst t
    simpa [pinchQuotient] using hCinit x

omit [Module.Finite ℝ E] in
theorem exists_global_pinching_estimate_fields_of_smooth_solution
    [Module.Finite ℝ E]
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    [CompleteSpace E] [CompactSpace M] [SigmaCompactSpace M] [T2Space M]
    [I.Boundaryless]
    [hManifoldTwo : IsManifold I 2 M] [hManifoldThree : IsManifold I 3 M]
    [VectorBundle Real E (TangentSpace I : M -> Type _)]
    [ContMDiffVectorBundle (1 : WithTop ℕ∞) E
      (TangentSpace I : M -> Type _) I]
    [ContMDiffVectorBundle (∞ : WithTop ℕ∞) E
      (TangentSpace I : M -> Type _) I]
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSmoothSolutionOn (I := I) (M := M) S)
    {omega : Real} (h0ω : 0 < omega)
    (hD : D = DifferentialGeometry.Geometry.Curvature.RealTimeInterval.closedOpen 0 omega h0ω)
    (hdim : ∀ x : M, Module.finrank Real (TangentSpace I x) = 3)
    (hscalar : ∀ t : Real, t ∈ D.carrier -> ∀ x : M, 0 < S.scalar t x)
    (hpinch :
      ∃ delta : Real,
        0 < delta ∧ delta < (1 : Real) / 3 ∧
          ∀ T : Real, 0 ≤ T -> T < omega ->
            PinchPres (I := I) (M := M)
              (fun t : Real => S.base.metric t)
              (DifferentialGeometry.PDE.RicciFlow.twoTensorSecToFamily (I := I) (M := M)
                S.ricci)
              S.scalar T delta)
    (hric :
      ∀ T : Real, 0 ≤ T -> T < omega ->
        DifferentialGeometry.PDE.RicciFlow.TwoTensorFamilyNonnegativeOn (I := I) (M := M)
          (DifferentialGeometry.PDE.RicciFlow.twoTensorSecToFamily (I := I) (M := M) S.ricci)
          (Set.Icc 0 T)) :
    ∃ tracefreeRicciNormSq scalar weight : Real -> M -> Real, ∃ C : Real,
      PinchEstimateOn (M := M) tracefreeRicciNormSq scalar weight C Set.univ := by
  let _ := hManifoldTwo
  let _ := hManifoldThree
  classical
  rcases exists_pinching_estimate_of_smooth_solution (I := I) (M := M) S hS h0ω hD hdim hscalar
      hpinch hric with
    ⟨epsilon, C, _heps0, _heps1, _hC, hest⟩
  refine ⟨
    carrierZeroExt (M := M) D (traceFreeRicciNormSq S.scalar (ricciNorm (I := I) S)),
    carrierScalarExt (M := M) D S.scalar,
    carrierWeightExt (M := M) D S.scalar epsilon,
    C, ?_⟩
  intro t _ht x
  by_cases htD : t ∈ D.carrier
  · simpa [carrierZeroExt, carrierScalarExt, carrierWeightExt, htD] using
      hest t htD x
  · simp [carrierZeroExt, carrierScalarExt, carrierWeightExt, htD]

end DifferentialGeometry.PDE.RicciFlow
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Preservation/Pinching/Estimate/Pinching.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Preservation/Pinching/Local.lean ======
section

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow

open scoped Manifold ContDiff

variable {M : Type*}

def CurvatureEigenvaluesOrdered
    (lambda mu nu : Real -> M -> Real) : Prop :=
  ∀ (t : Real) (x : M), nu t x ≤ mu t x ∧ mu t x ≤ lambda t x

def RicciPinchingPreservedOn
    (lambda mu nu : Real -> M -> Real) (C : Real) : Prop :=
  ∀ (t : Real) (x : M), lambda t x ≤ C * (nu t x + mu t x)

def RicciPinchingPreservedInequalityOn
    (lambda mu nu : Real -> M -> Real) (C : Real) : Prop :=
  RicciPinchingPreservedOn lambda mu nu C

def LogPinchingDerivativeNonpositiveOn
    (lambda mu nu : Real -> M -> Real) : Prop :=
  ∀ (t : Real) (x : M),
    0 < lambda t x ∧ 0 < mu t x + nu t x ->
      (mu t x ^ 2 * (nu t x - lambda t x) +
        nu t x ^ 2 * (mu t x - lambda t x)) /
          (lambda t x * (nu t x + mu t x)) ≤ 0

def LogLambdaOverMuPlusNuDerivativeFormulaOn
    (lambda mu nu : Real -> M -> Real) : Prop :=
  LogPinchingDerivativeNonpositiveOn lambda mu nu

def RicciLowerBoundFromPinchingOn
    (ricciLower scalar : Real -> M -> Real) (beta : Real) : Prop :=
  ∀ (t : Real) (x : M), 2 * beta ^ 2 * scalar t x ≤ ricciLower t x

def PinchingDecayWeightOn
    (weight : Real -> M -> Real) (delta : Real) : Prop :=
  ∀ (t : Real) (x : M), 0 < delta ∧ 0 ≤ weight t x

def RicciPinchingImprovesOn
    (lambda mu nu weight : Real -> M -> Real) (C : Real) : Prop :=
  ∀ (t : Real) (x : M),
    (lambda t x - nu t x) / (nu t x + mu t x) ≤
      C * weight t x

def PinchingImprovesFunctionEvolutionOn
    (f rhs : Real -> M -> Real) : Prop :=
  ∀ (t : Real) (x : M), f t x ≤ rhs t x

def HamiltonTracefreePinchingEstimateOn
    (tracefreeRmNormSq scalar weight : Real -> M -> Real) (C : Real) : Prop :=
  ∀ (t : Real) (x : M),
    tracefreeRmNormSq t x / scalar t x ^ 2 ≤ C * weight t x

def pinchingP (lambda mu nu : Real) : Real :=
  lambda ^ 2 * (mu - nu) ^ 2 +
    mu ^ 2 * (lambda - nu) ^ 2 +
    nu ^ 2 * (lambda - mu) ^ 2

def PinchingPFormulaOn
    (lambda mu nu P : Real -> M -> Real) : Prop :=
  ∀ (t : Real) (x : M),
    P t x = pinchingP (lambda t x) (mu t x) (nu t x)

theorem pinchingP_formula
    (lambda mu nu : Real -> M -> Real) :
    PinchingPFormulaOn lambda mu nu
      (fun t x => pinchingP (lambda t x) (mu t x) (nu t x)) := by
  intro t x
  rfl

abbrev PAlphaOverQBetaFormulaOn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
    [FiniteDimensional Real E]
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners Real E H}
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M]
    (G : DifferentialGeometry.Geometry.Curvature.MetricConnectionFamily (I := I) (M := M) Real)
    (phi psi phiHeat psiHeat : Real -> M -> Real)
    (alpha beta : Real) : Prop :=
  QuotientEvolutionOn (I := I) (D := D) G
    phi psi phiHeat psiHeat alpha beta

def TracefreeRmPinchingEvolutionInequalityOn
    (f scalar Q : Real -> M -> Real) (epsilon : Real) : Prop :=
  ∀ (t : Real) (x : M),
    0 < scalar t x -> f t x ≤ Q t x + epsilon * scalar t x

def ScalarEvolutionEigenvalueFormulaOn
    (scalar lambda mu nu rhs : Real -> M -> Real) : Prop :=
  ∀ (t : Real) (x : M),
    rhs t x =
      scalar t x ^ 2 +
        2 * (lambda t x * mu t x + lambda t x * nu t x + mu t x * nu t x)

theorem ricci_pinching_preserved
    (lambda mu nu : Real -> M -> Real) (C : Real)
    (hode :
      CurvatureEigenvaluesOrdered lambda mu nu →
        (∀ x : M, lambda 0 x ≤ C * (nu 0 x + mu 0 x)) →
          RicciPinchingPreservedOn lambda mu nu C)
    (hordered : CurvatureEigenvaluesOrdered lambda mu nu)
    (hinit : ∀ x : M, lambda 0 x ≤ C * (nu 0 x + mu 0 x)) :
    RicciPinchingPreservedOn lambda mu nu C :=
  hode hordered hinit

theorem ricci_lower_bound_of_pinching
    (lambda mu nu ricciLower scalar : Real -> M -> Real)
    (C beta : Real)
    (hbound :
      RicciPinchingPreservedOn lambda mu nu C →
        beta > 0 →
          RicciLowerBoundFromPinchingOn ricciLower scalar beta)
    (hpinch : RicciPinchingPreservedOn lambda mu nu C)
    (hbeta : beta > 0) :
    RicciLowerBoundFromPinchingOn ricciLower scalar beta :=
  hbound hpinch hbeta

theorem ricci_pinching_improves
    (lambda mu nu : Real -> M -> Real)
    (hpositiveRicciInitial : Prop)
    (hinit : hpositiveRicciInitial)
    (himprove :
      hpositiveRicciInitial →
        ∃ C delta : Real, ∃ weight : Real -> M -> Real,
          0 < C ∧ 0 < delta ∧ delta < 1 ∧
          PinchingDecayWeightOn weight delta ∧
          RicciPinchingImprovesOn lambda mu nu weight C) :
    ∃ C delta : Real, ∃ weight : Real -> M -> Real,
      0 < C ∧ 0 < delta ∧ delta < 1 ∧
      PinchingDecayWeightOn weight delta ∧
      RicciPinchingImprovesOn lambda mu nu weight C :=
  himprove hinit

theorem hamilton_tracefree_pinching_of_eigenvalue_pinching
    (lambda mu nu tracefreeRmNormSq scalar weight : Real -> M -> Real)
    (C : Real)
    (hconvert :
      RicciPinchingImprovesOn lambda mu nu weight C →
        HamiltonTracefreePinchingEstimateOn tracefreeRmNormSq scalar weight C)
    (hpinch : RicciPinchingImprovesOn lambda mu nu weight C) :
    HamiltonTracefreePinchingEstimateOn tracefreeRmNormSq scalar weight C :=
  hconvert hpinch

theorem palpha_over_qbeta_formula
    {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
    [FiniteDimensional Real E]
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners Real E H}
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [IsManifold I 1 M]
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
    PAlphaOverQBetaFormulaOn (I := I) (D := D) G
      phi psi phiHeat psiHeat alpha beta :=
  quotHeat (I := I) (D := D) G
    phi psi phiLap psiLap phiHeat psiHeat alpha beta
    hphiDt hpsiDt hphiLap hpsiLap hphiDiff hpsiDiff
    hphiPos hpsiPos hgradPhi hgradPsi hgradPhiPow hgradPsiPow

theorem tracefree_rm_pinching_evolution
    (f scalar Q : Real -> M -> Real) (epsilon : Real)
    (hineq : ∀ t x,
      0 < scalar t x -> f t x ≤ Q t x + epsilon * scalar t x) :
    TracefreeRmPinchingEvolutionInequalityOn f scalar Q epsilon :=
  hineq

end DifferentialGeometry.PDE.RicciFlow
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Preservation/Pinching/Local.lean ======
