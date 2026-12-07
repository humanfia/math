-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Flow/RicciFlow/Evolution/Curvature/Derivatives/Regularity/Frame.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Evolution/Curvature/Derivatives/Regularity/Swap.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Evolution/Curvature/Derivatives/StarSum/SolutionResidual.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Flow.RicciFlow.Evolution.Curvature.Derivatives.Regularity.Coordinates
import Submission.DG.Geometry.Flow.RicciFlow.Evolution.Curvature.IteratedCovariantDerivativeFields
import Submission.DG.Geometry.Coordinates.Calculus.FixedBaseDerivative
import Submission.DG.Geometry.Flow.RicciFlow.Evolution.Connection.TailRegularity
import Submission.DG.Geometry.Flow.RicciFlow.Evolution.Curvature.Derivatives.Evolution.HeatEquation
import Submission.DG.Geometry.Flow.RicciFlow.Evolution.Curvature.Derivatives.StarSum.HeatEquation
import Submission.DG.Geometry.Flow.RicciFlow.Evolution.Curvature.Derivatives.StarSum.Residual
import Submission.DG.Geometry.Flow.RicciFlow.Estimates.Uhlenbeck.CurvatureEvolution

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Evolution/Curvature/Derivatives/Regularity/Frame.lean ======
section



open DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

namespace DifferentialGeometry.PDE.RicciFlow

open Bundle DifferentialGeometry.Tensor0SBundle

open DifferentialGeometry.Tensor.Coordinates
open scoped Manifold ContDiff BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E] [NeZero (Module.finrank Real E)] [CompleteSpace E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I ∞ M] [IsManifold I 1 M] [IsManifold I 2 M]
variable [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M]

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem frameTowerSmooth
    {alpha omega : Real} {hAlphaOmega : alpha < omega}
    {S : SolutionOn (I := I) (M := M)
      (RealTimeInterval.closedOpen alpha omega hAlphaOmega)}
    (hS : IsSolutionOn (I := I) S)
    {Idx : Type} [Fintype Idx]
    (frame : Idx -> (y : M) -> TangentSpace I y) {u : Set M}
    (hframe : IsLocalFrameOn I E (∞ : WithTop ℕ∞) frame u)
    (hframe1 : IsLocalFrameOn I E (1 : WithTop ℕ∞) frame u)
    (hu : IsOpen u)
    (x0 : M)
    (t : RealTimeInterval.RegularTime
      (RealTimeInterval.closedOpen alpha omega hAlphaOmega))
    (x : M) (hx : x ∈ chartLeviCivitaGoodSet (I := I) x0)
    (hxu : x ∈ u)
    (k : Nat) (idx : Fin (4 + k) -> Idx) :
    ContMDiffAt ((modelWithCornersSelf Real Real).prod I)
      (modelWithCornersSelf Real Real) ∞
      (fun p : Real × M =>
        iteratedRmComp (I := I) frame
          (fun s y => christoffelSymbolInFrame (S.family.connection s) frame
            hframe1 y)
          (fun s => frameComp0S (I := I) (S.base.rm04 s) frame)
          k p.1 p.2 idx)
      ((t : Real), x) := by
  classical
  let e := coordinateTrivializationAt (I := I) x0
  let b := Module.finBasis Real E
  let coeff : Idx -> CoordinateIdx (𝕜 := Real) E -> M -> Real :=
    fun i j y => e.localFrameCoeff I b j y (frame i y)
  have hxcoord : x ∈ coordinateFrameSet (I := I) x0 :=
    chartLeviCivitaGoodSet_mem_baseSet (I := I) hx
  have hcoeff : ∀ i j,
      ContMDiffAt I (modelWithCornersSelf Real Real) ∞
        (fun y : M => coeff i j y) x := by
    intro i j
    exact contMDiffAt_localFrameCoeff
      (I := I) (V := TangentSpace I) (e := e) (b := b)
      (s := frame i) (k := (∞ : WithTop ℕ∞)) hxcoord
      (hframe.contMDiffAt hu hxu i) j
  have hcoeffProd : ∀ i j,
      ContMDiffAt ((modelWithCornersSelf Real Real).prod I)
        (modelWithCornersSelf Real Real) ∞
        (fun p : Real × M => coeff i j p.2) ((t : Real), x) := by
    intro i j
    exact (hcoeff i j).comp ((t : Real), x)
      (contMDiffAt_snd (I := modelWithCornersSelf Real Real) (J := I)
        (n := (∞ : WithTop ℕ∞)) (p := ((t : Real), x)))
  have hsum :
      ContMDiffAt ((modelWithCornersSelf Real Real).prod I)
        (modelWithCornersSelf Real Real) ∞
        (fun p : Real × M =>
          ∑ slots : Fin (4 + k) -> CoordinateIdx (𝕜 := Real) E,
            (∏ q : Fin (4 + k), coeff (idx q) (slots q) p.2) *
              iteratedRmComp (I := I) (coordinateFrameAt (I := I) x0)
                (solutionChristoffelComponents (I := I) S x0) (solutionCurvatureComponents (I := I) S x0)
                k p.1 p.2 slots)
        ((t : Real), x) := by
    refine ContMDiffAt.sum fun slots _ => ?_
    refine (ContMDiffAt.prod fun q _ => ?_).mul
      (coordTowerSmooth (I := I) hS x0 t x hx k slots)
    exact hcoeffProd (idx q) (slots q)
  refine hsum.congr_of_eventuallyEq ?_
  have hdomain :
      {p : Real × M | p.2 ∈ u ∩ coordinateFrameSet (I := I) x0} ∈
        nhds ((t : Real), x) := by
    exact ((hu.inter (coordinateFrameSet_open (I := I) x0)).preimage
      continuous_snd).mem_nhds ⟨hxu, hxcoord⟩
  filter_upwards [hdomain] with p hp
  let A := nablaKRm04Field (I := I) S p.1 k p.2
  calc
    iteratedRmComp (I := I) frame
          (fun s y => christoffelSymbolInFrame (S.family.connection s) frame hframe1 y)
          (fun s => frameComp0S (I := I) (S.base.rm04 s) frame)
          k p.1 p.2 idx =
        A (fun q => frame (idx q) p.2) := by
      have hargs : frameTuple frame p.2 idx = fun q => frame (idx q) p.2 := by
        funext q
        rfl
      rw [← hargs]
      exact iterRmLF_eq_nabla (I := I) S p.1 frame hframe1 hu k hp.1 idx
    _ = A (fun q =>
          ∑ j : CoordinateIdx (𝕜 := Real) E,
            coeff (idx q) j p.2 • coordinateFrameAt (I := I) x0 j p.2) := by
      congr 1
      funext q
      exact e.eq_sum_localFrameCoeff_smul hp.2
    _ = ∑ slots : Fin (4 + k) -> CoordinateIdx (𝕜 := Real) E,
          A (fun q => coeff (idx q) (slots q) p.2 •
            coordinateFrameAt (I := I) x0 (slots q) p.2) := by
      exact A.map_sum fun q j =>
        coeff (idx q) j p.2 • coordinateFrameAt (I := I) x0 j p.2
    _ = ∑ slots : Fin (4 + k) -> CoordinateIdx (𝕜 := Real) E,
          (∏ q : Fin (4 + k), coeff (idx q) (slots q) p.2) *
            A (fun q => coordinateFrameAt (I := I) x0 (slots q) p.2) := by
      refine Finset.sum_congr rfl fun slots _ => ?_
      rw [A.map_smul_univ, smul_eq_mul]
    _ = ∑ slots : Fin (4 + k) -> CoordinateIdx (𝕜 := Real) E,
          (∏ q : Fin (4 + k), coeff (idx q) (slots q) p.2) *
            iteratedRmComp (I := I) (coordinateFrameAt (I := I) x0)
              (solutionChristoffelComponents (I := I) S x0) (solutionCurvatureComponents (I := I) S x0)
              k p.1 p.2 slots := by
      refine Finset.sum_congr rfl fun slots _ => ?_
      rw [iteratedRmComp_eq_nablaKRm04Field (I := I) S x0 p.1 k hp.2 slots]
      rfl

end DifferentialGeometry.PDE.RicciFlow
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Evolution/Curvature/Derivatives/Regularity/Frame.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Evolution/Curvature/Derivatives/Regularity/Swap.lean ======
section



open DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

namespace DifferentialGeometry.PDE.RicciFlow

open Bundle DifferentialGeometry.Tensor0SBundle

open DifferentialGeometry.Tensor.Coordinates
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E] [NeZero (Module.finrank Real E)] [CompleteSpace E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I ∞ M] [IsManifold I 1 M] [IsManifold I 2 M]
variable [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M]

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem frameTowerSwap
    {alpha omega : Real} {hAlphaOmega : alpha < omega}
    {S : SolutionOn (I := I) (M := M)
      (RealTimeInterval.closedOpen alpha omega hAlphaOmega)}
    (hS : IsSolutionOn (I := I) S)
    {Idx : Type} [Fintype Idx]
    (frame : Idx -> (y : M) -> TangentSpace I y) {u : Set M}
    (hframe : IsLocalFrameOn I E (∞ : WithTop ℕ∞) frame u)
    (hframe1 : IsLocalFrameOn I E (1 : WithTop ℕ∞) frame u)
    (hu : IsOpen u)
    (baseDt : Real -> M -> (Fin 4 -> Idx) -> Real)
    (chrDt : Real -> M -> Idx -> Idx -> Idx -> Real)
    (hrm : ∀ (t : RealTimeInterval.RegularTime
        (RealTimeInterval.closedOpen alpha omega hAlphaOmega))
        (x : M), x ∈ u -> ∀ m : Fin 4 -> Idx,
      HasDerivWithinAt
        (fun s : Real => frameComp0S (I := I) (S.base.rm04 s) frame x m)
        (baseDt (t : Real) x m)
        (RealTimeInterval.closedOpen alpha omega hAlphaOmega).carrier (t : Real))
    (hchr : ∀ (t : RealTimeInterval.RegularTime
        (RealTimeInterval.closedOpen alpha omega hAlphaOmega))
        (x : M), x ∈ u -> ∀ i a p : Idx,
      HasDerivWithinAt
        (fun s : Real => christoffelSymbolInFrame
          (S.family.connection s) frame hframe1 x i a p)
        (chrDt (t : Real) x i a p)
        (RealTimeInterval.closedOpen alpha omega hAlphaOmega).carrier (t : Real)) :
    ∀ (k : Nat) (m : Fin (4 + k) -> Idx),
      FixedBaseExtDerivTimeDerivativeOnRegular (I := I)
        (RealTimeInterval.closedOpen alpha omega hAlphaOmega).carrier
        (RealTimeInterval.closedOpen alpha omega hAlphaOmega).regular u
        (fun s x =>
          iteratedRmComp (I := I) frame
            (fun r y => christoffelSymbolInFrame
              (S.family.connection r) frame hframe1 y)
            (fun r => frameComp0S (I := I) (S.base.rm04 r) frame)
            k s x m)
        (fun t x =>
          iteratedRmCompDt (I := I) frame
            (fun r y => christoffelSymbolInFrame
              (S.family.connection r) frame hframe1 y)
            chrDt (fun r => frameComp0S (I := I) (S.base.rm04 r) frame)
            baseDt k t x m) := by
  classical
  let D := RealTimeInterval.closedOpen alpha omega hAlphaOmega
  let chr : Real -> M -> Idx -> Idx -> Idx -> Real := fun r y =>
    christoffelSymbolInFrame (S.family.connection r) frame hframe1 y
  let base : Real -> M -> (Fin 4 -> Idx) -> Real := fun r =>
    frameComp0S (I := I) (S.base.rm04 r) frame
  change ∀ (k : Nat) (m : Fin (4 + k) -> Idx),
    FixedBaseExtDerivTimeDerivativeOnRegular (I := I) D.carrier D.regular u
      (fun s x => iteratedRmComp (I := I) frame chr base k s x m)
      (fun t x => iteratedRmCompDt (I := I) frame chr chrDt base baseDt k t x m)
  have hsmooth : ∀ (k : Nat) (m : Fin (4 + k) -> Idx)
      (t : Real), t ∈ D.regular -> ∀ x : M, x ∈ u ->
      ContMDiffAt ((modelWithCornersSelf Real Real).prod I)
        (modelWithCornersSelf Real Real) 2
        (fun q : Real × M =>
          iteratedRmComp (I := I) frame chr base k q.1 q.2 m) (t, x) := by
    intro k m t ht x hx
    have hinf := frameTowerSmooth (I := I) hS frame hframe hframe1 hu
      x ⟨t, ht⟩ x (self_mem_chartLeviCivitaGoodSet (I := I) x) hx k m
    have h2inf : (2 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) := by norm_cast
    simpa [chr, base, D] using hinf.of_le h2inf
  have hboth : ∀ k : Nat,
      (∀ (m : Fin (4 + k) -> Idx)
        (t : Real), t ∈ D.regular -> ∀ x : M, x ∈ u ->
          HasDerivWithinAt
            (fun s : Real => iteratedRmComp (I := I) frame chr base k s x m)
            (iteratedRmCompDt (I := I) frame chr chrDt base baseDt k t x m)
            D.carrier t) ∧
      (∀ m : Fin (4 + k) -> Idx,
        FixedBaseExtDerivTimeDerivativeOnRegular (I := I)
          D.carrier D.regular u
          (fun s x => iteratedRmComp (I := I) frame chr base k s x m)
          (fun t x =>
            iteratedRmCompDt (I := I) frame chr chrDt base baseDt k t x m)) := by
    intro k
    induction k with
    | zero =>
        have htime : ∀ (m : Fin 4 -> Idx)
            (t : Real), t ∈ D.regular -> ∀ x : M, x ∈ u ->
            HasDerivWithinAt
              (fun s : Real => iteratedRmComp (I := I) frame chr base 0 s x m)
              (iteratedRmCompDt (I := I) frame chr chrDt base baseDt 0 t x m)
              D.carrier t := by
          intro m t ht x hx
          simpa [iteratedRmComp_zero, iteratedRmCompDt_zero, base, D] using
            hrm ⟨t, ht⟩ x hx m
        refine ⟨htime, ?_⟩
        intro m
        exact fixedBaseOnRegularitySmooth (I := I) hu D.regular_isOpen
          (fun ht => D.regular_mem_nhds ht) (hsmooth 0 m) (htime m)
    | succ k ih =>
        have htime : ∀ (n : Fin (4 + (k + 1)) -> Idx)
            (t : Real), t ∈ D.regular -> ∀ x : M, x ∈ u ->
            HasDerivWithinAt
              (fun s : Real => iteratedRmComp (I := I) frame chr base (k + 1) s x n)
              (iteratedRmCompDt (I := I) frame chr chrDt base baseDt (k + 1) t x n)
              D.carrier t := by
          intro n t ht x hx
          have hstep := covDerivStepComp_hasDerivWithinAt
            (I := I) frame
            (iteratedRmComp (I := I) frame chr base k)
            (iteratedRmCompDt (I := I) frame chr chrDt base baseDt k)
            chr chrDt x n
            (fun m => ih.1 m t ht x hx)
            (fun i a p => by
              simpa [chr, D] using hchr ⟨t, ht⟩ x hx i a p)
            (fun m => ih.2 m t ht x hx (frame (n 0) x))
          simpa [iteratedRmComp_succ, iteratedRmCompDt_succ] using hstep
        refine ⟨htime, ?_⟩
        intro n
        exact fixedBaseOnRegularitySmooth (I := I) hu D.regular_isOpen
          (fun ht => D.regular_mem_nhds ht) (hsmooth (k + 1) n) (htime n)
  intro k m
  exact (hboth k).2 m

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem exists_tail_curvature_component_time_derivative_tower
    {alpha t0 omega : Real} {hAlphaOmega : alpha < omega}
    {S : SolutionOn (I := I) (M := M)
      (RealTimeInterval.closedOpen alpha omega hAlphaOmega)}
    (hS : IsSolutionOn (I := I) S)
    (hAlphaT0 : alpha < t0) (hT0Omega : t0 < omega)
    {Idx : Type} [Fintype Idx] [DecidableEq Idx]
    (frame : Idx -> (y : M) -> TangentSpace I y) {u : Set M}
    (hframe : IsLocalFrameOn I E (∞ : WithTop ℕ∞) frame u)
    (hu : IsOpen u) :
    ∃ hframe1 : IsLocalFrameOn I E (1 : WithTop ℕ∞) frame u,
      ∃ baseDt : Real -> M -> (Fin 4 -> Idx) -> Real,
        ∃ chrDt : Real -> M -> Idx -> Idx -> Idx -> Real,
          (∀ (t : RealTimeInterval.RegularTime
              (RealTimeInterval.closedOpen t0 omega hT0Omega))
              (x : M), x ∈ u -> ∀ m : Fin 4 -> Idx,
            HasDerivWithinAt
              (fun s : Real => frameComp0S (I := I)
                ((S.timeRestrict
                  (RealTimeInterval.closedOpen t0 omega hT0Omega)).base.rm04 s)
                frame x m)
              (baseDt (t : Real) x m)
              (RealTimeInterval.closedOpen t0 omega hT0Omega).carrier (t : Real)) ∧
          (∀ (t : RealTimeInterval.RegularTime
              (RealTimeInterval.closedOpen t0 omega hT0Omega))
              (x : M), x ∈ u -> ∀ i a p : Idx,
            HasDerivWithinAt
              (fun s : Real => christoffelSymbolInFrame
                ((S.timeRestrict
                  (RealTimeInterval.closedOpen t0 omega hT0Omega)).family.connection s)
                frame hframe1 x i a p)
              (chrDt (t : Real) x i a p)
              (RealTimeInterval.closedOpen t0 omega hT0Omega).carrier (t : Real)) ∧
          (∀ (t : RealTimeInterval.RegularTime
              (RealTimeInterval.closedOpen t0 omega hT0Omega))
              (x : M), x ∈ u ->
              (∀ i j : Idx,
                ((S.timeRestrict
                  (RealTimeInterval.closedOpen t0 omega hT0Omega)).base.metric
                    (t : Real)).inner x (frame i x) (frame j x) =
                  if i = j then (1 : Real) else 0) ->
              ∀ i j p : Idx,
                chrDt (t : Real) x i j p =
                  -ricciCovDerivCompInFrame (I := I)
                      (S.timeRestrict
                        (RealTimeInterval.closedOpen t0 omega hT0Omega))
                      frame (t : Real) x i j p
                  -ricciCovDerivCompInFrame (I := I)
                      (S.timeRestrict
                        (RealTimeInterval.closedOpen t0 omega hT0Omega))
                      frame (t : Real) x j i p
                  +ricciCovDerivCompInFrame (I := I)
                      (S.timeRestrict
                        (RealTimeInterval.closedOpen t0 omega hT0Omega))
                      frame (t : Real) x p i j) ∧
          ∀ (k : Nat) (m : Fin (4 + k) -> Idx),
            FixedBaseExtDerivTimeDerivativeOnRegular (I := I)
              (RealTimeInterval.closedOpen t0 omega hT0Omega).carrier
              (RealTimeInterval.closedOpen t0 omega hT0Omega).regular u
              (fun s x =>
                iteratedRmComp (I := I) frame
                  (fun r y => christoffelSymbolInFrame
                    ((S.timeRestrict
                      (RealTimeInterval.closedOpen t0 omega hT0Omega)).family.connection r)
                    frame hframe1 y)
                  (fun r => frameComp0S (I := I)
                    ((S.timeRestrict
                      (RealTimeInterval.closedOpen t0 omega hT0Omega)).base.rm04 r)
                    frame)
                  k s x m)
              (fun t x =>
                iteratedRmCompDt (I := I) frame
                  (fun r y => christoffelSymbolInFrame
                    ((S.timeRestrict
                      (RealTimeInterval.closedOpen t0 omega hT0Omega)).family.connection r)
                    frame hframe1 y)
                  chrDt
                  (fun r => frameComp0S (I := I)
                    ((S.timeRestrict
                      (RealTimeInterval.closedOpen t0 omega hT0Omega)).base.rm04 r)
                    frame)
                  baseDt k t x m) := by
  classical
  let D' := RealTimeInterval.closedOpen t0 omega hT0Omega
  let S' := S.timeRestrict D'
  have hS' : IsSolutionOn (I := I) S' := by
    simpa [S', D'] using isSolutionOn_tailRestrict (I := I) hS hAlphaT0 hT0Omega
  obtain ⟨hframe1, hgamma⟩ :=
    tailChristoffel (I := I) (Idx := Idx) hS hAlphaT0 hT0Omega frame hframe hu
  let baseDt : Real -> M -> (Fin 4 -> Idx) -> Real := fun r x m =>
    deriv (fun s : Real => frameComp0S (I := I) (S'.base.rm04 s) frame x m) r
  let gInv := localFrameInv (E := E) (I := I) S' frame hframe
  let nablaRic := fun (r : Real) (x : M) (d a b : Idx) =>
    ricciCovDerivCompInFrame (I := I) S' frame r x d a b
  let chrDt : Real -> M -> Idx -> Idx -> Idx -> Real := fun r x i j p =>
    christoffelEvolutionRHSInFrame (M := M) gInv nablaRic r x i j p
  have hrm : ∀ (t : RealTimeInterval.RegularTime D')
      (x : M), x ∈ u -> ∀ m : Fin 4 -> Idx,
        HasDerivWithinAt
          (fun s : Real => frameComp0S (I := I) (S'.base.rm04 s) frame x m)
          (baseDt (t : Real) x m) D'.carrier (t : Real) := by
    intro t x hx m
    have hinf := frameTowerSmooth (I := I) hS' frame hframe hframe1 hu
      x t x (self_mem_chartLeviCivitaGoodSet (I := I) x) hx 0 m
    have hline : ContMDiffAt (modelWithCornersSelf Real Real)
        ((modelWithCornersSelf Real Real).prod I) ∞
        (fun s : Real => (s, x)) (t : Real) :=
      contMDiffAt_id.prodMk contMDiffAt_const
    have hslice := hinf.comp (t : Real) hline
    have hdiff : DifferentiableAt Real
        (fun s : Real => frameComp0S (I := I) (S'.base.rm04 s) frame x m)
        (t : Real) := by
      have hcd : ContDiffAt Real ∞
          (fun s : Real => frameComp0S (I := I) (S'.base.rm04 s) frame x m)
          (t : Real) := by
        rw [← contMDiffAt_iff_contDiffAt]
        have hslice' := hslice
        simp only [iteratedRmComp_zero] at hslice'
        have hfun :
            ((fun p : Real × M ↦ frameComp0S (I := I) (S'.base.rm04 p.1) frame p.2 m) ∘
                fun s : Real ↦ (s, x)) =
              fun s : Real ↦ frameComp0S (I := I) (S'.base.rm04 s) frame x m := by
          funext s
          rfl
        rw [← hfun]
        exact hslice'
      exact hcd.differentiableAt (by simp)
    simpa only [baseDt] using hdiff.hasDerivAt.hasDerivWithinAt
  have hchr : ∀ (t : RealTimeInterval.RegularTime D')
      (x : M), x ∈ u -> ∀ i a p : Idx,
        HasDerivWithinAt
          (fun s : Real => christoffelSymbolInFrame
            (S'.family.connection s) frame hframe1 x i a p)
          (chrDt (t : Real) x i a p) D'.carrier (t : Real) := by
    intro t x hx i a p
    simpa only [chrDt, gInv, nablaRic, S', D'] using hgamma t x hx i a p
  have hswap := frameTowerSwap (I := I) hS' frame hframe hframe1 hu
    baseDt chrDt hrm hchr
  refine ⟨hframe1, baseDt, chrDt, ?_, ?_, ?_, ?_⟩
  · simpa only [S', D'] using hrm
  · simpa only [S', D'] using hchr
  · intro t x hx horth i j p
    have hinvId : ∀ e l : Idx, gInv (t : Real) x e l =
        if e = l then (1 : Real) else 0 := by
      intro e l
      have hleft := (localFrameInv_real (I := I) S' frame hframe
        (t : Real) x hx e l).1
      have horth' : ∀ a b : Idx,
          metricCompInFrame (I := I) S' frame (t : Real) x a b =
            if a = b then (1 : Real) else 0 := by
        intro a b
        simpa only [metricCompInFrame, SolutionOn.family_metric, S', D'] using
          horth a b
      simpa only [horth', mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true] using hleft
    simpa only [chrDt, nablaRic, S', D'] using
      christoffelRHS_id (M := M) gInv nablaRic hinvId i j p
  · simpa only [S', D'] using hswap

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem towerDataAt
    {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S)
    (t : RealTimeInterval.RegularTime D)
    {Idx : Type} [Fintype Idx] [DecidableEq Idx]
    (frame : Idx → (y : M) → TangentSpace I y) {u : Set M}
    (hframe : IsLocalFrameOn I E (∞ : WithTop ℕ∞) frame u)
    (hu : IsOpen u)
    (horthU : ∀ y : M, y ∈ u → ∀ i j : Idx,
      (S.base.metric (t : Real)).inner y (frame i y) (frame j y) =
        if i = j then (1 : Real) else 0) :
    ∃ hframe1 : IsLocalFrameOn I E (1 : WithTop ℕ∞) frame u,
      ∃ baseDt : Real → M → (Fin 4 → Idx) → Real,
        ∃ chrDt : Real → M → Idx → Idx → Idx → Real,
          (∀ (y : M), y ∈ u → ∀ m : Fin 4 → Idx,
            HasDerivWithinAt
              (fun s : Real => frameComp0S (I := I) (S.base.rm04 s) frame y m)
              (baseDt (t : Real) y m) D.carrier (t : Real)) ∧
          (∀ (y : M), y ∈ u → ∀ i a p : Idx,
            HasDerivWithinAt
              (fun s : Real => christoffelSymbolInFrame
                (S.family.connection s) frame hframe1 y i a p)
              (chrDt (t : Real) y i a p) D.carrier (t : Real)) ∧
          (∀ (y : M), y ∈ u → ∀ i j p : Idx,
            chrDt (t : Real) y i j p =
              -ricciCovDerivCompInFrame (I := I) S frame (t : Real) y i j p
              -ricciCovDerivCompInFrame (I := I) S frame (t : Real) y j i p
              +ricciCovDerivCompInFrame (I := I) S frame (t : Real) y p i j) ∧
          ∀ (y : M), y ∈ u → ∀ (k : Nat) (d : Idx) (m : Fin (4 + k) → Idx),
            HasDerivWithinAt
              (fun s : Real =>
                mvfderiv (I := I)
                  (fun z : M =>
                    iteratedRmComp (I := I) frame
                      (fun r x => christoffelSymbolInFrame
                        (S.family.connection r) frame hframe1 x)
                      (fun r => frameComp0S (I := I) (S.base.rm04 r) frame)
                      k s z m)
                  y (frame d y))
              (mvfderiv (I := I)
                (fun z : M =>
                  iteratedRmCompDt (I := I) frame
                    (fun r x => christoffelSymbolInFrame
                      (S.family.connection r) frame hframe1 x)
                    chrDt
                    (fun r => frameComp0S (I := I) (S.base.rm04 r) frame)
                    baseDt k (t : Real) z m)
                y (frame d y))
              D.carrier (t : Real) := by
  classical
  obtain ⟨a, b, htab, hwin⟩ := D.exists_Icc_regular t.2
  have hab : a < b := htab.1.trans htab.2
  let Dab := RealTimeInterval.closedOpen a b hab
  let Sab : SolutionOn (I := I) (M := M) Dab := S.timeRestrict Dab
  have hSab : IsSolutionOn (I := I) Sab := by
    apply isSolutionOn_timeRestrict (I := I) hS
    · intro s hs
      exact D.regular_subset (hwin ⟨hs.1, hs.2.le⟩)
    · intro s hs
      exact hwin ⟨hs.1.le, hs.2.le⟩
  let t0 : Real := (a + (t : Real)) / 2
  have hat0 : a < t0 := by
    dsimp only [t0]
    linarith [htab.1]
  have ht0t : t0 < (t : Real) := by
    dsimp only [t0]
    linarith [htab.1]
  have ht0b : t0 < b := ht0t.trans htab.2
  let Dt := RealTimeInterval.closedOpen t0 b ht0b
  obtain ⟨hframe1, baseDt, chrDt, hrm, hchr, hchrId, hswap⟩ :=
    exists_tail_curvature_component_time_derivative_tower (I := I) hSab hat0 ht0b frame hframe hu
  have htDt : (t : Real) ∈ Dt.regular := ⟨ht0t, htab.2⟩
  let tt : RealTimeInterval.RegularTime Dt := ⟨(t : Real), htDt⟩
  have hDt : Dt.carrier ∈ nhds (t : Real) := Dt.regular_mem_nhds htDt
  refine ⟨hframe1, baseDt, chrDt, ?_, ?_, ?_, ?_⟩
  · intro y hy m
    have h := (hrm tt y hy m).hasDerivAt hDt
    simpa only [Sab, Dab, Dt, SolutionOn.timeRestrict_base] using h.hasDerivWithinAt
  · intro y hy i a' p
    have h := (hchr tt y hy i a' p).hasDerivAt hDt
    simpa only [Sab, Dab, Dt, SolutionOn.timeRestrict,
      SolutionOn.family] using h.hasDerivWithinAt
  · intro y hy i j p
    have horth : ∀ a' b' : Idx,
        ((Sab.timeRestrict Dt).base.metric (tt : Real)).inner y
            (frame a' y) (frame b' y) =
          if a' = b' then (1 : Real) else 0 := by
      intro a' b'
      simpa only [Sab, Dab, Dt, SolutionOn.timeRestrict_base] using
        horthU y hy a' b'
    have hid := hchrId tt y hy horth i j p
    simp only [Sab, Dab, SolutionOn.timeRestrict, tt] at hid
    have hSid : ({ base := S.base } : SolutionOn (I := I) (M := M) D) = S := by
      cases S
      rfl
    rw [hSid] at hid
    exact hid
  · intro y hy k d m
    have h := hswap k m (t : Real) htDt y hy (frame d y)
    have h' := h.hasDerivAt hDt
    simpa only [Sab, Dab, Dt, SolutionOn.timeRestrict,
      SolutionOn.family, tt] using h'.hasDerivWithinAt

end DifferentialGeometry.PDE.RicciFlow
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Evolution/Curvature/Derivatives/Regularity/Swap.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Evolution/Curvature/Derivatives/StarSum/SolutionResidual.lean ======
section



open DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator

namespace DifferentialGeometry.PDE.RicciFlow

open Bundle DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Tensor.Coordinates DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable [NeZero (Module.finrank Real E)] [CompleteSpace E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I ∞ M] [IsManifold I 1 M] [IsManifold I 2 M]
variable [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M]

noncomputable def rmResidualField
    {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (t : RealTimeInterval.RegularTime D) :
    (k : Nat) → Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) (4 + k)
  | 0 => e0Field (I := I) S (t : Real)
  | k + 1 => resStarNext (I := I) S t k (rmResidualField S t k)

omit [BoundarylessManifold I M] [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem rmResidualField_cost
    {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S)
    (t : RealTimeInterval.RegularTime D)
    {Idx : Type*} [Fintype Idx]
    (k : Nat) :
    StarSum2Cost (I := I) Idx S (t : Real) k
      (rmResidualField (I := I) S t k)
      (rmResidualCost (Fintype.card Idx) k) := by
  classical
  induction k with
  | zero =>
      simpa only [rmResidualField] using
        (e0Residual (I := I) S hS t (Idx := Idx)).1
  | succ k ih =>
      simpa only [rmResidualField] using
        resStarNext_cost (I := I) S k t
          (rmResidualField (I := I) S t k) ih

omit [BoundarylessManifold I M] [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
private theorem rmResidual_local
    {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S)
    (t : RealTimeInterval.RegularTime D)
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    {u : Set M}
    (frame : Idx → (y : M) → TangentSpace I y)
    (hframe : IsLocalFrameOn I E (1 : WithTop ℕ∞) frame u)
    (hu : IsOpen u)
    (horthU : ∀ y : M, y ∈ u → ∀ i j : Idx,
      (S.base.metric (t : Real)).inner y (frame i y) (frame j y) =
        if i = j then (1 : Real) else 0)
    (baseDt : Real → M → (Fin 4 → Idx) → Real)
    (chrDt : Real → M → Idx → Idx → Idx → Real)
    (hrm : ∀ (y : M), y ∈ u → ∀ m : Fin 4 → Idx,
      HasDerivWithinAt (fun s : Real => lfBase (I := I) S frame s y m)
        (baseDt (t : Real) y m) D.carrier (t : Real))
    (hchr : ∀ (y : M), y ∈ u → ∀ i a p : Idx,
      HasDerivWithinAt (fun s : Real => lfChr (I := I) S frame hframe s y i a p)
        (chrDt (t : Real) y i a p) D.carrier (t : Real))
    (hchrId : ∀ (y : M), y ∈ u → ∀ i j p : Idx,
      chrDt (t : Real) y i j p =
        -ricciCovDerivCompInFrame (I := I) S frame (t : Real) y i j p
        -ricciCovDerivCompInFrame (I := I) S frame (t : Real) y j i p
        +ricciCovDerivCompInFrame (I := I) S frame (t : Real) y p i j)
    (hswap : ∀ (y : M), y ∈ u → ∀ (k : Nat) (d : Idx)
        (m : Fin (4 + k) → Idx),
      HasDerivWithinAt
        (fun s : Real =>
          mvfderiv (I := I)
            (fun z : M =>
              iteratedRmComp (I := I) frame (lfChr (I := I) S frame hframe)
                (lfBase (I := I) S frame) k s z m) y (frame d y))
        (mvfderiv (I := I)
          (fun z : M =>
            iteratedRmCompDt (I := I) frame (lfChr (I := I) S frame hframe) chrDt
              (lfBase (I := I) S frame) baseDt k (t : Real) z m) y (frame d y))
        D.carrier (t : Real)) :
    ∀ (k : Nat) (y : M) (hy : y ∈ u) (I0 : Fin (4 + k) → Idx),
      HasDerivWithinAt
        (fun r : Real =>
          tensor0SComponent (I := I) (nablaKRm04Field (I := I) S r k y)
            (fun i => frame i y) I0)
        (tensor0SComponent (I := I)
          (metricTrace0S2TensorInBasis (I := I) (hframe.toBasisAt hy)
              (identityInvMetric (Idx := Idx))
              (nablaKRm04Field (I := I) S (t : Real) (k + 2) y) +
            rmResidualField (I := I) S t k y)
          (fun i => frame i y) I0)
        D.carrier (t : Real) := by
  intro k
  induction k with
  | zero =>
      intro y hy I0
      have horth : ∀ i j : Idx,
          (S.base.metric (t : Real)).inner y
              ((hframe.toBasisAt hy) i) ((hframe.toBasisAt hy) j) =
            if i = j then (1 : Real) else 0 := by
        intro i j
        rw [hframe.toBasisAt_coe hy i, hframe.toBasisAt_coe hy j]
        exact horthU y hy i j
      simpa only [rmResidualField, hframe.toBasisAt_coe hy] using
        (e0Residual (I := I) S hS t (Idx := Idx)).2
          y (hframe.toBasisAt hy) horth I0
  | succ k ih =>
      have hnext := resStarNext_spec (I := I) S k t frame hframe hu horthU
        baseDt chrDt hrm hchr hchrId hswap
        (rmResidualField (I := I) S t k)
        (rmResidualField_cost (I := I) S hS t k)
        (fun y hy I0 => ih y hy I0)
      intro y hy I0
      simpa only [rmResidualField] using hnext.2 y hy I0

omit [SigmaCompactSpace M] in
theorem rmResidual_cost
    {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S)
    (k : Nat) (t : RealTimeInterval.RegularTime D) :
    ∃ T : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        (n := (∞ : WithTop ℕ∞)) (4 + k),
      StarSum2Cost (I := I) (Fin (Module.finrank Real E)) S (t : Real) k T
          (rmResidualCost (Module.finrank Real E) k) ∧
      ∀ x : M,
        ∃ basis : Module.Basis (Fin (Module.finrank Real E)) Real (TangentSpace I x),
          (∀ i j : Fin (Module.finrank Real E),
            (S.base.metric (t : Real)).inner x (basis i) (basis j) =
              if i = j then (1 : Real) else 0) ∧
          ∀ I0 : Fin (4 + k) → Fin (Module.finrank Real E),
            HasDerivWithinAt
              (fun r : Real =>
                tensor0SComponent (I := I) (nablaKRm04Field (I := I) S r k x)
                  (fun i => basis i) I0)
              (tensor0SComponent (I := I)
                (metricTrace0S2TensorInBasis (I := I) basis
                    (identityInvMetric (Idx := Fin (Module.finrank Real E)))
                    (nablaKRm04Field (I := I) S (t : Real) (k + 2) x) + T x)
                (fun i => basis i) I0)
              D.carrier (t : Real) := by
  classical
  let T := rmResidualField (I := I) S t k
  refine ⟨T, by
    simpa only [Fintype.card_fin] using
      rmResidualField_cost (I := I) S hS t
        (Idx := Fin (Module.finrank Real E)) k, ?_⟩
  intro x
  let g := S.base.metric (t : Real)
  let frame := smoothOrthoFrame (I := I) g x
  let u := smoothOrthoOpen (I := I) (M := M) x
  have hu : IsOpen u := by
    simpa only [u] using smoothOrthoOpen_open (I := I) (M := M) x
  have hx : x ∈ u := by
    simpa only [u] using mem_smoothOrthoOpen (I := I) (M := M) x
  have hframe : IsLocalFrameOn I E (∞ : WithTop ℕ∞) frame u := by
    simpa only [frame, u] using smoothOrtho_local (I := I) g x
  have horthU : ∀ y : M, y ∈ u → ∀ i j : Fin (Module.finrank Real E),
      (S.base.metric (t : Real)).inner y (frame i y) (frame j y) =
        if i = j then (1 : Real) else 0 := by
    intro y hy i j
    simpa only [g, frame, u] using
      smoothOrthoFrame_orthonormal (I := I) g x (interior_subset hy) i j
  obtain ⟨hframe1, baseDt, chrDt, hrm, hchr, hchrId, hswap⟩ :=
    towerDataAt (I := I) S hS t frame hframe hu horthU
  let basis := hframe1.toBasisAt hx
  have horth : ∀ i j : Fin (Module.finrank Real E),
      (S.base.metric (t : Real)).inner x (basis i) (basis j) =
        if i = j then (1 : Real) else 0 := by
    intro i j
    simpa only [basis, IsLocalFrameOn.toBasisAt_coe] using horthU x hx i j
  refine ⟨basis, horth, ?_⟩
  intro I0
  simpa only [T, basis, IsLocalFrameOn.toBasisAt_coe] using
    rmResidual_local (I := I) S hS t frame hframe1 hu horthU
      baseDt chrDt hrm hchr hchrId hswap k x hx I0

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
theorem resStarSolution
    {alpha t0 omega : Real} {hAlphaOmega : alpha < omega}
    {S : SolutionOn (I := I) (M := M)
      (RealTimeInterval.closedOpen alpha omega hAlphaOmega)}
    (hS : IsSolutionOn (I := I) S)
    (hAlphaT0 : alpha < t0) (hT0Omega : t0 < omega)
    (k : Nat)
    (t : RealTimeInterval.RegularTime
      (RealTimeInterval.closedOpen t0 omega hT0Omega))
    {u : Set M}
    (frame : Fin 3 -> (y : M) -> TangentSpace I y)
    (hframe : IsLocalFrameOn I E (∞ : WithTop ℕ∞) frame u)
    (hu : IsOpen u)
    (hdim : ∀ y : M, Module.finrank Real (TangentSpace I y) = 3)
    (horthU : ∀ y : M, y ∈ u -> ∀ i j : Fin 3,
      ((S.timeRestrict
        (RealTimeInterval.closedOpen t0 omega hT0Omega)).base.metric
          (t : Real)).inner y (frame i y) (frame j y) =
        if i = j then (1 : Real) else 0) :
    ∃ T : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        (n := (∞ : WithTop ℕ∞)) (4 + k),
      StarSum2 (I := I)
          (S.timeRestrict (RealTimeInterval.closedOpen t0 omega hT0Omega))
          (t : Real) k T ∧
      ∃ C : Real, C = resStarCost k ∧ 0 ≤ C ∧
        (∀ (y : M) (hy : y ∈ u) (I0 : Fin (4 + k) -> Fin 3),
          HasDerivWithinAt
            (fun r : Real =>
              tensor0SComponent (I := I)
                (nablaKRm04Field (I := I)
                  (S.timeRestrict
                    (RealTimeInterval.closedOpen t0 omega hT0Omega))
                  r k y)
                (fun i => frame i y) I0)
            (tensor0SComponent (I := I)
              (metricTrace0S2TensorInBasis (I := I) (hframe.toBasisAt hy)
                  (identityInvMetric (Idx := Fin 3))
                  (nablaKRm04Field (I := I)
                    (S.timeRestrict
                      (RealTimeInterval.closedOpen t0 omega hT0Omega))
                    (t : Real) (k + 2) y) + T y)
              (fun i => frame i y) I0)
            (RealTimeInterval.closedOpen t0 omega hT0Omega).carrier (t : Real)) ∧
        (∀ (y : M) (hy : y ∈ u) (m : Fin (4 + k) -> Fin 3),
          |T y (fun p => frame (m p) y)| ≤
            C * ∑ j ∈ Finset.range (k + 1),
              Real.sqrt (stNormSq (I := I)
                (S.timeRestrict
                  (RealTimeInterval.closedOpen t0 omega hT0Omega))
                (t : Real) j y (hframe.toBasisAt hy)) *
              Real.sqrt (stNormSq (I := I)
                (S.timeRestrict
                  (RealTimeInterval.closedOpen t0 omega hT0Omega))
                (t : Real) (k - j) y (hframe.toBasisAt hy))) := by
  classical
  let D' := RealTimeInterval.closedOpen t0 omega hT0Omega
  let S' := S.timeRestrict D'
  have hS' : IsSolutionOn (I := I) S' := by
    simpa [S', D'] using isSolutionOn_tailRestrict (I := I) hS hAlphaT0 hT0Omega
  obtain ⟨hframe1, baseDt, chrDt, hrm, hchr, hchrId, hswap⟩ :=
    exists_tail_curvature_component_time_derivative_tower (I := I) hS hAlphaT0 hT0Omega frame hframe hu
  have hbase := riemann_component_evolution_in_orthonormal_frame_of_solution
    (I := I) S' hS' t hdim
  have hrm' : ∀ (y : M), y ∈ u -> ∀ m : Fin 4 -> Fin 3,
      HasDerivWithinAt (fun s : Real => lfBase (I := I) S' frame s y m)
        (baseDt (t : Real) y m) D'.carrier (t : Real) := by
    intro y hy m
    simpa only [lfBase, S', D'] using hrm t y hy m
  have hchr' : ∀ (y : M), y ∈ u -> ∀ i a p : Fin 3,
      HasDerivWithinAt
        (fun s : Real => lfChr (I := I) S' frame hframe1 s y i a p)
        (chrDt (t : Real) y i a p) D'.carrier (t : Real) := by
    intro y hy i a p
    simpa only [lfChr, S', D'] using hchr t y hy i a p
  have hchrId' : ∀ (y : M), y ∈ u -> ∀ i j p : Fin 3,
      chrDt (t : Real) y i j p =
        -ricciCovDerivCompInFrame (I := I) S' frame (t : Real) y i j p
        -ricciCovDerivCompInFrame (I := I) S' frame (t : Real) y j i p
        +ricciCovDerivCompInFrame (I := I) S' frame (t : Real) y p i j := by
    intro y hy i j p
    simpa only [S', D'] using hchrId t y hy (horthU y hy) i j p
  have hswap' : ∀ (y : M), y ∈ u -> ∀ (k' : Nat) (d : Fin 3)
      (m : Fin (4 + k') -> Fin 3),
      HasDerivWithinAt
        (fun s : Real =>
          mvfderiv (I := I)
            (fun z : M =>
              iteratedRmComp (I := I) frame (lfChr (I := I) S' frame hframe1)
                (lfBase (I := I) S' frame) k' s z m)
            y (frame d y))
        (mvfderiv (I := I)
          (fun z : M =>
            iteratedRmCompDt (I := I) frame (lfChr (I := I) S' frame hframe1)
              chrDt (lfBase (I := I) S' frame) baseDt k' (t : Real) z m)
          y (frame d y))
        D'.carrier (t : Real) := by
    intro y hy k' d m
    unfold lfChr lfBase
    exact hswap k' m (t : Real) t.2 y hy (frame d y)
  have hbasis (y : M) (hy : y ∈ u) :
      hframe1.toBasisAt hy = hframe.toBasisAt hy := by
    ext i
    simp only [IsLocalFrameOn.toBasisAt_coe]
  obtain ⟨T, hstar, C, hcost, hC, hderiv, hbound⟩ :=
    resStarBoundLF (I := I) S' k t frame hframe1 hu hdim horthU
      hbase baseDt chrDt hrm' hchr' hchrId' hswap'
  refine ⟨T, hstar, C, hcost, hC, ?_, ?_⟩
  · intro y hy I0
    rw [← hbasis y hy]
    exact hderiv y hy I0
  · intro y hy m
    rw [← hbasis y hy]
    exact hbound y hy m

end DifferentialGeometry.PDE.RicciFlow
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Evolution/Curvature/Derivatives/StarSum/SolutionResidual.lean ======
