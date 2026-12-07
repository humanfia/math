-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Flow/RicciFlow/Evolution/Curvature/Derivatives/Regularity/Basic.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Evolution/Curvature/Derivatives/Regularity/Coordinates.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Bundle.PartialMfderiv.Basic
import Submission.DG.Geometry.Flow.RicciFlow.Evolution.Curvature.CovariantDerivativeFields
import Submission.DG.Geometry.Flow.RicciFlow.Evolution.Ricci.Derivation.CoordinateRegularity
import Submission.DG.Geometry.Flow.RicciFlow.Evolution.Curvature.CoordinateRegularity

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Evolution/Curvature/Derivatives/Regularity/Basic.lean ======
section

open DifferentialGeometry.Geometry.Curvature

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow

attribute [local instance] Fintype.ofFinite Classical.propDecidable

open Bundle
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I ∞ M]

theorem iterRmComp_smoothAt
    {Idx : Type*} [Fintype Idx]
    (frame : Idx -> (x : M) -> TangentSpace I x)
    {u : Set M}
    (hframe : IsLocalFrameOn I E (∞ : WithTop ℕ∞) frame u)
    (hu : IsOpen u) {t : Real} {x : M} (hx : x ∈ u)
    (chr : Real -> M -> Idx -> Idx -> Idx -> Real)
    (base : Real -> M -> (Fin 4 -> Idx) -> Real)
    (hchr : forall i j k : Idx,
      ContMDiffAt ((modelWithCornersSelf Real Real).prod I)
        (modelWithCornersSelf Real Real) (∞ : WithTop ℕ∞)
        (fun q : Real × M => chr q.1 q.2 i j k) (t, x))
    (hbase : forall m : Fin 4 -> Idx,
      ContMDiffAt ((modelWithCornersSelf Real Real).prod I)
        (modelWithCornersSelf Real Real) (∞ : WithTop ℕ∞)
        (fun q : Real × M => base q.1 q.2 m) (t, x)) :
    forall k : Nat, forall m : Fin (4 + k) -> Idx,
      ContMDiffAt ((modelWithCornersSelf Real Real).prod I)
        (modelWithCornersSelf Real Real) (∞ : WithTop ℕ∞)
        (fun q : Real × M =>
          iteratedRmComp (I := I) frame chr base k q.1 q.2 m) (t, x) := by
  intro k
  induction k with
  | zero =>
      intro m
      simpa [iteratedRmComp_zero] using hbase m
  | succ k ih =>
      intro n
      have hext := contMDiffAt_partial_mvfderiv_apply_infty (I := I)
        (hF := ih (Fin.tail n))
        (hX := hframe.contMDiffAt hu hx (n 0))
      have hsum :
          ContMDiffAt ((modelWithCornersSelf Real Real).prod I)
            (modelWithCornersSelf Real Real) (∞ : WithTop ℕ∞)
            (fun q : Real × M =>
              ∑ s : Fin (4 + k), ∑ p : Idx,
                chr q.1 q.2 (n 0) (Fin.tail n s) p *
                  iteratedRmComp (I := I) frame chr base k q.1 q.2
                    (Function.update (Fin.tail n) s p)) (t, x) := by
        refine ContMDiffAt.sum fun s _ => ContMDiffAt.sum fun p _ => ?_
        exact (hchr (n 0) (Fin.tail n s) p).mul
          (ih (Function.update (Fin.tail n) s p))
      have hstep := hext.sub hsum
      simpa [iteratedRmComp_succ, covDerivStepComp, frameDirectionalDerivatives] using hstep

end DifferentialGeometry.PDE.RicciFlow
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Evolution/Curvature/Derivatives/Regularity/Basic.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Evolution/Curvature/Derivatives/Regularity/Coordinates.lean ======
section

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow

open Bundle

open DifferentialGeometry.Tensor.Coordinates
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E] [NeZero (Module.finrank Real E)] [CompleteSpace E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I ∞ M] [IsManifold I 1 M]
variable [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M]

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem coordTowerSmooth
    {alpha omega : Real} {hAlphaOmega : alpha < omega}
    {S : SolutionOn (I := I) (M := M)
      (RealTimeInterval.closedOpen alpha omega hAlphaOmega)}
    (hS : IsSolutionOn (I := I) S)
    (x0 : M)
    (t : RealTimeInterval.RegularTime
      (RealTimeInterval.closedOpen alpha omega hAlphaOmega))
    (x : M) (hx : x ∈ chartLeviCivitaGoodSet (I := I) x0)
    (k : Nat) (idx : Fin (4 + k) -> CoordinateIdx (𝕜 := Real) E) :
    ContMDiffAt ((modelWithCornersSelf Real Real).prod I)
      (modelWithCornersSelf Real Real) ∞
      (fun p : Real × M =>
        iteratedRmComp (I := I) (coordinateFrameAt (I := I) x0)
          (solutionChristoffelComponents (I := I) S x0) (solutionCurvatureComponents (I := I) S x0)
          k p.1 p.2 idx)
      ((t : Real), x) := by
  have hxframe : x ∈ coordinateFrameSet (I := I) x0 :=
    chartLeviCivitaGoodSet_mem_baseSet (I := I) hx
  refine iterRmComp_smoothAt (I := I)
    (frame := coordinateFrameAt (I := I) x0)
    (hframe := coordinateFrameAt_isLocalFrame (I := I) x0)
    (hu := coordinateFrameSet_open (I := I) x0) hxframe
    (chr := solutionChristoffelComponents (I := I) S x0)
    (base := solutionCurvatureComponents (I := I) S x0) ?_ ?_ k idx
  · intro i j l
    simpa [solutionChristoffelComponents] using
      coordGammaSmoothInf (I := I) S hS x0 t x hxframe i j l
  · intro slots
    exact coordRmFinSmooth (I := I) hS x0 t x hx slots

end DifferentialGeometry.PDE.RicciFlow
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Evolution/Curvature/Derivatives/Regularity/Coordinates.lean ======
