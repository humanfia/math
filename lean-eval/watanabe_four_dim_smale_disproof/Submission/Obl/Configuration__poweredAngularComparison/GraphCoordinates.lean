import Submission.Lib.OrderedGapStokes
import Submission.Obl.Configuration__existsClutchingPropagator.LocalAngular
import Submission.Obl.Configuration__poweredAngularComparison.Scales

/-! Coordinate projections and pullbacks for a general cylinder eighteen-form. -/

namespace Submission.Obl.Configuration__poweredAngularComparison.GapSector

open Submission.Lib TetrahedronIntegral CubicalGraphStokes DiskGraphCalculus
open Submission.Obl.Configuration__existsClutchingPropagator
open Set Filter NormedSpace
open scoped Topology ContDiff

noncomputable section

def graphEdge (e : Fin 6) (x : Coords 19) : ℝ × PairChart :=
  (x 0, (x 1,x 2), point 3 (source (.inl e)) x, point 3 (target (.inl e)) x)

theorem smooth_graphEdge (e : Fin 6) : ContDiff ℝ ∞ (graphEdge e) :=
  (contDiff_apply ℝ _ 0).prodMk (((contDiff_apply ℝ _ 1).prodMk (contDiff_apply ℝ _ 2)).prodMk
    ((smooth_point 3 _).prodMk (smooth_point 3 _)))

theorem smooth_numbered {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {k n : ℕ} {r : WithTop ℕ∞} (b : Fin k × Fin 3 ≃ Fin n) (A : Fin k → ThreeForm P) {z : P}
    (h : ∀ e, ContDiffAt ℝ r (A e) z) :
    ContDiffAt ℝ r (fun y ↦ numberedEdgeWedge b (fun e ↦ A e y)) z := by
  have hh : ContDiffAt ℝ r (fun y e ↦ A e y) z := contDiffAt_pi.mpr h
  exact (reindexSlots (P := P) b).contDiff.contDiffAt.comp z
    ((contDiff_edgeWedge (k := k) (P := P)).contDiffAt.comp z hh)

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem numbered_comp {k n : ℕ} (b : Fin k × Fin 3 ≃ Fin n) (a : Fin k → Y [⋀^Fin 3]→L[ℝ] ℝ)
    (L : X →L[ℝ] Y) :
    numberedEdgeWedge b (fun e ↦ (a e).compContinuousLinearMap L) =
      (numberedEdgeWedge b a).compContinuousLinearMap L := by
  ext v
  change DiskGraphForms.edgeWedge (fun e ↦ (a e).compContinuousLinearMap L) (v ∘ b) =
    DiskGraphForms.edgeWedge a ((L ∘ v) ∘ b)
  rw [DiskGraphForms.edgeWedge_pullback]
  rfl

theorem cylinderGraph_comp (A : ThreeForm (ℝ × PolarChart)) {f : X → Y} {e : Fin 6 → Y → ℝ × PairChart}
    {x : X} (hf : DifferentiableAt ℝ f x) (he : ∀ j, DifferentiableAt ℝ (e j) (f x)) :
    cylinderGraphForm A (fun j ↦ e j ∘ f) x =
      (cylinderGraphForm A e (f x)).compContinuousLinearMap (fderiv ℝ f x) := by
  have h (j : Fin 6) : pull (e j ∘ f) (ClutchingCylinder.pairForm A) x =
      (pull (e j) (ClutchingCylinder.pairForm A) (f x)).compContinuousLinearMap (fderiv ℝ f x) :=
    (pull_compose _ hf (he j)).symm
  unfold cylinderGraphForm
  rw [funext h, numbered_comp]

def chartOrder (O : OrderedGapStokes.Order) : Order := ⟨O.place,O.rank⟩

theorem chartOrder_chart (m : ℕ) (O : OrderedGapStokes.Order) :
    chart m (chartOrder O) = OrderedGapStokes.chart m O := rfl

theorem physicalVertex (x : Coords 19) (i : Fin 4) : vertex (OrderedGapStokes.total x) i = point 3 i.succ x := by
  ext d
  change x (Fin.succ ⟨2+4*i.val+d.val,by omega⟩) = x (Fin.natAdd 3 (finProdFinEquiv (i,d)))
  apply congrArg x
  apply Fin.ext
  change 2+4*i.val+d.val+1 = 3+(d.val+4*i.val)
  omega

theorem libGraph_eq (A : ThreeForm (ℝ × PolarChart)) :
    OrderedGapStokes.graph A = cylinderGraphForm A graphEdge := by
  unfold OrderedGapStokes.graph
  apply congrArg (cylinderGraphForm A)
  funext e y
  change (y 0,(y 1,y 2),vertex (OrderedGapStokes.total y) (edgeLeft e),vertex (OrderedGapStokes.total y) (edgeRight e)) = _
  rw [physicalVertex,physicalVertex]
  rfl


end
end Submission.Obl.Configuration__poweredAngularComparison.GapSector
