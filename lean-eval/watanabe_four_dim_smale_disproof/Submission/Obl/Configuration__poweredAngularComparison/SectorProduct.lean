import Submission.Obl.Configuration__poweredAngularComparison.GeneralEdges
import Submission.Obl.Configuration__poweredAngularComparison.Graph

namespace Submission.Obl.Configuration__poweredAngularComparison.GapSector

open Set Filter Topology NormedSpace
open Submission.Lib TetrahedronIntegral AngularPairBoundary DiskGraphCalculus CubicalGraphStokes
open Submission.Obl.Configuration__existsClutchingPropagator
open scoped ContDiff

noncomputable section

def assemble {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (F : Fin 6 → ThreeForm X) (x : X) :
    X [⋀^Fin 18]→L[ℝ] ℝ := numberedEdgeWedge finProdFinEquiv (fun e ↦ F e x)

private theorem smooth_numbered_prod {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {k m : ℕ}
    (b : Fin k × Fin 3 ≃ Fin m) {F : Fin k → ThreeForm X} {n : WithTop ℕ∞} (h : ∀ e, ContDiff ℝ n (F e)) :
    ContDiff ℝ n (fun x ↦ numberedEdgeWedge b (fun e ↦ F e x)) := by
  have hh : ContDiff ℝ n (fun x e ↦ F e x) := contDiff_pi.mpr h
  exact (reindexSlots (P := X) b).contDiff.comp (contDiff_edgeWedge.comp hh)

theorem smooth_assemble {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {F : Fin 6 → ThreeForm X}
    {n : WithTop ℕ∞} (hF : ∀ e, ContDiff ℝ n (F e)) : ContDiff ℝ n (assemble F) :=
  smooth_numbered_prod finProdFinEquiv hF

theorem graphEdge_chart (O : Order) (e : Fin 6) :
    graphEdge e ∘ chart 3 O = rawPair O (edgeLeft e).succ (edgeRight e).succ := by
  funext x
  change (chart 3 O x ((0 : Fin 3).castAdd 16),(chart 3 O x ((1 : Fin 3).castAdd 16),
    chart 3 O x ((2 : Fin 3).castAdd 16)),point 3 _ (chart 3 O x),point 3 _ (chart 3 O x)) = _
  rw [chart_front,chart_front,chart_front,point_chart,point_chart]
  rfl

variable {p : SmoothLoop} {A : ThreeForm (ℝ × PolarChart)} {K : ThreeForm (ℝ × E)}

structure EdgeExtensions (O : Order) (A : ThreeForm (ℝ × PolarChart)) where
  edge : Fin 6 → ThreeForm Z
  smooth : ∀ e, ContDiff ℝ 1 (edge e)
  eqOn : ∀ e, EqOn (edge e) (edgePull O (edgeLeft e).succ (edgeRight e).succ A) (box 3)

theorem edgeExtensions_nonempty (O : Order) (H : SmoothExterior p A K) : Nonempty (EdgeExtensions O A) := by
  have h (e : Fin 6) := exists_edgeExtension H O (Fin.succ_ne_zero (edgeLeft e))
    (Fin.succ_ne_zero (edgeRight e)) (source_ne_target (Sum.inl e))
  choose F hs he using h
  exact ⟨⟨F,hs,he⟩⟩

variable {O : Order} (F : EdgeExtensions O A)

theorem EdgeExtensions.finite (H : SmoothExterior p A K) {z : Z} (hz : z ∈ closedBox 3) (e : Fin 6)
    (hi : ¬pole O (edgeLeft e).succ z) (hj : ¬pole O (edgeRight e).succ z) :
    F.edge e z = pull (polarSector O (edgeLeft e).succ (edgeRight e).succ) A z := by
  have hn := source_ne_target (Sum.inl e)
  apply extension_value hz (F.smooth e).continuous.continuousAt _ (F.eqOn e)
  · filter_upwards [self_mem_nhdsWithin] with y hy
    exact (edgePull_finite O _ _ hn (pos_scales hy)).symm
  · apply ContDiffAt.continuousAt (𝕜 := ℝ) (n := ∞)
    apply smoothAt_pull _ (smooth_polarSector O hn hz hi hj)
    exact H.smooth _ ((closedBox_mem hz).1 0) _ (base_mem hz) (radius_nonneg O _ _ (scales_nonneg hz))
      (norm_normalize (unitVector_ne O hn (scales_nonneg hz)))

theorem EdgeExtensions.far (H : SmoothExterior p A K) {z : Z} (hz : z ∈ closedBox 3) (e : Fin 6)
    (h : pole O (edgeLeft e).succ z ∨ pole O (edgeRight e).succ z) :
    F.edge e z = angular K clock (farVector p O z (edgeLeft e).succ (edgeRight e).succ) z := by
  apply extension_value hz (F.smooth e).continuous.continuousAt _ (F.eqOn e)
    (angular_far_germ H O hz (Fin.succ_ne_zero _) (Fin.succ_ne_zero _) (source_ne_target (.inl e)) h).symm
  exact (smooth_movingAngle smooth_clock.contDiffAt (smooth_farVector _ _ _ _ _)
    (farVector_ne p O hz (source_ne_target (.inl e)) h) (H.smooth_angular _ ((closedBox_mem hz).1 0))).continuousAt

theorem EdgeExtensions.agrees (H : SmoothExterior p A K) {z : Z} (hz : z ∈ closedBox 3) (hs : ∀ i, 0 < scales z i) :
    assemble F.edge z = SectorCutoffIntegration.pullForm (chart 3 O) (cylinderGraphForm A graphEdge) z := by
  have Hn (i j : Fin 5) : denominator O i j (scales z) ≠ 0 := (segment_pos hs _ _).ne'
  have he (e : Fin 6) : F.edge e z = pull (graphEdge e ∘ chart 3 O) (ClutchingCylinder.pairForm A) z := by
    rw [F.finite H hz e (Hn _ _) (Hn _ _),graphEdge_chart]
    exact (edgePull_finite O _ _ (source_ne_target (.inl e)) hs).symm
  change numberedEdgeWedge _ _ = _
  rw [funext he]
  exact cylinderGraph_comp A ((smoothAt_chart 3 O hs).differentiableAt (by simp)) (fun e ↦ (smooth_graphEdge e).differentiable (by simp) _)

end
end Submission.Obl.Configuration__poweredAngularComparison.GapSector
