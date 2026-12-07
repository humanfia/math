import Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels.MixedAngular
import Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels.LocalAngularData
import Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels.FiniteFlux

/- Adapted from this LOT tree, o003, x0008 at d9c9e16, AngularFaces.lean. -/

/-!
# Finite collision faces for a time-dependent angular trace

On the total collision face the time and three relative four-vectors
determine all six edges. On a proper face the pair exchange law suffices.
Together these give all signed finite-face coefficients, including corners.
-/

namespace Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels

open Submission.Obl.Configuration__tetrahedronIntegralProduct.Sectors
open Submission.Lib.TetrahedronIntegral Submission.Lib.ClutchingCylinder
open Submission.Lib.AngularPairBoundary Submission.Lib.DiskGraphForms
open Submission.Lib.CubicalGraphStokes Submission.Lib.GraphCutoffFlux
open Set
open Function hiding graph
open scoped ContDiff

open Submission.Obl.Configuration__tetrahedronIntegralProduct.Sectors.CylinderSector (framedPoint graph)

noncomputable section

def fixedFamily (p : SmoothLoop) : SmoothFamily p p where
  slice := fun _ ↦ p
  start := rfl
  finish := rfl
  smooth_motion := p.smooth_motion.comp contDiff_snd
  smooth_frame := p.smooth_frame.comp contDiff_snd

namespace CylinderSector

variable {P Q : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q]
variable (s : CylinderSector P) {p : SmoothLoop} {A : ThreeForm (ℝ × PolarChart)} {K : ThreeForm (ℝ × E)}

theorem edge_trace_angular_collision_of_local (hA : LocalAngularTraces p A K) {i j : Fin 4} (h : i ≠ j)
    {g : Q → P} {x : Q} (hg : DifferentiableAt ℝ g x) (hx : s.valid (g x))
    (hface : ∀ y, s.scale h (g y) = 0) :
    pull g (s.edge A h) x = angular K (s.time ∘ g) (fun y ↦
      p.frame (s.base (g y),s.point i (g y)) (s.vector h (g y))) x := by
  let F := s.collisionData h ∘ g
  let frame (z : ℝ × PairChart) := p.frame (z.2.1,z.2.2.1) z.2.2.2
  have hinput : ContDiff ℝ ∞ (fun z : ℝ × PairChart ↦ (z.2.1,z.2.2.1)) := by fun_prop
  have hv : ContDiff ℝ ∞ (fun z : ℝ × PairChart ↦ z.2.2.2) := by fun_prop
  have hf : ContDiff ℝ ∞ frame := (p.smooth_frame.comp hinput).clm_apply hv
  rw [s.edge_trace_collision_pull _ h hg hx hface]
  change (pull collisionInsert A (F x)).compContinuousLinearMap (fderiv ℝ F x) = _
  rw [show pull collisionInsert A (F x) = angular K Prod.fst frame (F x) from
    hA.collision _ hx.1 hx.2.1 (s.vector_ne h hx)]
  exact MixedAngular.pull_angular K (((s.smooth_collisionData h).differentiable (by simp) _).comp x hg)
    differentiableAt_fst (hf.differentiable (by simp) _)

theorem edge_trace_angular_total_of_local (hA : LocalAngularTraces p A K) {i j : Fin 4} (h : i ≠ j)
    {g : Q → P} {x : Q} (hg : DifferentiableAt ℝ g x) (hx : s.valid (g x))
    (hface : ∀ y, s.ratios (g y) 0 = 0) (hpos : ∀ k ≠ 0, 0 < s.ratios (g x) k) :
    pull g (s.edge A h) x = angular K (s.time ∘ g)
      (fun y ↦ s.framedPoint (fixedFamily p) j (g y) - s.framedPoint (fixedFamily p) i (g y)) x := by
  let H := fixedFamily p
  let d (y : Q) := s.tangentFrame H (g y) (s.vector h (g y))
  let r (y : Q) := s.shapeScale h (g y)
  have hscale (y) : s.scale h (g y) = 0 := sectorScale_zero_of_ratio s.ranks (hface y) (Fin.zero_le _)
  have hcenter : (fun y ↦ p.frame (s.base (g y),s.point i (g y)) (s.vector h (g y))) = d := by
    funext y
    rw [s.point_eq_center i (hface y)]
    rfl
  have he : (fun y ↦ s.framedPoint H j (g y) - s.framedPoint H i (g y)) = fun y ↦ r y • d y := by
    funext y
    rw [framedPoint,framedPoint,← map_sub,s.shape_chord h (g y),map_smul]
  rw [s.edge_trace_angular_collision_of_local hA h hg hx hscale,hcenter]
  change angular K (s.time ∘ g) d x = angular K (s.time ∘ g) (fun y ↦ s.framedPoint H j (g y) - s.framedPoint H i (g y)) x
  rw [he]
  exact (MixedAngular.pos_smul K (s.time ∘ g) d
    ((s.smooth_shapeScale h).continuous.continuousAt.comp hg.continuousAt) (s.shapeScale_pos h hpos)).symm

theorem graph_trace_angular_total_of_local (hA : LocalAngularTraces p A K) {g : Q → P} {x : Q}
    (hg : DifferentiableAt ℝ g x) (hx : s.valid (g x)) (hface : ∀ y, s.ratios (g y) 0 = 0)
    (hpos : ∀ k ≠ 0, 0 < s.ratios (g x) k) :
    (s.graph A (g x)).compContinuousLinearMap (fderiv ℝ g x) = 0 := by
  let pts (y : Q) (i : Fin 4) := s.framedPoint (fixedFamily p) i (g y)
  have hpts (i) : DifferentiableAt ℝ (fun y ↦ pts y i) x :=
    ((s.smooth_framedPoint (fixedFamily p) i).differentiable (by simp) _).comp x hg
  rw [graph,← edgeWedge_pullback]
  have he (e) : (s.edge A (endpoints_distinct e) (g x)).compContinuousLinearMap (fderiv ℝ g x) =
      AngularRank.edgeForms K (s.time ∘ g) pts firstVertex lastVertex x e :=
    s.edge_trace_angular_total_of_local hA (endpoints_distinct e) hg hx hface hpos
  rw [funext he]
  exact AngularRank.wedge_zero K firstVertex lastVertex ((s.smooth_time.differentiable (by simp) _).comp x hg)
    hpts (fun e ↦ s.framedPoint_distinct (fixedFamily p) (endpoints_distinct e) hx hpos) (by decide)

theorem angular_normalCoefficient_zero_of_local (s : CylinderSector (Coord 19)) (hA : LocalAngularTraces p A K) (slots : Fin 3 ↪ Fin 19)
    (hr : ∀ x l, s.ratios x l = x (slots l)) {a b : Coord 19} (ha : ∀ k, a (slots k) = 0) (hb : ∀ k, 0 < b (slots k))
    (hdom : ∀ x ∈ Icc a b, s.valid x) (k : Fin 3) {x : Coord 19} (hx : x ∈ Icc a b) (hz : x (slots k) = 0) :
    normalCoefficients (s.numberedGraph A) (slots k) x = 0 :=
  s.normalCoefficient_zero_of_traces hA.smooth hA.symmetric (fun hd hv hf hp ↦ s.graph_trace_angular_total_of_local hA hd hv hf hp)
    slots hr ha hb hdom k hx hz

theorem finiteSectorConditions_of_local (hA : LocalAngularTraces p A K) (hc : PairFormClosed A) : FiniteSectorConditions A :=
  ⟨hA.smooth,hc,hA.symmetric,fun s _ _ hg hv hf hp ↦ s.graph_trace_angular_total_of_local hA hg hv hf hp⟩

theorem edge_trace_angular_collision (hA : Traces p A K) {i j : Fin 4} (h : i ≠ j)
    {g : Q → P} {x : Q} (hg : DifferentiableAt ℝ g x) (hx : s.valid (g x))
    (hface : ∀ y, s.scale h (g y) = 0) :
    pull g (s.edge A h) x = angular K (s.time ∘ g) (fun y ↦
      p.frame (s.base (g y),s.point i (g y)) (s.vector h (g y))) x :=
  s.edge_trace_angular_collision_of_local (LocalAngularTraces.ofTraces hA) h hg hx hface

theorem edge_trace_angular_total (hA : Traces p A K) {i j : Fin 4} (h : i ≠ j)
    {g : Q → P} {x : Q} (hg : DifferentiableAt ℝ g x) (hx : s.valid (g x))
    (hface : ∀ y, s.ratios (g y) 0 = 0) (hpos : ∀ k ≠ 0, 0 < s.ratios (g x) k) :
    pull g (s.edge A h) x = angular K (s.time ∘ g)
      (fun y ↦ s.framedPoint (fixedFamily p) j (g y) - s.framedPoint (fixedFamily p) i (g y)) x :=
  s.edge_trace_angular_total_of_local (LocalAngularTraces.ofTraces hA) h hg hx hface hpos

theorem graph_trace_angular_total (hA : Traces p A K) {g : Q → P} {x : Q}
    (hg : DifferentiableAt ℝ g x) (hx : s.valid (g x)) (hface : ∀ y, s.ratios (g y) 0 = 0)
    (hpos : ∀ k ≠ 0, 0 < s.ratios (g x) k) :
    (s.graph A (g x)).compContinuousLinearMap (fderiv ℝ g x) = 0 :=
  s.graph_trace_angular_total_of_local (LocalAngularTraces.ofTraces hA) hg hx hface hpos

theorem angular_normalCoefficient_zero (s : CylinderSector (Coord 19)) (hA : Traces p A K) (slots : Fin 3 ↪ Fin 19)
    (hr : ∀ x l, s.ratios x l = x (slots l)) {a b : Coord 19} (ha : ∀ k, a (slots k) = 0) (hb : ∀ k, 0 < b (slots k))
    (hdom : ∀ x ∈ Icc a b, s.valid x) (k : Fin 3) {x : Coord 19} (hx : x ∈ Icc a b) (hz : x (slots k) = 0) :
    normalCoefficients (s.numberedGraph A) (slots k) x = 0 :=
  s.angular_normalCoefficient_zero_of_local (LocalAngularTraces.ofTraces hA) slots hr ha hb hdom k hx hz

theorem finiteSectorConditions_of_angular (hA : Traces p A K) (hc : PairFormClosed A) : FiniteSectorConditions A :=
  finiteSectorConditions_of_local (LocalAngularTraces.ofTraces hA) hc

end CylinderSector

end

end Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels
