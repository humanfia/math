-- Adapted from o003/x0008, e31c3a9, Submission/Obl/Disk__nontrivialFundamentalGroup/TotalFace.lean.
import Submission.Obl.Configuration__tetrahedronIntegralProduct.Sectors.ProperFace
import Submission.Obl.Configuration__existsClutchingPropagator.LocalAngular

/-!
# The total-collision trace

Set the overall radial coordinate to one to recover a configuration in the
framed tangent space. On the zero-size face each edge is its angular form;
these six forms factor through three relative four-vectors.
-/

namespace Submission.Obl.Configuration__tetrahedronIntegralProduct.Sectors.CylinderSector

open Submission.Lib.TetrahedronIntegral Submission.Lib.ClutchingCylinder Submission.Lib.DiskGraphForms
open Submission.Lib.DiskAngular Function
open scoped ContDiff

noncomputable section

variable {P Q : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q]
variable (s : CylinderSector P)
variable {p q : SmoothLoop} {u : Propagator p} {v : Propagator q} {H : SmoothFamily p q}

/-- Shape coordinates in a single tangent space, before applying its framing. -/
def shapePoint (i : Fin 4) (x : P) : E := sectorPosition s.projection s.ranks 0
  (update (s.ratios x) 0 1) (s.coords x) (s.order.symm i)

def shapeScale {i j : Fin 4} (h : i ≠ j) (x : P) : ℝ :=
  sectorScale s.ranks (update (s.ratios x) 0 1) (chordGap s.ranks (s.order.symm.injective.ne h))

private theorem smooth_shapeRatios (i : Fin 3) : ContDiff ℝ ∞ (fun x ↦ update (s.ratios x) 0 1 i) := by
  by_cases h : i = 0
  · simp [h,contDiff_const]
  · simpa only [update_of_ne h] using s.smooth_ratios i

theorem smooth_shapePoint (i : Fin 4) : ContDiff ℝ ∞ (s.shapePoint i) :=
  contDiff_sectorPosition _ _ contDiff_const s.smooth_shapeRatios s.smooth_coords _

theorem smooth_shapeScale {i j : Fin 4} (h : i ≠ j) : ContDiff ℝ ∞ (s.shapeScale h) :=
  contDiff_sectorScale _ s.smooth_shapeRatios _

theorem shapeScale_pos {i j : Fin 4} (h : i ≠ j) {x : P} (hpos : ∀ k ≠ 0, 0 < s.ratios x k) :
    0 < s.shapeScale h x := by
  apply sectorScale_pos
  intro k
  by_cases hk : k = 0
  · simp [hk]
  · simpa only [update_of_ne hk] using hpos k hk

theorem shape_chord {i j : Fin 4} (h : i ≠ j) (x : P) :
    s.shapePoint j x - s.shapePoint i x = s.shapeScale h x • s.vector h x := by
  simpa only [shapePoint,shapeScale,vector,chordVector_ignore_initial] using
    chordVector_factor s.projection s.ranks (0 : E) (update (s.ratios x) 0 1) (s.coords x) (s.order.symm.injective.ne h)

theorem point_eq_center (i : Fin 4) {x : P} (h : s.ratios x 0 = 0) : s.point i x = s.center x :=
  sectorPosition_total _ _ _ _ h _

def tangentFrame (H : SmoothFamily p q) (x : P) : E →L[ℝ] E :=
  (H.slice (s.time x)).frame (s.base x,s.center x)

theorem smooth_tangentFrame (H : SmoothFamily p q) : ContDiff ℝ ∞ (s.tangentFrame H) :=
  H.smooth_frame.comp (s.smooth_time.prodMk (s.smooth_base.prodMk s.smooth_center))

private theorem tangentFrame_injective (H : SmoothFamily p q) {x : P} (hx : s.valid x) :
    Injective (s.tangentFrame H x) :=
  Submission.Obl.Configuration__existsClutchingPropagator.frame_injective _ hx.2.1 _

def framedPoint (H : SmoothFamily p q) (i : Fin 4) (x : P) : E := s.tangentFrame H x (s.shapePoint i x)

theorem smooth_framedPoint (H : SmoothFamily p q) (i : Fin 4) : ContDiff ℝ ∞ (s.framedPoint H i) :=
  (s.smooth_tangentFrame H).clm_apply (s.smooth_shapePoint i)

theorem framedPoint_distinct (H : SmoothFamily p q) {i j : Fin 4} (h : i ≠ j) {x : P} (hx : s.valid x)
    (hpos : ∀ k ≠ 0, 0 < s.ratios x k) : s.framedPoint H i x ≠ s.framedPoint H j x := by
  intro he
  have he' := (s.tangentFrame_injective H hx) he
  have hh := s.shape_chord h x
  rw [he',sub_self] at hh
  exact (smul_ne_zero (s.shapeScale_pos h hpos).ne' (s.vector_ne h hx)) hh.symm

theorem edge_trace_total (w : Extension H u v) {i j : Fin 4} (h : i ≠ j)
    {g : Q → P} {x : Q} (hg : DifferentiableAt ℝ g x) (hx : s.valid (g x))
    (hface : ∀ y, s.ratios (g y) 0 = 0) (hpos : ∀ k ≠ 0, 0 < s.ratios (g x) k) :
    pull g (s.edge w.form h) x =
      pull (fun y ↦ s.framedPoint H j (g y) - s.framedPoint H i (g y)) normalizedAngular x := by
  have hscale (y) : s.scale h (g y) = 0 := sectorScale_zero_of_ratio s.ranks (hface y) (Fin.zero_le _)
  rw [s.edge_trace_collapsed w h hg hx hscale]
  let d (y : Q) := s.tangentFrame H (g y) (s.vector h (g y))
  let a (y : Q) := s.shapeScale h (g y)
  have hcenter : (fun y ↦ (H.slice (s.time (g y))).frame (s.base (g y),s.point i (g y)) (s.vector h (g y))) = d := by
    funext y
    rw [s.point_eq_center i (hface y)]
    rfl
  have hp : (fun y ↦ s.framedPoint H j (g y) - s.framedPoint H i (g y)) = fun y ↦ a y • d y := by
    funext y
    rw [framedPoint,framedPoint,← map_sub,s.shape_chord h (g y),map_smul]
  rw [hcenter,hp]
  have hd : DifferentiableAt ℝ d x := (((s.smooth_tangentFrame H).clm_apply (s.smooth_vector h)).differentiable (by simp) _).comp x hg
  have hn : d x ≠ 0 := by
    simpa only [d,map_zero] using (s.tangentFrame_injective H hx).ne (s.vector_ne h hx)
  exact (normalizedAngular_pull_pos_smul (((s.smooth_shapeScale h).differentiable (by simp) _).comp x hg)
    hd (s.shapeScale_pos h hpos) hn).symm

/-- On the total-collision face, with the two successive ratios positive,
the pullback of the actual six-edge cylinder form vanishes. -/
theorem graph_trace_total (w : Extension H u v) {g : Q → P} {x : Q}
    (hg : DifferentiableAt ℝ g x) (hx : s.valid (g x)) (hface : ∀ y, s.ratios (g y) 0 = 0)
    (hpos : ∀ k ≠ 0, 0 < s.ratios (g x) k) :
    (s.graph w.form (g x)).compContinuousLinearMap (fderiv ℝ g x) = 0 := by
  let pts (y : Q) (i : Fin 4) := s.framedPoint H i (g y)
  have hpts (i) : DifferentiableAt ℝ (fun y ↦ pts y i) x :=
    ((s.smooth_framedPoint H i).differentiable (by simp) _).comp x hg
  rw [graph,← edgeWedge_pullback]
  have he (e) : (s.edge w.form (endpoints_distinct e) (g x)).compContinuousLinearMap (fderiv ℝ g x) =
      internalEdgeForm firstVertex lastVertex pts x e := s.edge_trace_total w (endpoints_distinct e) hg hx hface hpos
  rw [funext he]
  exact totalCollision_internal firstVertex lastVertex hpts (fun e ↦ s.framedPoint_distinct H (endpoints_distinct e) hx hpos)

end

end Submission.Obl.Configuration__tetrahedronIntegralProduct.Sectors.CylinderSector
