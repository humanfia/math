import Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels.MovingComparison
import Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels.OrdinaryTraces

/-! Cutoff flux for a cylinder of framed forms with arbitrary base-side traces. -/

namespace Submission.Obl.Surgery__normalizeFramedTorusPeriod

open Submission.Lib Submission.Lib.TetrahedronIntegral Submission.Lib.ClutchingCylinder
open Submission.Lib.CubicalGraphStokes Submission.Lib.DiskGraphForms Submission.Lib.DiskGraphCalculus
open Submission.Lib.GraphCutoffFlux Submission.Lib.SectorCutoffIntegration
open Submission.Obl.Configuration__tetrahedronIntegralProduct.Sectors
open Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels
open Set Filter Topology
open scoped ContDiff

noncomputable section

abbrev Pairs := ℝ × PairChart
abbrev Polars := ℝ × PolarChart
abbrev Field := ℝ × Base × E → E →L[ℝ] E

def applied (M : Field) (v : Pairs) := M (v.1,v.2.1,v.2.2.1) v.2.2.2

theorem smooth_applied {M : Field} (h : ContDiff ℝ ∞ M) : ContDiff ℝ ∞ (applied M) :=
  (h.comp (f := fun v : Pairs ↦ (v.1,v.2.1,v.2.2.1)) (by fun_prop)).clm_apply (by fun_prop)

structure Cylinder (A : ThreeForm Polars) where
  frame : Field
  smooth_frame : ContDiff ℝ ∞ frame
  injective : ∀ a ∈ Icc (0:ℝ) 1, ∀ q ∈ square, ∀ x, Function.Injective (frame (a,q,x))
  smooth : PolarFormSmooth A
  closed : PairFormClosed A
  symmetric : PairFormSymmetric A
  collision : ∀ z : Pairs, z.1 ∈ Icc 0 1 → z.2.1 ∈ square → z.2.2.2 ≠ 0 →
    pull CylinderSector.collisionInsert A z = pull (applied frame) DiskAngular.normalizedAngular z
  position : ExteriorPosition
  exterior : ∃ r > (1:ℝ), position.Exterior A constantAngular r

variable {A : ThreeForm Polars}

open Submission.Obl.Configuration__tetrahedronIntegralProduct.Sectors.CylinderSector
  (graph reindexed_pull_of_eq cylinderPull_edges)

open Surgery__cutTorusClutchingPeriod.Panels.CylinderSector
open private numberedPositionedEnd_edges from Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels.MovingEndFaces

theorem Cylinder.finiteConditions (H : Cylinder A) : CylinderSector.FiniteSectorConditions A := by
  refine ⟨H.smooth,H.closed,H.symmetric,?_⟩
  intro s g x hg hx hface hpos
  let F (y : Coord 19) := H.frame (s.time y,s.base y,s.center y)
  have hF : ContDiff ℝ ∞ F := H.smooth_frame.comp (s.smooth_time.prodMk (s.smooth_base.prodMk s.smooth_center))
  have hinj := H.injective _ hx.1 _ hx.2.1 (s.center (g x))
  let pts (y : Coord 19) (i : Fin 4) := F (g y) (s.shapePoint i (g y))
  have hs (i : Fin 4) : DifferentiableAt ℝ (fun y ↦ pts y i) x :=
    ((hF.clm_apply (s.smooth_shapePoint i)).differentiable (by simp) _).comp _ hg
  have hd {i j : Fin 4} (h : i ≠ j) : pts x i ≠ pts x j := by
    intro he
    have eq := hinj he
    have hc := s.shape_chord h (g x)
    rw [eq,sub_self] at hc
    exact (smul_ne_zero (s.shapeScale_pos h hpos).ne' (s.vector_ne h hx)) hc.symm
  have edge {i j : Fin 4} (h : i ≠ j) : pull g (s.edge A h) x =
      pull (fun y ↦ pts y j - pts y i) DiskAngular.normalizedAngular x := by
    let J := s.collisionData h ∘ g
    have hJ := ((s.smooth_collisionData h).differentiable (by simp) _).comp _ hg
    rw [s.edge_trace_collision_pull A h hg hx (fun y ↦ sectorScale_zero_of_ratio s.ranks (hface y) (Fin.zero_le _))]
    change pull J (pull CylinderSector.collisionInsert A) _ = _
    rw [Submission.Obl.Configuration__existsClutchingPropagator.pull_eq_of_value J
      (H.collision _ hx.1 hx.2.1 (s.vector_ne h hx)),
      pull_comp_at _ hJ ((smooth_applied H.smooth_frame).differentiable (by simp) _)]
    let d (y : Coord 19) := F (g y) (s.vector h (g y))
    have h₁ : applied H.frame ∘ J = d := by
      funext y
      change H.frame (_,_,s.point i (g y)) _ = _
      rw [s.point_eq_center i (hface y)]
      rfl
    have h₂ : (fun y ↦ pts y j - pts y i) = fun y ↦ s.shapeScale h (g y) • d y := by
      funext y
      change F _ _ - F _ _ = _
      rw [← map_sub,s.shape_chord h,map_smul]
    rw [h₁,h₂]
    exact (normalizedAngular_pull_pos_smul (((s.smooth_shapeScale h).differentiable (by simp) _).comp _ hg)
      (((hF.clm_apply (s.smooth_vector h)).differentiable (by simp) _).comp _ hg)
      (s.shapeScale_pos h hpos) (fun he ↦ s.vector_ne h hx (hinj (he.trans (F _).map_zero.symm)))).symm
  rw [graph,← edgeWedge_pullback]
  have he (e) : (s.edge A (endpoints_distinct e) (g x)).compContinuousLinearMap (fderiv ℝ g x) =
      internalEdgeForm firstVertex lastVertex pts x e := edge (endpoints_distinct e)
  rw [funext he]
  exact totalCollision_internal firstVertex lastVertex hs (fun e ↦ hd (endpoints_distinct e))


/-- One-vertex ends only use smoothness, exchange and the exterior position. -/
def Cylinder.escape (H : Cylinder A) (p : SmoothLoop) (s : Surgery__cutTorusClutchingPeriod.Panels.CylinderSector (Coord 19))
    {a f : Fin 4} (af : a ≠ f) {R : ℝ} (hR : 1 < R)
    (hext : H.position.Exterior A constantAngular R)
    (hV : s.separatedOnEnd af H.position p R) : s.EscapeExtension af (fixedFamily p) A R where
  form := s.numberedPositionedEnd af H.position A constantAngular
  face := s.positionedEnd_normalCoefficient_zero af
  smooth := by
    intro x hx hg
    apply (reindexSlots (P := Coord 19) (finProdFinEquiv : Fin 6 × Fin 3 ≃ Fin 18)).contDiff.contDiffAt.comp x
    apply smoothAt_edge_product
    intro e
    unfold positionedEndEdge
    have hlong (i : Fin 4) : ContDiffAt ℝ ∞ (s.positionedLongEdge af H.position constantAngular i) x :=
      MixedAngular.smoothAt _ s.smooth_time.contDiffAt (s.smoothAt_positionedResidual af H.position i hx)
        (hV hx hg i) (fun u _ ↦ smoothAt_constantAngular _)
    split
    · apply hlong
    split
    · apply hlong
    · exact s.smoothAt_edge_of_regular H.smooth _ hx
  pull_eq := by
    intro x hx hg hp hb
    let F (e : Fin 6) := pull (cylinderEdge e) (pairForm A) (s.openedChart af x)
    have hΦ := (s.smoothAt_openedChart af hx (sectorScale_pos _ hp _)).differentiableAt (by simp)
    have eqp {i j : Fin 4} (h : i ≠ j) :
        s.positionedEndEdge af H.position A constantAngular h x = pull (s.openedPair af i j) (pairForm A) x := by
      have hr : 0 < s.scale af x := sectorScale_pos _ hp _
      by_cases hi : i = f
      · subst i
        rw [s.openedPair_far_first af h.symm]
        simp only [positionedEndEdge,eq_self,ite_true]
        apply (s.positionedLongEdge_eq_pair af hR hext hx hg hr hb j).trans
        exact pull_symmetric_pair H.symmetric (s.smooth_time.differentiable (by simp) _) (s.smooth_base.differentiable (by simp) _)
          ((s.smooth_point j).differentiable (by simp) _) ((s.smoothAt_escapePoint af hx hr).differentiableAt (by simp))
          hx.1 hx.2.1 (s.escapePoint_near_ne af hr hg j)
      by_cases hj : j = f
      · subst j
        rw [s.openedPair_far_last af hi]
        simpa [positionedEndEdge,hi] using s.positionedLongEdge_eq_pair af hR hext hx hg hr hb i
      rw [s.openedPair_near af hi hj]
      simpa [positionedEndEdge,hi,hj] using s.edge_eq_pair A h hx (s.points_separated h hx hp)
    have he (e) : s.positionedEndEdge af H.position A constantAngular (endpoints_distinct e) x =
        (F e).compContinuousLinearMap (fderiv ℝ (s.openedChart af) x) := by
      rw [eqp,← s.openedPair_chart af e]
      exact (pull_comp_at (pairForm A) hΦ ((smooth_cylinderEdge e).differentiable (by simp) _)).symm
    -- Use the explicit numbered wedge before chaining the pullbacks, as in
    -- o051 Panels.MovingEndFaces and the o050/x0157 comparison at da6d71c.
    exact (numberedPositionedEnd_edges (s := s) (V := H.position) (A := A) (K := constantAngular) af x).trans
      ((reindexed_pull_of_eq (fun e ↦ s.positionedEndEdge af H.position A constantAngular (endpoints_distinct e) x)
        F (fderiv ℝ (s.openedChart af) x) he).trans (cylinderPull_edges A cylinderEdge (s.openedChart af) x).symm)

theorem Cylinder.cutoff_limit (H : Cylinder A) (p : SmoothLoop) :
    Tendsto (integralCutoffError (n := 18) openCylinder (cylinderGraphForm A cylinderEdge) physicalWeight)
      atTop (𝓝 0) := by
  obtain ⟨r,hr,he⟩ := H.exterior
  obtain ⟨R,hR,hbound⟩ := H.position.exists_bound r
  have hends : HasEscapeExtensions (fixedFamily p) A R := fun s _ _ af ↦
    ⟨H.escape p s af (hr.trans_le hR) (he.mono hR) (fun hx hg i ↦ s.positioned_residual_ne af hbound hx hg i)⟩
  exact cutoff_error_of_cover H.smooth H.closed physicalWeight_spec
    (errorSupportCover_of_sectors H.finiteConditions hends (positionedGraph_zero_two_outside (he.mono hR)) physicalWeight_spec)

end
end Submission.Obl.Surgery__normalizeFramedTorusPeriod
