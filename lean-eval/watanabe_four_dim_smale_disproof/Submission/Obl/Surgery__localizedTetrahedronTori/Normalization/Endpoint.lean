-- Adapted from LOT o069/x0162, 9ead201, Submission/Obl/Surgery__normalizeFramedTorusPeriod/Endpoint.lean.
import Submission.Obl.Surgery__localizedTetrahedronTori.Normalization.Family

namespace Submission.Obl.Surgery__localizedTetrahedronTori.Normalization

open Submission.Lib TetrahedronIntegral ClutchingCylinder FramedTorusCharts
open Surgery__cutTorusClutchingPeriod.Panels Configuration__tetrahedronIntegralProduct.Comparison
open Configuration__existsClutchingPropagator (pull_eq_of_value)
open Set Function Filter Topology
open scoped ContDiff

noncomputable section

def shiftVector {Y : Type*} [Zero Y] : ℝ × Base × Y := (0,(0,1),0)

theorem add_shiftVector {Y : Type*} [AddZeroClass Y] (w : ℝ × Base × Y) : w + shiftVector = tShift w := by
  simp [Prod.add_def,tShift,shiftVector]

theorem Laws.glues {C A} (h : Laws C A) : Glues A (fun t ↦ C.clutch t) := by
  constructor
  · intro z _ hd
    exact (h.seam z hd).trans (pull_comp_at _ ((smooth_seamMap C).differentiable (by simp) _)
      ((smooth_sFace 0).differentiable (by simp) _)).symm
  · intro z _ _
    have hper (w : Pairs) : pairForm A (w + shiftVector) = pairForm A w :=
      CutRim.pull_periodic CylinderExchange.coordinates shiftVector shiftVector (fun w ↦ by rw [add_shiftVector,add_shiftVector]; rfl)
        A (fun w ↦ by rw [add_shiftVector,h.periodic]) w
    have he : tFace 1 = fun w ↦ tFace 0 w + shiftVector := by
      funext w; simp [tFace,liftBase,Face.base,shiftVector,Prod.add_def]
    change pull (tFace 1) (pairForm A) z = pull (tFace 0) (pairForm A) z
    simp only [he,pull,hper,fderiv_add_const]

abbrev endpoint (A : ThreeForm Polars) (a : ℝ) := sliced A (Face.base 0 a)
theorem Laws.endPeriodic {C A} (h : Laws C A) (b s : ℝ) (x : E) (ρ : ℝ) (u : E) :
    Periodic (fun t ↦ endpoint A b ((s,t),x,ρ,u)) 1 := by
  intro t
  let z : PolarChart := ((s,t),x,ρ,u)
  have he : ((s,t+1),x,ρ,u) = z+CutCap.periodVector := by simp [z,CutCap.periodVector,Prod.add_def]
  change pull (Prod.mk b) A ((s,t+1),x,ρ,u) = pull (Prod.mk b) A z
  rw [he]
  exact CutRim.pull_periodic (Prod.mk b) CutCap.periodVector shiftVector (fun w ↦ by simp [shiftVector,CutCap.periodVector,Prod.add_def])
    A (fun w ↦ by rw [add_shiftVector,h.periodic]) z

theorem Laws.endClosed {C A} (h : Laws C A) {b : ℝ} (hb : b ∈ Icc 0 1) {z : PairChart}
    (hq : z.1 ∈ square) (hd : z.2.1 ≠ z.2.2) : extDeriv (interior (endpoint A b)) z = 0 := by
  have he : interior (endpoint A b) =ᶠ[𝓝 z] pull (endMap b) (pairForm A) := by
    filter_upwards [(isOpen_ne_fun (f := fun w : PairChart ↦ w.2.1) (g := fun w ↦ w.2.2) (by fun_prop) (by fun_prop)).mem_nhds hd]
      with w hw using interior_sliced A (Face.smooth_base 0 b) hw
  exact he.extDeriv_eq.trans (((h.regular (endMap b z) hb hq hd).pullback
    (f := endMap b) (contDiffAt_const.prodMk contDiffAt_id)).2)

theorem Laws.endSeam {C A} (h : Laws C A) (b : ℝ) (z : ℝ × E × E) (hd : z.2.1 ≠ z.2.2) :
    pull (fun w : ℝ × E × E ↦ ((1,w.1),w.2)) (interior (endpoint A b)) z =
    pull (fun w : ℝ × E × E ↦ ((0,w.1),C.clutch w.1 w.2.1,C.clutch w.1 w.2.2)) (interior (endpoint A b)) z := by
  let j (w : ℝ × E × E) : PairChart := ((b,w.1),w.2)
  let l (w : ℝ × E × E) : PairChart := ((1,w.1),w.2)
  let r (w : ℝ × E × E) : PairChart := ((0,w.1),C.clutch w.1 w.2.1,C.clutch w.1 w.2.2)
  have hj : ContDiff ℝ ∞ j := by unfold j; fun_prop
  have hl : ContDiff ℝ ∞ l := by unfold l; fun_prop
  have hr : ContDiff ℝ ∞ r := (contDiff_const.prodMk contDiff_fst).prodMk
    ((C.smooth_clutch.comp (f := fun w : ℝ × E × E ↦ (w.1,w.2.1)) (by fun_prop)).prodMk
      (C.smooth_clutch.comp (f := fun w : ℝ × E × E ↦ (w.1,w.2.2)) (by fun_prop)))
  rw [pull_interior_sliced A (Face.smooth_base 0 b) (f := l) (hl.differentiable (by simp) _) hd,
    pull_interior_sliced A (Face.smooth_base 0 b) (f := r) (hr.differentiable (by simp) _) ((C.clutch _).injective.ne hd)]
  change pull (sFace 1 ∘ j) _ z = pull (seamRight C ∘ j) _ z
  rw [← pull_comp_at _ (hj.differentiable (by simp) _) ((smooth_sFace 1).differentiable (by simp) _),
    ← pull_comp_at _ (hj.differentiable (by simp) _) ((smooth_seamRight C).differentiable (by simp) _)]
  exact pull_eq_of_value j (h.seam _ hd)

theorem Cylinder.endCollision {A} (H : Cylinder A) {b : ℝ} (hb : b ∈ Icc 0 1) {z : PairChart}
    (hq : z.1 ∈ square) (hu : z.2.2 ≠ 0) :
    pull FamilyCollision.normalizedCollision (endpoint A b) z = ang (fun w : PairChart ↦ H.frame (b,w.1,w.2.1) w.2.2) z := by
  have h := CylinderExchange.pull_commute A (f := FamilyCollision.normalizedCollision) (g := Prod.mk b)
    (j := Prod.mk b) (l := CylinderExchange.collisionMap) rfl (FamilyCollision.smooth_normalizedCollision hu)
    (contDiffAt_const.prodMk contDiffAt_id) (contDiffAt_const.prodMk contDiffAt_id) (FamilyDirections.smooth_collisionMap hu)
  exact h.trans ((pull_eq_of_value (Prod.mk b) (H.collision _ hb hq hu)).trans
    (test_ang _ ((differentiableAt_const _).prodMk differentiableAt_id) (smooth_applied H.smooth_frame)))

end
end Submission.Obl.Surgery__localizedTetrahedronTori.Normalization
