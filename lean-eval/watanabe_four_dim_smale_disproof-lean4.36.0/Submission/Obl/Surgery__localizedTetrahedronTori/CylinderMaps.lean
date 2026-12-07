import Submission.Obl.Surgery__localizedTetrahedronTori.PhysicalSeams
import Submission.Obl.Surgery__localizedTetrahedronTori.PhysicalWeights
import Submission.Obl.Surgery__localizedTetrahedronTori.MarkedPairFrame
import Submission.Obl.Surgery__localizedTetrahedronTori.CylinderPeriod

/-! The actual switch maps on the cut cylinder. Flattening the vertical
clock and applying its inverse isotopy makes each pair map, each room
weight, and the escaping-endpoint map smooth on the circle. -/

namespace Submission.Obl.Surgery__localizedTetrahedronTori.PhysicalCylinder

open PhysicalSurgerySystem PhysicalKernels PairMapPolar
open Submission.Lib TetrahedronIntegral Set Function Filter Topology
open scoped Manifold ContDiff

noncomputable section

set_option maxRecDepth 2400
set_option maxHeartbeats 1000000

variable {S : System} (F : Selection S) (W : Weights S) (a b : Bool)

def isotopy (S : System) (a b : Bool) : MonodromyIsotopy (verticalDeck S a b) := returnIsotopy S a b 3 (by decide)

def gauge (S : System) (a b : Bool) (u : ℝ) : E ≃ₘ[ℝ] E :=
  ((isotopy S a b).path u).symm

theorem smooth_gauge : ContDiff ℝ ∞ (fun z : ℝ × E ↦ gauge S a b z.1 z.2) :=
  (isotopy S a b).smooth_inv

theorem gauge_zero : gauge S a b 0 = Diffeomorph.refl _ _ _ := by
  rw [gauge,(isotopy S a b).start]
  rfl

theorem gauge_one : gauge S a b 1 = (verticalDeck S a b).symm := by
  rw [gauge,(isotopy S a b).finish]

def cutBase (q : Base) : Base := (q.1,circleClock q.2)

def fiber (S : System) (a b : Bool) (t : ℝ) : E ≃ₘ[ℝ] E := gauge S a b (circleClock t)

def pair (z : PairChart) : E × E :=
  cutSquare (F.physicalPair a b)
    (fun w ↦ (gauge S a b w.1 w.2.1,gauge S a b w.1 w.2.2)) z

theorem pair_eq (q : Base) (x y : E) :
    pair F a b (q,x,y) = F.physicalPair a b (cutBase q,fiber S a b q.2 x,fiber S a b q.2 y) := rfl

theorem smooth_pair : ContDiff ℝ ∞ (pair F a b) := by
  unfold pair
  apply smooth_cutSquare (g := fun w : ℝ × E × E ↦ (gauge S a b w.1 w.2.1,gauge S a b w.1 w.2.2)) (F.smooth_physicalPair a b)
  · have hu : ContDiff ℝ ∞ (fun z : ℝ × E × E ↦ (z.1,z.2.1)) := by fun_prop
    have hv : ContDiff ℝ ∞ (fun z : ℝ × E × E ↦ (z.1,z.2.2)) := by fun_prop
    exact ((smooth_gauge (S := S) a b).comp (f := fun z : ℝ × E × E ↦ (z.1,z.2.1)) hu).prodMk
      ((smooth_gauge (S := S) a b).comp (f := fun z : ℝ × E × E ↦ (z.1,z.2.2)) hv)
  · intro s xy
    change F.physicalPair a b ((s,1),gauge S a b 1 xy.1,gauge S a b 1 xy.2) =
      F.physicalPair a b ((s,0),gauge S a b 0 xy.1,gauge S a b 0 xy.2)
    rw [gauge_zero,gauge_one,F.physical_vertical]
    simp

theorem periodic_pair (s : ℝ) (x y : E) : Periodic (fun t ↦ pair F a b ((s,t),x,y)) 1 :=
  periodic_cutSquare _ _ s (x,y)

theorem distinct (z : PairChart) (h : z.2.1 ≠ z.2.2) : (pair F a b z).1 ≠ (pair F a b z).2 :=
  F.physical_distinct a b _ ((fiber S a b z.1.2).injective.ne h)

theorem exchange (z : PairChart) : pair F a b (swap z) = (pair F a b z).swap :=
  F.physical_swap a b (cutBase z.1) (fiber S a b z.1.2 z.2.1,fiber S a b z.1.2 z.2.2)

def far : Base × E → E := cutSquare (F.farField a b) (fun z ↦ gauge S a b z.1 z.2)

theorem smooth_far : ContDiff ℝ ∞ (far F a b) := by
  apply smooth_cutSquare (F.smooth_farField a b) (smooth_gauge (S := S) a b)
  intro s x
  change F.farField a b ((s,1),gauge S a b 1 x) = F.farField a b ((s,0),gauge S a b 0 x)
  rw [gauge_zero,gauge_one,F.far_vertical]
  simp

theorem periodic_far (s : ℝ) (x : E) : Periodic (fun t ↦ far F a b ((s,t),x)) 1 :=
  periodic_cutSquare _ _ s x

def weight (i : Fin 4) : Base × E → ℝ :=
  cutSquare (fun z ↦ W.valueAt a b i z.2) (fun z ↦ gauge S a b z.1 z.2)

theorem smooth_weight (i : Fin 4) : ContDiff ℝ ∞ (weight W a b i) := by
  apply smooth_cutSquare ((W.smooth_valueAt a b i).comp contDiff_snd) (smooth_gauge (S := S) a b)
  intro _ x
  change W.valueAt a b i (gauge S a b 1 x) = W.valueAt a b i (gauge S a b 0 x)
  rw [gauge_zero,gauge_one]
  change W.valueAt a b i ((verticalDeck S a b).symm x) = W.valueAt a b i x
  simpa only [Diffeomorph.apply_symm_apply]
    using (W.return_eq a b i 3 (by decide) ((verticalDeck S a b).symm x)).symm

theorem periodic_weight (i : Fin 4) (s : ℝ) (x : E) : Periodic (fun t ↦ weight W a b i ((s,t),x)) 1 :=
  periodic_cutSquare _ _ s x

def clutch (S : System) (a b : Bool) (t : ℝ) : E ≃ₘ[ℝ] E :=
  let g := fiber S a b t
  (g.trans (horizontalDeck S a b)).trans g.symm

theorem conjugate (t : ℝ) (x : E) :
    fiber S a b t (clutch S a b t x) = horizontalDeck S a b (fiber S a b t x) :=
  (fiber S a b t).apply_symm_apply (horizontalDeck S a b (fiber S a b t x))

theorem periodic_clutch : Periodic (clutch S a b) 1 := by
  intro t
  simp only [clutch,fiber,circleClock_periodic t]

theorem smooth_clutch : ContDiff ℝ ∞ (fun z : ℝ × E ↦ clutch S a b z.1 z.2) := by
  let I := isotopy S a b
  let A := horizontalDeck S a b
  let f (u : ℝ) (x : E) := I.path u (A ((I.path u).symm x))
  have hf : ContDiff ℝ ∞ (fun z : ℝ × E ↦ f z.1 z.2) :=
    I.smooth.comp (f := fun z : ℝ × E ↦ (z.1,A ((I.path z.1).symm z.2)))
      (contDiff_fst.prodMk (A.contDiff.comp I.smooth_inv))
  apply smooth_circleClock hf
  intro x
  change I.path 1 (A ((I.path 1).symm x)) = I.path 0 (A ((I.path 0).symm x))
  rw [I.finish,I.start]
  change verticalDeck S a b (A ((verticalDeck S a b).symm x)) = A x
  rw [← return_commute S a b ((verticalDeck S a b).symm x)]
  exact congrArg A ((verticalDeck S a b).apply_symm_apply _)

theorem pair_seam (t : ℝ) (x y : E) :
    pair F a b ((1,t),x,y) = pair F a b ((0,t),clutch S a b t x,clutch S a b t y) := by
  simp only [pair_eq,cutBase,conjugate,F.physical_horizontal]

theorem far_seam (t : ℝ) (x : E) :
    far F a b ((1,t),x) = far F a b ((0,t),clutch S a b t x) := by
  change F.farField a b ((1,circleClock t),fiber S a b t x) =
    F.farField a b ((0,circleClock t),fiber S a b t (clutch S a b t x))
  rw [conjugate,F.far_horizontal]

theorem weight_seam (i : Fin 4) (t : ℝ) (x : E) :
    weight W a b i ((1,t),x) = weight W a b i ((0,t),clutch S a b t x) := by
  change W.valueAt a b i (fiber S a b t x) = W.valueAt a b i (fiber S a b t (clutch S a b t x))
  rw [conjugate,W.return_eq]

def frame := normal (pair F a b)

theorem smooth_frame : ContDiff ℝ ∞ (frame F a b) := smooth_normal (smooth_pair F a b)

private theorem normal_change {H K : PairChart → E × E}
    (hH : ContDiff ℝ ∞ H) (hK : ContDiff ℝ ∞ K) (q p : Base) (g : E ≃ₘ[ℝ] E) (x : E)
    (eq : ∀ y, H (q,x,y) = K (p,g x,g y)) :
    normal H (q,x) = (normal K (p,g x)).comp (fderiv ℝ g x) := by
  let h (y : E) := gap K (p,g x,y)
  have hh : ContDiff ℝ ∞ h := (smooth_gap hK).comp (f := fun y : E ↦ (p,g x,y))
    (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))
  have e : (fun y ↦ gap H (q,x,y)) = h ∘ g := by
    funext y
    exact congrArg (fun v : E × E ↦ v.2-v.1) (eq y)
  rw [normal_slice hH,normal_slice hK,e]
  exact fderiv_comp x (hh.differentiable (by simp) _) (g.contDiff.differentiable (by simp) x)

theorem frame_eq (q : Base) (x : E) :
    frame F a b (q,x) = (F.frame a b (cutBase q,fiber S a b q.2 x)).comp
      (fderiv ℝ (fiber S a b q.2) x) :=
  normal_change (H := pair F a b) (K := F.physicalPair a b) (smooth_pair F a b) (F.smooth_physicalPair a b)
    q (cutBase q) (fiber S a b q.2) x (pair_eq F a b q x)

theorem bijective_frame (q : Base) (x : E) : Bijective (frame F a b (q,x)) := by
  rw [frame_eq]
  have h := (fiber S a b q.2).isInvertible_mfderiv (x := x) (by simp)
  rw [mfderiv_eq_fderiv] at h
  exact (F.frame_bijective a b _ _).comp h.bijective

theorem periodic_frame (s : ℝ) (x : E) : Periodic (fun t ↦ frame F a b ((s,t),x)) 1 := by
  intro t
  simp only [frame_eq,cutBase,fiber,circleClock_periodic t]

theorem frame_seam (t : ℝ) (x : E) :
    frame F a b ((1,t),x) = (frame F a b ((0,t),clutch S a b t x)).comp
      (fderiv ℝ (clutch S a b t) x) :=
  normal_seam (smooth_pair F a b) _ _ x ((clutch S a b t).contDiff.differentiable (by simp) x)
    (.of_forall (pair_seam F a b t x))

def marking : FramedTorusCharts.Marking (fun x ↦ frame F a b ((0,0),x)) := by
  have h (x : E) : frame F a b ((0,0),x) = normal (F.physicalPair a b) (0,x) := by
    rw [frame_eq]
    simp only [cutBase,fiber,circleClock_zero,gauge_zero]
    change (normal (F.physicalPair a b) (0,x)).comp (fderiv ℝ id x) = _
    rw [fderiv_id,ContinuousLinearMap.comp_id]
  simpa only [h] using MarkedPairFrame.marking F a b

theorem fiber_collar : ∃ r < (1:ℝ), ∀ t (x : E), r < ‖x‖ → fiber S a b t x = x := by
  obtain ⟨r,hr,h⟩ := (isotopy S a b).collar
  exact ⟨r,hr,fun t x hx ↦ ((isotopy S a b).path (circleClock t)).symm_apply_eq.mpr
    (h _ (circleClock_mem t) x hx).symm⟩

theorem collar : ∃ r < (1:ℝ), ∀ q : Base, ∀ x : E, r < ‖x‖ →
    clutch S a b q.2 x = x ∧ frame F a b (q,x) = ContinuousLinearMap.id ℝ E ∧ far F a b (q,x) = x := by
  obtain ⟨r,hr,h⟩ := fiber_collar (S := S) a b
  obtain ⟨v,hv,hA⟩ := (returnIsotopy S a b 2 (by decide)).collar
  refine ⟨max r (max v (1/2)),max_lt hr (max_lt hv (by norm_num)),?_⟩
  intro q x hx
  have hrx : r < ‖x‖ := (le_max_left ..).trans_lt hx
  have hvx : max v (1/2) < ‖x‖ := (le_max_right ..).trans_lt hx
  have hhalf : 1/2 < ‖x‖ := (le_max_right ..).trans_lt hvx
  have ha : horizontalDeck S a b x = x := by
    change returnMap S a b 2 (by decide) x = x
    rw [← (returnIsotopy S a b 2 (by decide)).finish]
    exact hA 1 (by simp) x ((le_max_left ..).trans_lt hvx)
  have hg := h q.2 x hrx
  refine ⟨(fiber S a b q.2).injective ?_,?_,?_⟩
  · change fiber S a b q.2 (clutch S a b q.2 x) = fiber S a b q.2 x
    rw [conjugate,hg,ha]
  · have eg : (fiber S a b q.2 : E → E) =ᶠ[𝓝 x] id := by
      filter_upwards [(isOpen_lt continuous_const (continuous_norm (E := E))).mem_nhds hrx] with y hy
      exact h _ _ hy
    rw [frame_eq,hg,F.frame_fixed a b _ hhalf,eg.fderiv_eq,fderiv_id,ContinuousLinearMap.comp_id]
  · change F.farField a b (cutBase q,fiber S a b q.2 x) = x
    rw [hg,F.farField_fixed a b _ hhalf]

theorem exterior : ∃ R > (1:ℝ), ∀ z : PairChart, R < max ‖z.2.1‖ ‖z.2.2‖ →
    pair F a b z = (far F a b (z.1,z.2.1),far F a b (z.1,z.2.2)) := by
  obtain ⟨R,hR,h⟩ := F.physical_exterior a b
  obtain ⟨r,hr,hg⟩ := fiber_collar (S := S) a b
  refine ⟨R,hR,fun z hz ↦ h (cutBase z.1,fiber S a b z.1.2 z.2.1,fiber S a b z.1.2 z.2.2) ?_⟩
  change R < max ‖fiber S a b z.1.2 z.2.1‖ ‖fiber S a b z.1.2 z.2.2‖
  rcases lt_max_iff.mp hz with hx | hy
  · rw [hg z.1.2 z.2.1 (hr.trans (hR.trans hx))]
    exact lt_max_of_lt_left hx
  · rw [hg z.1.2 z.2.2 (hr.trans (hR.trans hy))]
    exact lt_max_of_lt_right hy

theorem on_strip {z : PairChart} (ht : z.1.2 ∈ Ioo (0:ℝ) 1) :
    pair F a b z = F.physicalPair a b (ClockPeriod.cylinderPair (FiberCoordinates.ofIsotopy (isotopy S a b)).symm z) := by
  rw [ClockPeriod.cylinderPair_isotopy _ _ ht]
  change F.physicalPair a b ((z.1.1,circleClock z.1.2),gauge S a b (circleClock z.1.2) z.2.1,
    gauge S a b (circleClock z.1.2) z.2.2) = _
  rw [circleClock_eq ht.1.le ht.2]
  rfl

end
end Submission.Obl.Surgery__localizedTetrahedronTori.PhysicalCylinder
