import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Crosscut.CapIntervals

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Crosscut

open Set Function Metric AffineMap LeanEval.KnotTheory
open Submission.Obl.Piccirillo__mapTriangleMoveThroughFinitePL (PolyArc side)

noncomputable section
namespace EndCap
variable {δ : ℝ} (E : EndCap δ)

def outerPart (a b : R3) : Set R3 := E.tail a b ∪ E.outerRay a b

theorem abs_height_eq_radial (dp : 0 < δ) (small : δ ≤ 1/8) {t : ℝ} (ht : t ≤ 1) :
    |E.height t| = E.pole*E.height t := by
  have sign : 0 ≤ E.pole*E.height t := (by linarith [E.near.1] : 0 ≤ E.pole*E.level).trans (E.cap_side dp ht)
  rcases E.sign with p|p <;> rw [p] at sign ⊢
  · rw [neg_one_mul] at sign ⊢
    exact abs_of_nonpos (by linarith)
  · rw [one_mul] at sign ⊢
    exact abs_of_nonneg sign

theorem axis_in_cut (dp : 0 < δ) (small : δ ≤ 1/8) {s t : ℝ} (sp : 0 < s)
    (ht : E.markTime (innerMark δ) ≤ t) (last : t ≤ 1) : axis (E.height t) ∈ cutBall s := by
  have le := (E.height_decreases dp).antitone ht
  change E.pole*E.height t ≤ E.pole*E.height (E.markTime (innerMark δ)) at le
  rw [E.radial_mark dp] at le
  refine ⟨mem_ball_zero_iff.mpr ?_,sp⟩
  rw [norm_axis,E.abs_height_eq_radial dp small last]
  exact le.trans_lt (marks_order dp small).2.1

theorem inner_line (dp : 0 < δ) (small : δ ≤ 1/8) {a b : R3} (aa : a ∈ thinBox δ) (bb : b ∈ thinBox δ)
    (al : a 1 = E.level) (order : a 0 < b 0) {t : ℝ} (ht : t ∈ Icc (4/5:ℝ) 1) :
    E.ray a b a t = lineMap (axis (E.height (4/5))) a (travel t) := by
  have eq := bent_inner_ray (E.different dp) al order (fun i hi => ⟨thin_transverse small aa i hi,thin_transverse small bb i hi⟩)
    (t := t) ⟨by linarith [ht.1],ht.2⟩
  have step : travel t = 5*t-4 := max_eq_right (by linarith [ht.1])
  change capShear _ _ _ _ _ _ = _
  rw [eq,lineMap_apply_module']
  ext i
  fin_cases i
  · change travel t*a 0 = travel t*(a 0-0)+0
    ring
  · change (1-t)*E.far+t*E.level = travel t*(a 1-E.height (4/5))+E.height (4/5)
    rw [al,step,height]; ring
  · change travel t*a 2 = travel t*(a 2-0)+0
    ring

theorem head_in_cut (dp : 0 < δ) (small : δ ≤ 1/8) {a b : R3} (aa : a ∈ thinBox δ) (bb : b ∈ thinBox δ)
    (al : a 1 = E.level) {s : ℝ} (left : a 0 < s) (right : s < b 0) : E.head a b ⊆ cutBall s := by
  rintro _ ⟨t,ht,rfl⟩
  have times := E.mark_times dp
  have sp := aa.1.trans left
  rcases le_total t (4/5) with le|ge
  · rw [E.ray_on_axis dp small aa bb al (left.trans right) ⟨(times.1.trans times.2.1).le.trans ht.1,le⟩]
    exact E.axis_in_cut dp small sp ht.1 ht.2
  · rw [E.inner_line dp small aa bb al (left.trans right) ⟨ge,ht.2⟩]
    have travel := travel_bounds (t := t) ⟨by linarith,ht.2⟩
    exact (cutBall_convex s).segment_subset
      (E.axis_in_cut dp small sp times.2.2.le (by norm_num)) ⟨thinBox_ball aa,left⟩
      (lineMap_mem_segment ℝ _ _ ⟨travel.1,travel.2.trans ht.2⟩)

theorem outerRay_parameter (a b : R3) :
    E.outerRay a b = E.ray a b b '' Icc 0 1 := by
  rw [outerRay,side,segment_eq_image_lineMap,image_image]; rfl

theorem innerRay_parameter (a b : R3) :
    E.innerRay a b = E.ray a b a '' Icc 0 1 := by
  rw [innerRay,side,segment_eq_image_lineMap,image_image]; rfl

theorem outerPart_away (dp : 0 < δ) (small : δ ≤ 1/8) {a b : R3} (aa : a ∈ thinBox δ)
    (bb : b ∈ thinBox δ) (al : a 1 = E.level) (bl : b 1 = E.level) {s : ℝ} (right : s < b 0) :
    Disjoint (E.outerPart a b) (cutClosed s) := by
  apply disjoint_left.mpr
  rintro x (⟨t,ht,rfl⟩|hr) hx
  · have far := (E.height_decreases dp).antitone ht.2
    change E.pole*E.height (E.markTime (outerMark δ)) ≤ E.pole*E.height t at far
    rw [E.radial_mark dp] at far
    have last : t ≤ 1 := by linarith [ht.2,(E.mark_times dp).2.1,(E.mark_times dp).2.2]
    have bound := PiLp.norm_apply_le (E.ray a b a t) (1:Fin 3)
    rw [Real.norm_eq_abs,E.ray_height a b a al,E.abs_height_eq_radial dp small last] at bound
    exact ((marks_order dp small).2.2.trans_le (far.trans bound)).not_ge (mem_closedBall_zero_iff.mp hx.1)
  · rw [E.outerRay_parameter] at hr
    obtain ⟨t,ht,rfl⟩ := hr
    have out := bent_outer_ray a b (E.different dp) bl aa.1.le bb.1.le ht
    exact right.not_ge ((congrArg (fun x : R3 => x 0) out).symm ▸ hx.2)

theorem partition (dp : 0 < δ) (small : δ ≤ 1/8) {a b : R3} (aa : a ∈ thinBox δ) (bb : b ∈ thinBox δ)
    (al : a 1 = E.level) (order : a 0 < b 0) :
    E.connector a b = (E.head a b ∪ E.outerPart a b) ∪
      ((fun t => axis (E.pole*t)) '' Icc (innerMark δ) (outerMark δ)) := by
  rw [← E.middle_parameters dp small aa bb al order,connector,E.innerRay_parameter,outerPart,head,tail]
  have t := E.mark_times dp
  have all : Icc (0:ℝ) 1 = (Icc (E.markTime (innerMark δ)) 1 ∪ Icc 0 (E.markTime (outerMark δ))) ∪
      Icc (E.markTime (outerMark δ)) (E.markTime (innerMark δ)) := by
    ext x
    simp only [mem_Icc,mem_union]
    constructor
    · rintro ⟨l,r⟩
      rcases le_total (E.markTime (innerMark δ)) x with h|h
      · exact Or.inl (Or.inl ⟨h,r⟩)
      rcases le_total x (E.markTime (outerMark δ)) with k|k
      · exact Or.inl (Or.inr ⟨l,k⟩)
      · exact Or.inr ⟨k,h⟩
    · rintro ((⟨l,r⟩|⟨l,r⟩)|⟨l,r⟩) <;> constructor <;> linarith [t.1,t.2.1,t.2.2]
  rw [all,image_union,image_union]
  ac_rfl

end EndCap
end
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Crosscut
