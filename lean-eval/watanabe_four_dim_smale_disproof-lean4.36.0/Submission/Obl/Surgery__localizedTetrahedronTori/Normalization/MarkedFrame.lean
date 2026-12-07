-- Adapted from LOT o069/x0162, 9ead201, Submission/Obl/Surgery__normalizeFramedTorusPeriod/MarkedFrame.lean.
import Submission.Obl.Surgery__localizedTetrahedronTori.Normalization.Family

namespace Submission.Obl.Surgery__localizedTetrahedronTori.Normalization.Mark

open Submission.Lib TetrahedronIntegral FramedTorusCharts
open Set Function
open scoped ContDiff

noncomputable section

def bump (x : E) := Real.smoothTransition (2-‖x‖^2)
theorem smooth_bump : ContDiff ℝ ∞ bump := Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_norm_sq ℝ))
theorem bump_one {x : E} (h : ‖x‖ ≤ 1) : bump x = 1 :=
  Real.smoothTransition.one_of_one_le (by nlinarith [norm_nonneg x])
theorem bump_zero {x : E} (h : 2 < ‖x‖) : bump x = 0 :=
  Real.smoothTransition.zero_of_nonpos (by nlinarith)

def zeroTime (_ : Pairs) : ℝ := 0
def fullTime (C : Chart) (z : Pairs) := z.1 * (bump (frozen C (z.2.1,z.2.2.1)) * bump (frozen C (z.2.1,z.2.2.2)))
def halfTime (C : Chart) (z : Pairs) := (1-z.2.1.1) * fullTime C z
theorem smooth_fullTime (C : Chart) : ContDiff ℝ ∞ (fullTime C) :=
  contDiff_fst.mul (((smooth_bump.comp (smooth_frozen C)).comp (f := fun z : Pairs ↦ (z.2.1,z.2.2.1)) (by fun_prop)).mul
    ((smooth_bump.comp (smooth_frozen C)).comp (f := fun z : Pairs ↦ (z.2.1,z.2.2.2)) (by fun_prop)))
theorem smooth_halfTime (C : Chart) : ContDiff ℝ ∞ (halfTime C) :=
  (contDiff_const.sub (by fun_prop : ContDiff ℝ ∞ (fun z : Pairs ↦ z.2.1.1))).mul (smooth_fullTime C)

def path (C : Chart) (z : ℝ × Base × E) := C.marking.path (Real.smoothTransition z.1,frozen C z.2)
theorem invertible_of_bijective {M : Mat} (h : Bijective M) : M.IsInvertible :=
  ⟨ContinuousLinearEquiv.ofBijective M (LinearMap.ker_eq_bot.mpr h.1) (LinearMap.range_eq_top.mpr h.2),rfl⟩
theorem path_invertible (C : Chart) (z : ℝ × Base × E) : (path C z).IsInvertible :=
  invertible_of_bijective (C.marking.invertible _ ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩ _)

def adjusted (C : Chart) (z : ℝ × Base × E) : Mat := (path C z).inverse.comp (C.frame z.2)
theorem smooth_adjusted (C : Chart) : ContDiff ℝ ∞ (adjusted C) := by
  have hp : ContDiff ℝ ∞ (path C) := C.marking.smooth.comp ((Real.smoothTransition.contDiff.comp contDiff_fst).prodMk
    ((smooth_frozen C).comp contDiff_snd))
  apply contDiff_iff_contDiffAt.mpr
  intro z
  exact (((path_invertible C z).contDiffAt_map_inverse (n := ∞)).comp z hp.contDiffAt).clm_comp
    (C.smooth_frame.comp contDiff_snd).contDiffAt
theorem bijective_adjusted (C : Chart) (a : ℝ) {q : Base} (hq : q ∈ square) (x : E) :
    Bijective (adjusted C (a,q,x)) :=
  (path_invertible C _).inverse.bijective.comp (C.frame_bijective q hq x)

theorem adjusted_zero (C : Chart) (q : Base) (x : E) : adjusted C (0,q,x) = C.frame (q,x) := by
  simp [adjusted,path,C.marking.start]
theorem adjusted_periodic (C : Chart) (a s t : ℝ) (x : E) :
    adjusted C (a,(s,t+1),x) = adjusted C (a,(s,t),x) := by
  unfold adjusted path frozen; dsimp
  rw [C.periodic_clutch t]
  exact congrArg _ (C.periodic_frame s x t)
theorem adjusted_seam (C : Chart) (a t : ℝ) (x : E) :
    adjusted C (a,(1,t),x) = (adjusted C (a,(0,t),C.clutch t x)).comp (fderiv ℝ (C.clutch t) x) := by
  simp [adjusted,path,frozen,C.frame_seam,ContinuousLinearMap.comp_assoc]

def indexPoint (z : ℝ × Base × E) : Pairs := (z.1,z.2.1,z.2.2,z.2.2)
def frameWith (C : Chart) (k : Pairs → ℝ) (z : ℝ × Base × E) := adjusted C (k (indexPoint z),z.2)
abbrev frame (C : Chart) : Field := frameWith C (fullTime C)
theorem smooth_frameWith (C : Chart) {k : Pairs → ℝ} (hk : ContDiff ℝ ∞ k) : ContDiff ℝ ∞ (frameWith C k) :=
  (smooth_adjusted C).comp ((hk.comp (by unfold indexPoint; fun_prop)).prodMk contDiff_snd)
theorem frame_zero (C : Chart) : frameWith C zeroTime = C.frame ∘ Prod.snd := funext fun w ↦ adjusted_zero C w.2.1 w.2.2

theorem frame_periodic (C : Chart) (a s t : ℝ) (x : E) : frame C (a,(s,t+1),x) = frame C (a,(s,t),x) := by
  unfold frame frameWith fullTime indexPoint; dsimp
  simp only [frozen, C.periodic_clutch t,adjusted_periodic]
theorem frame_seam (C : Chart) (a t : ℝ) (x : E) :
    frame C (a,(1,t),x) = (frame C (a,(0,t),C.clutch t x)).comp (fderiv ℝ (C.clutch t) x) := by
  simp [frame,frameWith,fullTime,indexPoint,frozen,adjusted_seam]
theorem collar (C : Chart) : ∃ r < (1:ℝ), ∀ a : ℝ, ∀ q ∈ square, ∀ x : E, r < ‖x‖ →
    C.clutch q.2 x = x ∧ frame C (a,q,x) = ContinuousLinearMap.id ℝ E := by
  obtain ⟨r,hr,h⟩ := C.collar
  obtain ⟨s,hs,j⟩ := C.marking.collar
  refine ⟨max r s,max_lt hr hs,?_⟩
  intro a q hq x hx
  obtain ⟨hc,hf,_⟩ := h q hq x ((le_max_left ..).trans_lt hx)
  have he : frozen C (q,x) = x := by simp [frozen,hc]
  exact ⟨hc,by simp [frame,frameWith,adjusted,path,he,hf,j _ ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩ _ ((le_max_right ..).trans_lt hx)]⟩
theorem marked (C : Chart) (x : E) : frame C (1,(0,0),x) = ContinuousLinearMap.id ℝ E := by
  by_cases hx : ‖x‖ ≤ 1
  · have hi := invertible_of_bijective (C.frame_bijective (0,0) (by simp [square]) x)
    simpa [frame,frameWith,adjusted,path,indexPoint,fullTime,frozen,bump_one hx,C.marking.finish] using hi.inverse_comp_self
  · obtain ⟨r,hr,h⟩ := collar C
    exact (h _ _ (by simp [square]) x (hr.trans (lt_of_not_ge hx))).2

end
end Submission.Obl.Surgery__localizedTetrahedronTori.Normalization.Mark
