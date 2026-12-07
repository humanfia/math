-- Adapted from o003/x0014, 09b1ea9, Submission/Obl/Disk__nontrivialFundamentalGroup/ExteriorModel.lean.
import Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison.LocalPropagator
import Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison.PairPrimitives

/-!
# The local and exterior pair forms on a separation annulus

A disk motion has displacement at most two. Chords longer than four remain
nonzero in the exterior interpolation. When the whole segment lies far from
the disk, the corrected divided difference reduces to the original chord.
-/

namespace Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison.ExteriorModel

open Set Filter Topology NormedSpace
open Submission.Lib Submission.Lib.TetrahedronIntegral
open Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison
open scoped ContDiff unitInterval Manifold

noncomputable section

def length (z : PairChart) : ℝ := ‖z.2.2-z.2.1‖
def extent (z : PairChart) : ℝ := max ‖z.2.1‖ ‖z.2.2‖
def swap (z : PairChart) : PairChart := (z.1,z.2.swap)

theorem continuous_length : Continuous length := by unfold length; fun_prop
theorem continuous_extent : Continuous extent := by unfold extent; fun_prop
theorem smooth_swap : ContDiff ℝ ∞ swap := by
  change ContDiff ℝ ∞ (fun z : PairChart ↦ (z.1,z.2.2,z.2.1))
  fun_prop

theorem norm_displacement (p : SmoothLoop) {q : Base} (hq : q ∈ square) (x : E) :
    ‖p.motion (q.2,x) - x‖ ≤ 2 := by
  obtain ⟨r,hr,hc⟩ := p.collar
  have fix (v : E) (hv : 1 < ‖v‖) : p.motion (q.2,v) = v := (hc q hq v (hr.trans hv)).1
  by_cases hx : 1 < ‖x‖
  · simp [fix x hx]
  have hy : ‖p.motion (q.2,x)‖ ≤ 1 := by
    by_contra! hy
    let t : I := ⟨q.2,hq.2⟩
    let e := PairCollision.representative (p.path t).val.1.val
    have he (v : E) : e v = p.motion (q.2,v) := (PairCollision.representative_apply _ _).trans (p.motion_eq t _).symm
    have hh := e.injective (a₁ := p.motion (q.2,x)) (a₂ := x) (by
      change e (p.motion (q.2,x)) = e x
      rw [he, he, fix _ hy])
    exact hx (hh ▸ hy)
  exact (norm_sub_le _ _).trans (by linarith [le_of_not_gt hx])

theorem smooth_exteriorDifference (p : SmoothLoop) : ContDiff ℝ ∞ (exteriorDifference p) := by
  have hx := p.smooth_motion.comp (by fun_prop : ContDiff ℝ ∞ (fun z : PairChart ↦ (z.1.2,z.2.1)))
  have hy := p.smooth_motion.comp (by fun_prop : ContDiff ℝ ∞ (fun z : PairChart ↦ (z.1.2,z.2.2)))
  change ContDiff ℝ ∞ (fun z : PairChart ↦
    (z.2.2 + z.1.1 • ((p.motion ∘ fun w : PairChart ↦ (w.1.2,w.2.2)) z - z.2.2)) -
    (z.2.1 + z.1.1 • ((p.motion ∘ fun w : PairChart ↦ (w.1.2,w.2.1)) z - z.2.1)))
  fun_prop

theorem exterior_ne (p : SmoothLoop) {z : PairChart} (hq : z.1 ∈ square) (hr : 4 < length z) :
    exteriorDifference p z ≠ 0 := by
  let d := p.motion (z.1.2,z.2.2) - z.2.2 - (p.motion (z.1.2,z.2.1) - z.2.1)
  have hd : ‖d‖ ≤ 4 := (norm_sub_le _ _).trans
    (by linarith [norm_displacement p hq z.2.2, norm_displacement p hq z.2.1])
  have hq' : ‖z.1.1‖ ≤ 1 := by simpa only [Real.norm_eq_abs, abs_of_nonneg hq.1.1] using hq.1.2
  have hb : ‖z.1.1 • d‖ ≤ 4 := (norm_smul_le _ _).trans (by nlinarith [norm_nonneg z.1.1, norm_nonneg d])
  intro h
  have hd' : z.2.2 - z.2.1 = -(z.1.1 • d) := by
    apply eq_neg_of_add_eq_zero_left
    convert h using 1
    unfold exteriorDifference d
    module
  change 4 < ‖z.2.2-z.2.1‖ at hr
  rw [hd', norm_neg] at hr
  exact hr.not_ge hb

abbrev localForm (p : SmoothLoop) : ThreeForm PairChart := interior (LocalPropagator.form p)
def exteriorForm (p : SmoothLoop) : ThreeForm PairChart := pull (exteriorDifference p) DiskAngular.normalizedAngular
def discrepancy (p : SmoothLoop) : ThreeForm PairChart := localForm p - exteriorForm p

theorem smooth_local (p : SmoothLoop) {z : PairChart} (hq : z.1 ∈ square) (hd : z.2.1 ≠ z.2.2) :
    ContDiffAt ℝ ∞ (localForm p) z := by
  apply AngularPullback.contDiffAt_pull (LocalPropagator.smooth_polarCoords hd)
  refine LocalPropagator.smooth_form p hq ?_
  exact (normalize_eq_zero_iff _).not.mpr (sub_ne_zero.mpr hd.symm)

theorem smooth_exterior (p : SmoothLoop) {z : PairChart} (h : exteriorDifference p z ≠ 0) :
    ContDiffAt ℝ ∞ (exteriorForm p) z :=
  AngularPullback.contDiffAt_pull (smooth_exteriorDifference p).contDiffAt (AngularPullback.smoothAt_normalizedAngular h)

theorem closed_exterior (p : SmoothLoop) {z : PairChart} (h : exteriorDifference p z ≠ 0) :
    extDeriv (exteriorForm p) z = 0 :=
  AngularPullback.extDeriv_pull_angular (smooth_exteriorDifference p).contDiffAt h

theorem distinct_of_length_pos {z : PairChart} (h : 0 < length z) : z.2.1 ≠ z.2.2 :=
  Ne.symm (sub_ne_zero.mp (norm_pos_iff.mp h))

theorem symmetric_exterior (p : SmoothLoop) {z : PairChart} (hn : exteriorDifference p z ≠ 0) :
    pull swap (exteriorForm p) z = exteriorForm p z := by
  unfold exteriorForm
  rw [AngularPullback.pull_comp _ (smooth_swap.differentiable (by simp) z)
    ((smooth_exteriorDifference p).differentiable (by simp) _)]
  have h : exteriorDifference p ∘ swap = fun w ↦ - exteriorDifference p w := by
    funext w; simp [exteriorDifference,swap]
  rw [h, AngularPullback.pull_angular_neg hn]

theorem regular_closed_discrepancy (p : SmoothLoop) {z : PairChart} (hq : z.1 ∈ square)
    (hr : 4 < length z) : ContDiffAt ℝ ∞ (discrepancy p) z ∧ extDeriv (discrepancy p) z = 0 := by
  have hxy := distinct_of_length_pos (lt_trans (by norm_num) hr)
  have hn := exterior_ne p hq hr
  have hl := smooth_local p hq hxy
  have he := smooth_exterior p hn
  refine ⟨hl.sub he, ?_⟩
  rw [discrepancy, IntervalPrimitive.extDeriv_sub (hl.differentiableAt (by simp))
    (he.differentiableAt (by simp)), closed_exterior p hn, sub_zero]
  exact LocalPropagator.closed_interior p hq hxy

private theorem spatial_fixed (p : SmoothLoop) {q : Base} (hq : q ∈ square) {x : E} (hx : 1 < ‖x‖) :
    SmoothDirections.spatial p q.2 x = ContinuousLinearMap.id ℝ E := by
  obtain ⟨r,hr,hc⟩ := p.collar
  have h : (fun y ↦ p.motion (q.2,y)) =ᶠ[𝓝 x] id := by
    filter_upwards [continuousAt_const.eventually_lt continuous_norm.continuousAt (hr.trans hx)] with y hy
    exact (hc q hq y hy).1
  exact h.fderiv_eq.trans (fderiv_id : fderiv ℝ id x = _)

private theorem outside_perturbation {m v : E} (h : 1 + ‖v‖ < ‖m‖) : 1 < ‖m - v‖ ∧ 1 < ‖m + v‖ := by
  constructor
  · linarith [norm_sub_norm_le m v]
  · have h' := norm_sub_norm_le m (-v)
    rw [norm_neg, sub_neg_eq_add] at h'
    linarith

theorem vector_far (p : SmoothLoop) {q : Base} (hq : q ∈ square) {m u : E} {r : ℝ}
    (hr : 0 ≤ r) (hu : ‖u‖ ≤ 1) (hm : 1 + r/2 < ‖m‖) :
    SmoothDirections.directionVector p q.1 q.2 m r u = u := by
  have hm' : 1 < ‖m‖ := by linarith
  obtain ⟨c,hc,hex⟩ := p.collar
  unfold SmoothDirections.directionVector
  rw [(hex q hq m (hc.trans hm')).2, spatial_fixed p hq hm', ContinuousLinearMap.inverse_id,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.id_apply]
  let b := q.1*r
  have hb : 0 ≤ b := mul_nonneg hq.1.1 hr
  have hbr : b ≤ r := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hq.1.2 hr
  have hv : ‖(b/2) • u‖ ≤ r/2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ b/2)]
    calc
      _ ≤ (b/2)*1 := mul_le_mul_of_nonneg_left hu (by positivity)
      _ ≤ _ := by linarith
  have hends := outside_perturbation (m := m) (v := (b/2) • u) (by linarith)
  change PairCollision.secant (fun y ↦ p.motion (q.2,y)) (m - (b/2) • u) b u = u
  by_cases h : b = 0
  · simp only [h, zero_div, zero_smul, sub_zero, PairCollision.secant_zero]
    exact congrArg (fun L : E →L[ℝ] E ↦ L u) (spatial_fixed p hq hm')
  have hsec := PairCollision.smul_secant (f := fun y ↦ p.motion (q.2,y))
    ((p.smooth_motion.comp (contDiff_const.prodMk contDiff_id)).of_le (by simp)) (m-(b/2) • u) b u
  change b • PairCollision.secant _ _ _ _ = p.motion (q.2,m - (b/2) • u + b • u) -
    p.motion (q.2,m-(b/2) • u) at hsec
  rw [show m - (b/2) • u + b • u = m + (b/2) • u by module,
    (hex q hq _ (hc.trans hends.2)).1,(hex q hq _ (hc.trans hends.1)).1] at hsec
  have he : m + (b/2) • u - (m - (b/2) • u) = b • u := by module
  rw [he] at hsec
  simpa only [inv_smul_smul₀ h] using congrArg (fun v : E ↦ b⁻¹ • v) hsec

def far : Set (E × E) := {w | 1 + 2*‖w.2-w.1‖ < max ‖w.1‖ ‖w.2‖}

theorem open_far : IsOpen far := isOpen_lt (by fun_prop) (by fun_prop)

private theorem far_bounds {x y : E} (h : (x,y) ∈ far) :
    1 + ‖y-x‖/2 < ‖midpoint ℝ x y‖ ∧ 1 < ‖x‖ ∧ 1 < ‖y‖ := by
  change 1 + 2*‖y-x‖ < max ‖x‖ ‖y‖ at h
  have hx := norm_sub_norm_le x (midpoint ℝ x y)
  have hy := norm_sub_norm_le y (midpoint ℝ x y)
  rw [← dist_eq_norm, dist_left_midpoint, dist_eq_norm, norm_sub_rev x y] at hx
  rw [← dist_eq_norm, dist_right_midpoint, dist_eq_norm, norm_sub_rev x y] at hy
  norm_num at hx hy
  have hxy := norm_sub_norm_le x y
  rw [norm_sub_rev x y] at hxy
  have hyx := norm_sub_norm_le y x
  rcases lt_max_iff.mp h with h | h <;> refine ⟨?_,?_,?_⟩ <;> linarith [norm_nonneg (y-x)]

theorem far_values (p : SmoothLoop) {z : PairChart} (hq : z.1 ∈ square) (h : z.2 ∈ far) :
    LocalPropagator.pairVector p z = normalize (z.2.2-z.2.1) ∧
    exteriorDifference p z = z.2.2-z.2.1 := by
  have hb := far_bounds (x := z.2.1) (y := z.2.2) h
  constructor
  · rw [LocalPropagator.pairVector_eq]
    apply vector_far p hq (norm_nonneg _) _ hb.1
    by_cases hz : z.2.2-z.2.1 = 0
    · simp [hz]
    · exact (norm_normalize hz).le
  · obtain ⟨r,hr,hc⟩ := p.collar
    simp [exteriorDifference, (hc z.1 hq z.2.1 (hr.trans hb.2.1)).1, (hc z.1 hq z.2.2 (hr.trans hb.2.2)).1]

theorem agree_far (p : SmoothLoop) {z : PairChart} (hq : z.1 ∈ square) (h : z.2 ∈ far)
    (hd : z.2.1 ≠ z.2.2) : localForm p z = exteriorForm p z := by
  rw [localForm, LocalPropagator.interior_eq_pull p hq hd]
  apply AngularPullback.pull_angular_eq_of_eqOn (s := square ×ˢ far)
    (((uniqueDiffOn_Icc_zero_one.prod uniqueDiffOn_Icc_zero_one).prod open_far.uniqueDiffOn) z ⟨hq,h⟩)
    ⟨hq,h⟩ ((LocalPropagator.smooth_pairVector p hq.2 hd).differentiableAt (by simp))
    ((smooth_exteriorDifference p).differentiable (by simp) z) (LocalPropagator.pairVector_ne_zero p hq hd)
  · rw [(far_values p hq h).2]
    exact sub_ne_zero.mpr hd.symm
  · intro w hw
    change normalize (LocalPropagator.pairVector p w) = normalize (exteriorDifference p w)
    rw [(far_values p hw.1 hw.2).1, (far_values p hw.1 hw.2).2, normalize_normalize]

def sideCurve (i : Fin 4) (t : ℝ) : Base := ![(0,t),(1,t),(t,0),(t,1)] i
def sideMotion (p : SmoothLoop) (i : Fin 4) : ℝ × E → E := if i = 1 then p.motion else Prod.snd

theorem local_side (p : SmoothLoop) (i : Fin 4) :
    SideTrace (LocalPropagator.form p) (sideCurve i) (sideMotion p i) := by
  fin_cases i
  · exact LocalPropagator.bottom p
  · exact LocalPropagator.top p
  · exact LocalPropagator.left p
  · exact LocalPropagator.right p

theorem exterior_side (p : SmoothLoop) (i : Fin 4) :
    exteriorDifference p ∘ PairFormRegion.side i =
      fun w : ℝ × E × E ↦ sideMotion p i (w.1,w.2.2) - sideMotion p i (w.1,w.2.1) := by
  have h₀ (x : E) : p.motion (0,x) = x := congrFun (SmoothDirections.motion_ends p 0 (Or.inl rfl)) x
  have h₁ (x : E) : p.motion (1,x) = x := congrFun (SmoothDirections.motion_ends p 1 (Or.inr rfl)) x
  funext w
  fin_cases i <;> simp [PairFormRegion.side, exteriorDifference, sideMotion,h₀,h₁]

theorem face_discrepancy (p : SmoothLoop) (i : Fin 4) {w : ℝ × E × E} (ht : w.1 ∈ Icc 0 1)
    (hxy : w.2.1 ≠ w.2.2) : Prism.pull (PairFormRegion.side i) (discrepancy p) w = 0 := by
  rw [discrepancy, IntervalPrimitive.pull_sub]
  change pull (PairFormRegion.side i) (localForm p) w - pull (PairFormRegion.side i) (exteriorForm p) w = 0
  apply sub_eq_zero.mpr
  unfold exteriorForm
  rw [AngularPullback.pull_comp _ ((PairPrimitives.smooth_side i).differentiable (by simp) w)
    ((smooth_exteriorDifference p).differentiable (by simp) _), exterior_side]
  exact local_side p i w ht hxy

theorem exists_annulus_primitive (p : SmoothLoop) : ∃ B : PairFormRegion.Form 2,
    PairFormRegion.IsRelativePrimitive (Ioo 6 12) (discrepancy p) B := by
  apply PairPrimitives.exists_relative_pair_primitive isOpen_Ioo (U := 12) (fun _ h ↦ h.2.le)
  · intro z hq hr
    exact regular_closed_discrepancy p hq (lt_trans (by norm_num) hr.1)
  · refine ⟨25, ?_⟩
    intro z hq hr hmax
    change localForm p z - exteriorForm p z = 0
    apply sub_eq_zero.mpr (agree_far p hq _ (distinct_of_length_pos (lt_trans (by norm_num) hr.1)))
    change 1 + 2*‖z.2.2 - z.2.1‖ < max ‖z.2.1‖ ‖z.2.2‖
    linarith [hr.2]
  · intro i w ht hr
    exact face_discrepancy p i ht (Ne.symm (sub_ne_zero.mp (norm_pos_iff.mp (lt_trans (by norm_num) hr.1))))

end

end Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison.ExteriorModel
