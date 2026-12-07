-- Adapted from o003/x0014, ef1cc5c, Submission/Obl/Disk__nontrivialFundamentalGroup/LocalPropagator.lean.
import Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison.SmoothDirections
import Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison.AngularPullback

/-!
# The angular form in the finite collision and clutching charts

Pull back the angular form by the smooth corrected divided difference. At
radius zero this gives the prescribed framing, and on the four sides it
gives the prescribed motion.
-/

namespace Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison.LocalPropagator

open Set NormedSpace
open Submission.Lib Submission.Lib.TetrahedronIntegral
open Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison.PairCollision
open Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison.SmoothDirections
open Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison.AngularPullback
open scoped unitInterval ContDiff Manifold

noncomputable section

/-- Position, length and unit direction of an ordinary pair. -/
def polarCoords (z : PairChart) : PolarChart :=
  (z.1, z.2.1, ‖z.2.2 - z.2.1‖, normalize (z.2.2 - z.2.1))

theorem smooth_polarCoords {z : PairChart} (hz : z.2.1 ≠ z.2.2) : ContDiffAt ℝ ∞ polarCoords z := by
  have hd : ContDiff ℝ ∞ (fun z : PairChart ↦ z.2.2 - z.2.1) := by fun_prop
  have hn := sub_ne_zero.mpr hz.symm
  exact contDiffAt_fst.prodMk ((contDiffAt_fst.comp z contDiffAt_snd).prodMk
    ((hd.contDiffAt.norm ℝ hn).prodMk (ContDiffAt.comp (g := NormedSpace.normalize) (f := fun z : PairChart ↦ z.2.2 - z.2.1) z
      (smooth_normalize hn) hd.contDiffAt)))

/-- The polar chart is based at the first endpoint. Shift it to the midpoint
used in the symmetric direction formula. -/
def polarVector (p : SmoothLoop) (z : PolarChart) : E :=
  directionVector p z.1.1 z.1.2 (z.2.1 + (z.2.2.1 / 2) • z.2.2.2) z.2.2.1 z.2.2.2

theorem smooth_polarVector (p : SmoothLoop) {z : PolarChart} (ht : z.1.2 ∈ Icc 0 1) :
    ContDiffAt ℝ ∞ (polarVector p) z := by
  let c (q : PolarChart) : PolarChart := (q.1, q.2.1 + (q.2.2.1 / 2) • q.2.2.2, q.2.2)
  have hc : ContDiff ℝ ∞ c := by dsimp [c]; fun_prop
  exact (contDiffAt_directionVector p (c z) ht).comp z hc.contDiffAt

theorem polarVector_ne_zero (p : SmoothLoop) {z : PolarChart} (hq : z.1 ∈ square) (hu : z.2.2.2 ≠ 0) :
    polarVector p z ≠ 0 := directionVector_ne_zero p hq _ _ hu

def form (p : SmoothLoop) : ThreeForm PolarChart := pull (polarVector p) DiskAngular.normalizedAngular

theorem smooth_form (p : SmoothLoop) {z : PolarChart} (hq : z.1 ∈ square) (hu : z.2.2.2 ≠ 0) :
    ContDiffAt ℝ ∞ (form p) z :=
  contDiffAt_pull (smooth_polarVector p hq.2) (smoothAt_normalizedAngular (polarVector_ne_zero p hq hu))

theorem closed_form (p : SmoothLoop) {z : PolarChart} (hq : z.1 ∈ square) (hu : z.2.2.2 ≠ 0) :
    extDeriv (form p) z = 0 :=
  extDeriv_pull_angular (smooth_polarVector p hq.2) (polarVector_ne_zero p hq hu)

private theorem interior_direction_ne {z : PairChart} (hz : z.2.1 ≠ z.2.2) :
    (polarCoords z).2.2.2 ≠ 0 := fun h ↦ sub_ne_zero.mpr hz.symm ((normalize_eq_zero_iff _).mp h)

theorem closed_interior (p : SmoothLoop) {z : PairChart} (hq : z.1 ∈ square) (hz : z.2.1 ≠ z.2.2) :
    extDeriv (interior (form p)) z = 0 := by
  have hf := smooth_polarCoords hz
  have hu := interior_direction_ne hz
  have h := extDeriv_pullback ((smooth_form p (z := polarCoords z) hq hu).differentiableAt (by simp))
    hf (by simp)
  rw [closed_form p hq hu] at h
  exact h.trans (by ext; rfl)

def pairVector (p : SmoothLoop) : PairChart → E := polarVector p ∘ polarCoords

theorem smooth_pairVector (p : SmoothLoop) {z : PairChart} (ht : z.1.2 ∈ Icc 0 1) (hz : z.2.1 ≠ z.2.2) :
    ContDiffAt ℝ ∞ (pairVector p) z :=
  (smooth_polarVector p (z := polarCoords z) ht).comp z (smooth_polarCoords hz)

theorem pairVector_ne_zero (p : SmoothLoop) {z : PairChart} (hq : z.1 ∈ square) (hz : z.2.1 ≠ z.2.2) :
    pairVector p z ≠ 0 := polarVector_ne_zero p hq (interior_direction_ne hz)

theorem interior_eq_pull (p : SmoothLoop) {z : PairChart} (hq : z.1 ∈ square) (hz : z.2.1 ≠ z.2.2) :
    interior (form p) z = pull (pairVector p) DiskAngular.normalizedAngular z :=
  pull_comp _ ((smooth_polarCoords hz).differentiableAt (by simp))
    ((smooth_polarVector p (z := polarCoords z) hq.2).differentiableAt (by simp))

private theorem midpoint_normalize (x y : E) :
    x + (‖y-x‖ / 2) • normalize (y-x) = midpoint ℝ x y := by
  rw [show ‖y-x‖ / 2 = (2:ℝ)⁻¹ * ‖y-x‖ by ring, mul_smul, norm_smul_normalize,
    midpoint_eq_smul_add, invOf_eq_inv]
  module

theorem pairVector_eq (p : SmoothLoop) (z : PairChart) :
    pairVector p z = directionVector p z.1.1 z.1.2 (midpoint ℝ z.2.1 z.2.2)
      ‖z.2.2-z.2.1‖ (normalize (z.2.2-z.2.1)) := by
  change directionVector p _ _ (z.2.1 + (‖z.2.2 - z.2.1‖ / 2) • normalize (z.2.2-z.2.1)) _ _ = _
  rw [midpoint_normalize]
  rfl

private theorem secant_center_neg {f : E → E} (hf : ContDiff ℝ 1 f) (m u : E) (a : ℝ) :
    secant f (m - (a / 2) • (-u)) a (-u) = -secant f (m - (a / 2) • u) a u := by
  by_cases ha : a = 0
  · simp [ha, secant_zero]
  · have h : a • secant f (m - (a / 2) • (-u)) a (-u) = a • (-secant f (m - (a/2) • u) a u) := by
      rw [smul_neg a (secant f _ _ _), smul_secant hf, smul_secant hf, neg_sub,
        show m - (a/2) • (-u) + a • (-u) = m - (a/2) • u by module,
        show m - (a/2) • u + a • u = m - (a/2) • (-u) by module]
    simpa only [inv_smul_smul₀ ha] using congrArg (fun v : E ↦ a⁻¹ • v) h

theorem pairVector_swap (p : SmoothLoop) (z : PairChart) :
    pairVector p (z.1,z.2.swap) = -pairVector p z := by
  simp only [pairVector_eq, Prod.fst_swap, Prod.snd_swap]
  rw [midpoint_comm (R := ℝ) z.2.2 z.2.1, norm_sub_rev z.2.1 z.2.2,
    show normalize (z.2.1-z.2.2) = -normalize (z.2.2-z.2.1) by rw [← normalize_neg, neg_sub]]
  have hf : ContDiff ℝ 1 (fun x ↦ p.motion (z.1.2,x)) :=
    (p.smooth_motion.comp (contDiff_const.prodMk contDiff_id)).of_le (by simp)
  simp only [directionVector, secant_center_neg hf, map_neg]

theorem symmetric (p : SmoothLoop) {z : PairChart} (hq : z.1 ∈ square) (hz : z.2.1 ≠ z.2.2) :
    pull (fun w : PairChart ↦ (w.1,w.2.swap)) (interior (form p)) z = interior (form p) z := by
  let f (w : PairChart) := (w.1,w.2.swap)
  have hf : ContDiff ℝ ∞ f := by
    change ContDiff ℝ ∞ (fun w : PairChart ↦ (w.1,w.2.2,w.2.1))
    fun_prop
  have he : interior (form p) (f z) = pull (pairVector p) DiskAngular.normalizedAngular (f z) :=
    interior_eq_pull p hq hz.symm
  have hc : pull f (interior (form p)) z = pull f (pull (pairVector p) DiskAngular.normalizedAngular) z :=
    congrArg (fun a ↦ ContinuousAlternatingMap.compContinuousLinearMap a (fderiv ℝ f z)) he
  rw [hc, pull_comp _ (hf.differentiable (by simp) z)
    ((smooth_pairVector p (z := f z) hq.2 hz.symm).differentiableAt (by simp)),
    show pairVector p ∘ f = fun w ↦ -pairVector p w from funext (pairVector_swap p),
    pull_angular_neg (pairVector_ne_zero p hq hz), interior_eq_pull p hq hz]

theorem normalize_apply_normalize (A : E →L[ℝ] E) (x : E) :
    normalize (A (normalize x)) = normalize (A x) := by
  by_cases hx : x = 0
  · simp [hx]
  · change normalize (A (‖x‖⁻¹ • x)) = _
    rw [map_smul, normalize_smul_of_pos (inv_pos.mpr (norm_pos_iff.mpr hx))]

theorem collision (p : SmoothLoop) (z : PairChart) (hq : z.1 ∈ square) (hu : z.2.2 ≠ 0) :
    pull (fun w : PairChart ↦ (w.1, w.2.1, 0, normalize w.2.2)) (form p) z =
      pull (fun w : PairChart ↦ p.frame (w.1, w.2.1) w.2.2) DiskAngular.normalizedAngular z := by
  let f (w : PairChart) : PolarChart := (w.1, w.2.1, 0, normalize w.2.2)
  have hf : ContDiffAt ℝ ∞ f z :=
    contDiffAt_fst.prodMk ((contDiffAt_fst.comp z contDiffAt_snd).prodMk (contDiffAt_const.prodMk
      (ContDiffAt.comp (g := NormedSpace.normalize) (f := fun w : PairChart ↦ w.2.2) z
        (smooth_normalize hu) (by fun_prop))))
  have hv := smooth_polarVector p (z := f z) hq.2
  change pull f (pull (polarVector p) DiskAngular.normalizedAngular) z = _
  rw [pull_comp _ (hf.differentiableAt (by simp)) (hv.differentiableAt (by simp))]
  have hframe := (p.smooth_frame.comp (by fun_prop : ContDiff ℝ ∞ (fun w : PairChart ↦ (w.1,w.2.1)))).clm_apply
    (by fun_prop : ContDiff ℝ ∞ (fun w : PairChart ↦ w.2.2))
  apply pull_angular_eq_of_eqOn (s := square ×ˢ Set.univ)
    (((uniqueDiffOn_Icc_zero_one.prod uniqueDiffOn_Icc_zero_one).prod uniqueDiffOn_univ) z ⟨hq, trivial⟩)
    ⟨hq,trivial⟩ ((hv.comp z hf).differentiableAt (by simp)) (hframe.differentiable (by simp) z)
  · exact polarVector_ne_zero p hq ((normalize_eq_zero_iff _).not.mpr hu)
  · exact fun h ↦ hu ((frame_bijective p hq z.2.1).1 (h.trans (p.frame (z.1,z.2.1)).map_zero.symm))
  · intro w hw
    change normalize (directionVector p w.1.1 w.1.2 (w.2.1 + ((0:ℝ)/2) • normalize w.2.2)
      0 (normalize w.2.2)) = normalize (p.frame (w.1,w.2.1) w.2.2)
    rw [zero_div, zero_smul, add_zero, directionVector_collision p hw.1, normalize_apply_normalize]

private theorem sideTrace_of_directions (p : SmoothLoop) (side : ℝ → Base) (g : ℝ × E → E)
    (hs : ContDiff ℝ ∞ side) (hg : ContDiff ℝ ∞ g)
    (hsq : ∀ (t : I), side t ∈ square)
    (hi : ∀ (t : I), Function.Injective (fun x ↦ g (t,x)))
    (he : ∀ (t : I) (x y : E), normalize (pairVector p (side t,x,y)) =
      normalize (g (t,y) - g (t,x))) : SideTrace (form p) side g := by
  intro z hz hxy
  let t : I := ⟨z.1,hz⟩
  let f (w : ℝ × (E × E)) : PairChart := (side w.1, w.2)
  have hf : ContDiff ℝ ∞ f := (hs.comp contDiff_fst).prodMk contDiff_snd
  have hs' : (f z).1 ∈ square := hsq t
  have h := interior_eq_pull p (z := f z) hs' hxy
  have h₁ : pull f (interior (form p)) z = pull f (pull (pairVector p) DiskAngular.normalizedAngular) z :=
    congrArg (fun a ↦ ContinuousAlternatingMap.compContinuousLinearMap a (fderiv ℝ f z)) h
  change pull f (interior (form p)) z = _
  have hv := smooth_pairVector p (z := f z) hs'.2 hxy
  rw [h₁, pull_comp _ (hf.differentiable (by simp) z) (hv.differentiableAt (by simp))]
  have hd : ContDiff ℝ ∞ (fun w : ℝ × (E × E) ↦ g (w.1,w.2.2) - g (w.1,w.2.1)) :=
    (hg.comp (by fun_prop : ContDiff ℝ ∞ (fun w : ℝ × (E × E) ↦ (w.1,w.2.2)))).sub
      (hg.comp (by fun_prop : ContDiff ℝ ∞ (fun w : ℝ × (E × E) ↦ (w.1,w.2.1))))
  apply pull_angular_eq_of_eqOn (s := Icc (0:ℝ) 1 ×ˢ Set.univ)
    ((uniqueDiffOn_Icc_zero_one.prod uniqueDiffOn_univ) z ⟨hz,trivial⟩) ⟨hz,trivial⟩
    ((hv.comp z hf.contDiffAt).differentiableAt (by simp)) (hd.differentiable (by simp) z)
    (pairVector_ne_zero p hs' hxy) (sub_ne_zero.mpr ((hi t).ne hxy.symm))
  intro w hw
  exact he ⟨w.1,hw.1⟩ w.2.1 w.2.2

theorem bottom (p : SmoothLoop) : SideTrace (form p) (fun t ↦ (0,t)) Prod.snd := by
  apply sideTrace_of_directions p _ _ (by fun_prop) contDiff_snd
    (fun t ↦ ⟨by simp, t.property⟩) (fun _ ↦ Function.injective_id)
  intro t x y
  simp only [pairVector_eq, directionVector_bottom, normalize_normalize]

theorem normalize_top (p : SmoothLoop) (t : I) (x y : E) :
    normalize (pairVector p ((1,t),x,y)) = normalize (p.motion (t,y) - p.motion (t,x)) := by
  rw [pairVector_eq]
  change normalize (directionVector p 1 t (midpoint ℝ x y) ‖y-x‖ (normalize (y-x))) = _
  rw [directionVector_top, ← midpoint_normalize x y, add_sub_cancel_right]
  by_cases h : x = y
  · simp [h, secant_zero]
  · have hpos := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm h))
    have hsm := smul_secant (f := fun x ↦ p.motion (t,x))
      ((p.smooth_motion.comp (contDiff_const.prodMk contDiff_id)).of_le (by simp))
      x ‖y-x‖ (normalize (y-x))
    rw [norm_smul_normalize, add_sub_cancel] at hsm
    simpa only [normalize_smul_of_pos hpos] using congrArg NormedSpace.normalize hsm

theorem top (p : SmoothLoop) : SideTrace (form p) (fun t ↦ (1,t)) p.motion := by
  apply sideTrace_of_directions p _ _ (by fun_prop) p.smooth_motion
    (fun t ↦ ⟨by simp, t.property⟩) _ (normalize_top p)
  intro t x y h
  apply (representative (p.path t).val.1.val).injective
  change representative (p.path t).val.1.val x = representative (p.path t).val.1.val y
  rw [representative_apply, representative_apply, ← p.motion_eq t, ← p.motion_eq t]
  exact h

private theorem verticalSide (p : SmoothLoop) (t : I) (ht : t = 0 ∨ t = 1) :
    SideTrace (form p) (fun s ↦ (s,t)) Prod.snd := by
  apply sideTrace_of_directions p _ _ (by fun_prop) contDiff_snd
    (fun s ↦ ⟨s.property,t.property⟩) (fun _ ↦ Function.injective_id)
  intro s x y
  simp only [pairVector_eq, directionVector_ends p s t ht, normalize_normalize]

theorem left (p : SmoothLoop) : SideTrace (form p) (fun s ↦ (s,0)) Prod.snd := verticalSide p 0 (Or.inl rfl)

theorem right (p : SmoothLoop) : SideTrace (form p) (fun s ↦ (s,1)) Prod.snd := verticalSide p 1 (Or.inr rfl)

end

end Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison.LocalPropagator
