-- Adapted from o003/x0014, 4ddf7c5, Submission/Obl/Disk__nontrivialFundamentalGroup/SmoothDirections.lean.
import Submission.Lib.TetrahedronIntegral
import Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison.PairCollision

/-!
# Smooth chord directions in a framed clutching chart

With base coordinates `(s,t)`, shrink the chord by the factor `s` about its
midpoint, apply the motion at time `t`, and take the divided difference.
The linear map `frame(s,t,m) ∘ (D motion(t,m))⁻¹` at the midpoint supplies
the prescribed collision value for each base point and the prescribed maps
on the four sides.
-/

namespace Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison.SmoothDirections

open Set Filter Topology NormedSpace
open Submission.Lib
open Submission.Lib.TetrahedronIntegral
open Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison.PairCollision
open scoped ContDiff Manifold unitInterval NNReal

noncomputable section

def spatial (p : SmoothLoop) (t : ℝ) (x : E) : E →L[ℝ] E := fderiv ℝ (fun y ↦ p.motion (t,y)) x

theorem contDiff_spatial (p : SmoothLoop) : ContDiff ℝ ∞ (fun z : ℝ × E ↦ spatial p z.1 z.2) := by
  apply ContDiff.fderiv (f := fun z : ℝ × E ↦ fun x ↦ p.motion (z.1, x)) (m := ∞)
  · exact p.smooth_motion.comp (by fun_prop : ContDiff ℝ ∞ (fun z : (ℝ × E) × E ↦ (z.1.1, z.2)))
  · exact contDiff_snd
  · simp

private def diffeo (p : SmoothLoop) (t : I) := representative (p.path t).val.1.val

private theorem motion_eq_diffeo (p : SmoothLoop) (t : I) :
    (fun x ↦ p.motion (t,x)) = (diffeo p t : E → E) := by
  funext x
  exact (p.motion_eq t x).trans (representative_apply _ _).symm

theorem spatial_invertible (p : SmoothLoop) {t : ℝ} (ht : t ∈ Icc 0 1) (x : E) :
    (spatial p t x).IsInvertible := by
  let τ : I := ⟨t,ht⟩
  change (fderiv ℝ (fun x ↦ p.motion (τ,x)) x).IsInvertible
  rw [motion_eq_diffeo p τ, ← show mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (diffeo p τ) x =
    fderiv ℝ (diffeo p τ) x from mfderiv_eq_fderiv]
  exact (diffeo p τ).isInvertible_mfderiv (by simp)

private theorem norm_gt_one_of_outside {x : E} (hx : x ∉ FixedDisk.ball 4) : 1 < ‖x‖ := by
  change x ∉ Metric.closedBall (0 : E) 1 at hx
  simpa [Metric.mem_closedBall, dist_zero_right] using hx

theorem frame_bijective (p : SmoothLoop) {q : Base} (hq : q ∈ square) (x : E) :
    Function.Bijective (p.frame (q,x)) := by
  by_cases hx : x ∈ FixedDisk.ball 4
  · let s : I := ⟨q.1,hq.1⟩
    let t : I := ⟨q.2,hq.2⟩
    let y : ↥(FixedDisk.ball 4) := ⟨x,hx⟩
    change Function.Bijective (p.frame (((s : ℝ), (t : ℝ)),y.val))
    rw [p.frame_eq s t y]
    exact ((p.path t).val.2 (s,y)).property
  · obtain ⟨r, hr, hc⟩ := p.collar
    rw [(hc q hq x (hr.trans (norm_gt_one_of_outside hx))).2]
    exact Function.bijective_id

private theorem spatial_outside (p : SmoothLoop) (t : I) {x : E} (hx : x ∉ FixedDisk.ball 4) :
    spatial p t x = ContinuousLinearMap.id ℝ E := by
  obtain ⟨r, hr, hc⟩ := p.collar
  have he : (fun y ↦ p.motion (t,y)) =ᶠ[𝓝 x] id := by
    filter_upwards [continuousAt_const.eventually_lt continuous_norm.continuousAt
      (hr.trans (norm_gt_one_of_outside hx))] with y hy
    exact (hc (0,t) ⟨by simp, t.property⟩ y hy).1
  exact he.fderiv_eq.trans (fderiv_id : fderiv ℝ id x = _)

theorem frame_zero (p : SmoothLoop) (t : I) (x : E) :
    p.frame ((0,t),x) = ContinuousLinearMap.id ℝ E := by
  by_cases hx : x ∈ FixedDisk.ball 4
  · let y : ↥(FixedDisk.ball 4) := ⟨x,hx⟩
    have h := p.frame_eq 0 t y
    rw [(p.path t).property.1] at h
    exact h
  · obtain ⟨r, hr, hc⟩ := p.collar
    exact (hc (0,t) ⟨by simp, t.property⟩ x (hr.trans (norm_gt_one_of_outside hx))).2

theorem frame_one (p : SmoothLoop) (t : I) (x : E) : p.frame ((1,t),x) = spatial p t x := by
  by_cases hx : x ∈ FixedDisk.ball 4
  · let y : ↥(FixedDisk.ball 4) := ⟨x,hx⟩
    have h := p.frame_eq 1 t y
    rw [(p.path t).property.2.1] at h
    have hm : (fun u ↦ p.motion (t,u)) = FixedDisk.eval (p.path t).val.1.val := funext (p.motion_eq t)
    change p.frame ((1,t),x) = fderiv ℝ (FixedDisk.eval (p.path t).val.1.val) x at h
    rw [spatial, hm]
    exact h
  · obtain ⟨r, hr, hc⟩ := p.collar
    exact ((hc (1,t) ⟨by simp, t.property⟩ x (hr.trans (norm_gt_one_of_outside hx))).2).trans
      (spatial_outside p t hx).symm

theorem motion_ends (p : SmoothLoop) (t : I) (ht : t = 0 ∨ t = 1) :
    (fun x ↦ p.motion (t,x)) = id := by
  funext x
  rw [p.motion_eq]
  rcases ht with rfl | rfl
  · rw [p.path.source]
    exact add_zero x
  · rw [p.path.target]
    exact add_zero x

theorem frame_ends (p : SmoothLoop) (s t : I) (ht : t = 0 ∨ t = 1) (x : E) :
    p.frame ((s,t),x) = ContinuousLinearMap.id ℝ E := by
  by_cases hx : x ∈ FixedDisk.ball 4
  · let y : ↥(FixedDisk.ball 4) := ⟨x,hx⟩
    have h := p.frame_eq s t y
    rcases ht with rfl | rfl
    · rw [p.path.source] at h
      exact h
    · rw [p.path.target] at h
      exact h
  · obtain ⟨r, hr, hc⟩ := p.collar
    exact (hc (s,t) ⟨s.property, t.property⟩ x (hr.trans (norm_gt_one_of_outside hx))).2

/-- The transformed chord vector in midpoint coordinates. It is a smooth unnormalized
representative of the transformed direction throughout the parameter square. -/
def directionVector (p : SmoothLoop) (s t : ℝ) (m : E) (r : ℝ) (u : E) : E :=
  p.frame ((s,t),m) ((spatial p t m).inverse
    (secant (fun x ↦ p.motion (t,x)) (m - ((s*r)/2) • u) (s*r) u))

theorem contDiffAt_directionVector (p : SmoothLoop) (z : PolarChart) (ht : z.1.2 ∈ Icc 0 1) :
    ContDiffAt ℝ ∞ (fun q : PolarChart ↦
      directionVector p q.1.1 q.1.2 q.2.1 q.2.2.1 q.2.2.2) z := by
  let M (q : PolarChart) := (q.1.2, q.2.1)
  have hM : ContDiff ℝ ∞ M := by dsimp [M]; fun_prop
  have hD := (contDiff_spatial p).comp hM
  have hinv : ContDiffAt ℝ ∞ (ContinuousLinearMap.inverse : (E →L[ℝ] E) → (E →L[ℝ] E))
      (spatial p z.1.2 z.2.1) := (spatial_invertible p ht z.2.1).contDiffAt_map_inverse
  have hi : ContDiffAt ℝ ∞ (fun q : PolarChart ↦ (spatial p q.1.2 q.2.1).inverse) z :=
    ContDiffAt.comp (g := ContinuousLinearMap.inverse) (f := fun q : PolarChart ↦ spatial p q.1.2 q.2.1)
      z hinv hD.contDiffAt
  have hsec := contDiff_secant (f := fun t y ↦ p.motion (t,y)) p.smooth_motion
  have hcoord : ContDiff ℝ ∞ (fun q : PolarChart ↦
      (q.1.2, q.2.1 - ((q.1.1 * q.2.2.1) / 2) • q.2.2.2, q.1.1 * q.2.2.1, q.2.2.2)) := by
    fun_prop
  have hframe := p.smooth_frame.comp (by fun_prop : ContDiff ℝ ∞ (fun q : PolarChart ↦ (q.1,q.2.1)))
  exact hframe.contDiffAt.clm_apply (hi.clm_apply (hsec.comp hcoord).contDiffAt)

theorem directionVector_ne_zero (p : SmoothLoop) {q : Base} (hq : q ∈ square)
    (m : E) (r : ℝ) {u : E} (hu : u ≠ 0) : directionVector p q.1 q.2 m r u ≠ 0 := by
  let t : I := ⟨q.2,hq.2⟩
  have hn : secant (fun x ↦ p.motion (q.2,x)) (m - ((q.1*r)/2) • u) (q.1*r) u ≠ 0 := by
    rw [show (fun x ↦ p.motion (q.2,x)) = (diffeo p t : E → E) from motion_eq_diffeo p t]
    exact secant_ne_zero _ _ _ hu
  intro h
  have hz := (frame_bijective p hq m).1 (h.trans (p.frame (q,m)).map_zero.symm)
  have hD := spatial_invertible p hq.2 m
  exact hn (by rw [← hD.self_apply_inverse (secant _ _ _ _), hz, map_zero])

theorem directionVector_collision (p : SmoothLoop) {q : Base} (hq : q ∈ square) (x u : E) :
    directionVector p q.1 q.2 x 0 u = p.frame (q,x) u := by
  simp only [directionVector, mul_zero, zero_div, zero_smul, sub_zero, secant_zero]
  change p.frame (q,x) ((spatial p q.2 x).inverse (spatial p q.2 x u)) = _
  rw [(spatial_invertible p hq.2 x).inverse_apply_self]

theorem directionVector_bottom (p : SmoothLoop) (t : I) (x : E) (r : ℝ) (u : E) :
    directionVector p 0 t x r u = u := by
  simp only [directionVector, zero_mul, zero_div, zero_smul, sub_zero, secant_zero, frame_zero]
  exact (spatial_invertible p t.property x).inverse_apply_self u

theorem directionVector_top (p : SmoothLoop) (t : I) (x : E) (r : ℝ) (u : E) :
    directionVector p 1 t x r u = secant (fun x ↦ p.motion (t,x)) (x - (r/2) • u) r u := by
  rw [directionVector, frame_one, one_mul,
    (spatial_invertible p t.property x).self_apply_inverse]

theorem directionVector_ends (p : SmoothLoop) (s t : I) (ht : t = 0 ∨ t = 1)
    (x : E) (r : ℝ) (u : E) : directionVector p s t x r u = u := by
  simp only [directionVector, frame_ends p s t ht, spatial, motion_ends p t ht, fderiv_id,
    ContinuousLinearMap.inverse_id, secant, ContinuousLinearMap.id_apply, intervalIntegral.integral_const,
    sub_zero, one_smul]

end

end Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison.SmoothDirections
