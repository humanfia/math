-- Adapted from this LOT tree, o070/x0183 at fb27250, WallWork.lean.
-- Adapted from this LOT tree, o063/1f97b20 at 1f97b20, WallWork.lean.
import Submission.Obl.Weinstein__markedCoulombGalerkinWindows.WallMetric

/-! Exact continuation work in the presence of the auxiliary harmonic barrier. -/

noncomputable section
open Submission.Obl.Weinstein__markedCoulombGalerkinWindows
open Submission.Obl.Weinstein__markedCoulombGalerkinWindows.HarmonicWall
namespace Submission.Obl.Weinstein__cofinalCoulombWallCrossings.HarmonicWall

open Function CoulombMetric
open scoped Topology ContDiff Gradient RealInnerProductSpace

variable {Z V G Y : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]

private theorem moving_derivative {F : Z × Y → ℝ} {q : ℝ → Z} {x : ℝ → Y}
    {q' : Z} {x' : Y} {t : ℝ} (hF : DifferentiableAt ℝ F (q t,x t))
    (dq : HasDerivAt q q' t) (dx : HasDerivAt x x' t) :
    HasDerivAt (fun s => F (q s,x s))
      (fderiv ℝ (fun a => F (a,x t)) (q t) q' + fderiv ℝ (fun b => F (q t,b)) (x t) x') t := by
  let D := fderiv ℝ F (q t,x t)
  have h₁ : fderiv ℝ (fun a => F (a,x t)) (q t) = D.comp (ContinuousLinearMap.inl ℝ Z Y) :=
    (hF.hasFDerivAt.comp (q t) ((hasFDerivAt_id (q t)).prodMk (hasFDerivAt_const (x t) (q t)))).fderiv
  have h₂ : fderiv ℝ (fun a => F (q t,a)) (x t) = D.comp (ContinuousLinearMap.inr ℝ Z Y) :=
    (hF.hasFDerivAt.comp (x t) ((hasFDerivAt_const (q t) (x t)).prodMk (hasFDerivAt_id (x t)))).fderiv
  apply (hF.hasFDerivAt.comp_hasDerivAt t (dq.prodMk dx)).congr_deriv
  rw [h₁,h₂]
  change D (q',x') = D (q',0) + D (0,x')
  rw [← map_add]
  simp

/-- Only the physical action contributes parameter work. The scalar
coordinate contributes its full squared speed to the dissipation. -/
theorem ramp_work {A R η : ℝ} (p : Transition A R η) (f : Z → V → ℝ) (h : V → ℝ)
    (hf : ContDiff ℝ ∞ (uncurry f)) (hh : ContDiff ℝ ∞ h)
    {q : ℝ → Z} {x : ℝ → Lifted V} {t : ℝ} {q' : Z} (dq : HasDerivAt q q' t)
    (L : G →L[ℝ] V) {r u : V} (df : HasGradientAt (f (q t)) r (x t).snd)
    (du : HasGradientAt h u (x t).snd)
    (dx : HasDerivAt x (-tangent (includePhysical.comp L) (liftedGradient p h (x t) r u)) t) :
    let s := (x t).fst
    let b := (x t).snd
    let v := velocity A (p.k (h b)) s
    let w := r+((s+2)*deriv p.k (h b)) • u
    HasDerivAt (fun a => liftedAction p (f (q a)) h (x a))
      (fderiv ℝ (fun a => f a b) (q t) q' - v^2 - (‖w‖^2+‖scalar L w‖^2)) t := by
  let S := WithLp.fstL 2 ℝ ℝ V
  let P := WithLp.sndL 2 ℝ ℝ V
  let F (z : Z × Lifted V) := liftedAction p (f z.1) h z.2
  let G₀ := liftedGradient p h (x t) r u
  let L₀ := includePhysical.comp L
  have smooth : ContDiff ℝ ∞ F := by
    have hk := p.smooth
    have hx : ContDiff ℝ ∞ (fun z : Z × Lifted V => f z.1 (P z.2)) :=
      hf.comp (contDiff_fst.prodMk (P.contDiff.comp contDiff_snd))
    change ContDiff ℝ ∞ (fun z : Z × Lifted V => f z.1 (P z.2) + potential A (p.k (h (P z.2))) (S z.2))
    unfold potential
    fun_prop
  have gradient := lifted_gradient p (x t) df du
  have der := moving_derivative (smooth.differentiable (by simp) (q t,x t)) dq dx
  apply der.congr_deriv
  change fderiv ℝ (fun a => f a (x t).snd + potential A (p.k (h (x t).snd)) (x t).fst) (q t) q' +
    fderiv ℝ (liftedAction p (f (q t)) h) (x t) (-tangent L₀ G₀) = _
  rw [fderiv_add_const,gradient.hasFDerivAt.fderiv]
  change _ + ⟪G₀,-tangent L₀ G₀⟫ = _
  rw [inner_neg_right,dissipation,WithLp.prod_norm_sq_eq_of_L2,scalar_lift]
  change _ + -(‖-velocity A (p.k (h (x t).snd)) (x t).fst‖^2 + _ + _) = _
  rw [norm_neg,Real.norm_eq_abs,sq_abs]
  have physical : G₀.snd = r+(((x t).fst+2)*deriv p.k (h (x t).snd)) • u := rfl
  rw [physical]
  ring

end Submission.Obl.Weinstein__cofinalCoulombWallCrossings.HarmonicWall
