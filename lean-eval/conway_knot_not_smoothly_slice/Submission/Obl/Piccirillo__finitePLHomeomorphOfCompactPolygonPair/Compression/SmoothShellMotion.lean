-- Adapted from this LOT tree, o014 (x0096, x0043), f1bea47, Submission/Obl/Piccirillo__vertexMovesOfTopEquivalence/SmoothShellMotion.lean.
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.ShellMotion
import Submission.Lib.SmoothNormalDisks

/-! The longitudinal motion is smooth on smooth angular data. At an interior
time the normal modulus gives a smooth inverse for the longitudinal correction,
so the moving parametrization is an immersion. -/

noncomputable section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression

open Set Metric Function Topology
open Submission.Lib.SmoothNormalDisks (circleRotation circleRotation_smooth circleRotation_deriv circleRotation_norm)
open Submission.Lib.RoundTorusWinding (signedCircle_apply)
open scoped ContDiff

/-- Real time and angle coordinates for the two complex position coordinates. -/
def shellPosition (a : ℝ) (k : ℤˣ) (L : C(Circle,ℝ)) (v : C(Circle,Circle)) (p : ℝ × ℝ) : ℂ × ℂ :=
  (circleRotation (((k:ℤ):ℝ)*p.2 + (1-p.1)*L (Circle.exp p.2)),
    straightRadius a p.1 (L (Circle.exp p.2)) • (v (Circle.exp p.2):ℂ))

theorem shellPosition_model (a : ℝ) (k : ℤˣ) (L : C(Circle,ℝ)) (v : C(Circle,Circle))
    (s : unitInterval) (x : ℝ) :
    shellPosition a k L v (s,x) = (((shellMotion a k L v (s,Circle.exp x)).1 : ℂ),
      (shellMotion a k L v (s,Circle.exp x)).2) := by
  refine Prod.ext ?_ (by rfl)
  change (Circle.exp (((k:ℤ):ℝ)*x + (1-(s:ℝ))*L (Circle.exp x)) : ℂ) =
    ((Submission.Lib.RoundTorusWinding.signedCircle k (Circle.exp x) * Circle.exp ((1-(s:ℝ))*L (Circle.exp x)) : Circle) : ℂ)
  rw [Circle.exp_add,Circle.exp_intCast_mul,signedCircle_apply]

theorem shellPosition_smoothAt {a : ℝ} {k : ℤˣ} {L : C(Circle,ℝ)} {v : C(Circle,Circle)}
    (hl : ContDiff ℝ ∞ (fun x : ℝ => L (Circle.exp x)))
    (hv : ContDiff ℝ ∞ (fun x : ℝ => (v (Circle.exp x):ℂ)))
    {p : ℝ × ℝ} (hp : 0 ≤ p.1) : ContDiffAt ℝ ∞ (shellPosition a k L v) p := by
  have l : ContDiff ℝ ∞ (fun q : ℝ × ℝ => L (Circle.exp q.2)) := hl.comp contDiff_snd
  have angle : ContDiff ℝ ∞ (fun q : ℝ × ℝ => ((k:ℤ):ℝ)*q.2+(1-q.1)*L (Circle.exp q.2)) :=
    (contDiff_const.mul contDiff_snd).add ((contDiff_const.sub contDiff_fst).mul l)
  have pos : 0 < 1+p.1*Real.exp (L (Circle.exp p.2)) := by positivity
  have rr : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => straightRadius a q.1 (L (Circle.exp q.2))) p :=
    (contDiff_const.mul (contDiff_const.sub contDiff_fst)).contDiffAt.div
      (contDiff_const.add (contDiff_fst.mul (Real.contDiff_exp.comp l))).contDiffAt pos.ne'
  exact (circleRotation_smooth.comp angle).contDiffAt.prodMk (rr.smul (hv.comp contDiff_snd).contDiffAt)

private def readCorrection (a s : ℝ) (q : ℂ × ℂ) : ℝ := (a*(1-s)/‖q.2‖ - 1)/s

private def readSignedAngle (a s : ℝ) (q : ℂ × ℂ) : ℂ :=
  q.1 * circleRotation (-((1-s)*Real.log (readCorrection a s q)))

private theorem readCorrection_position {a : ℝ} (ha : 0 < a) (k : ℤˣ) (L : C(Circle,ℝ))
    (v : C(Circle,Circle)) {s : unitInterval} (hs : 0 < s) (he : s < 1) (x : ℝ) :
    readCorrection a s (shellPosition a k L v (s,x)) = Real.exp (L (Circle.exp x)) := by
  rw [readCorrection,shellPosition_model,shellMotion_radius ha.le]
  change (a*(1-(s:ℝ))/(a*(1-(s:ℝ))/(1+(s:ℝ)*Real.exp _))-1)/(s:ℝ) = _
  have ne : (1-(s:ℝ)) ≠ 0 := (sub_pos.mpr (show (s:ℝ) < 1 from he)).ne'
  have ns : (s:ℝ) ≠ 0 := (show (0:ℝ) < (s:ℝ) from hs).ne'
  field_simp [ha.ne',ne,ns]
  ring

private theorem readSignedAngle_position {a : ℝ} (ha : 0 < a) (k : ℤˣ) (L : C(Circle,ℝ))
    (v : C(Circle,Circle)) {s : unitInterval} (hs : 0 < s) (he : s < 1) (x : ℝ) :
    readSignedAngle a s (shellPosition a k L v (s,x)) = circleRotation (((k:ℤ):ℝ)*x) := by
  rw [readSignedAngle,readCorrection_position ha k L v hs he,Real.log_exp]
  have rot (b c : ℝ) : circleRotation b * circleRotation c = circleRotation (b+c) :=
    congrArg (fun q : Circle => (q:ℂ)) (Circle.exp_add b c).symm
  change circleRotation (((k:ℤ):ℝ)*x + (1-(s:ℝ))*L (Circle.exp x)) *
    circleRotation (-((1-(s:ℝ))*L (Circle.exp x))) = _
  rw [rot,add_neg_cancel_right]

private theorem readSignedAngle_smoothAt {a : ℝ} (ha : 0 < a) (k : ℤˣ) (L : C(Circle,ℝ))
    (v : C(Circle,Circle)) {s : unitInterval} (hs : 0 < s) (he : s < 1) (x : ℝ) :
    ContDiffAt ℝ ∞ (readSignedAngle a s) (shellPosition a k L v (s,x)) := by
  let q := shellPosition a k L v (s,x)
  have nz : q.2 ≠ 0 := by
    apply norm_pos_iff.mp
    dsimp only [q]
    rw [shellPosition_model,shellMotion_radius ha.le]
    exact div_pos (mul_pos ha (sub_pos.mpr (show (s:ℝ)<1 from he)))
      (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg s.property.1 (Real.exp_pos _).le))
  have nr : ContDiffAt ℝ ∞ (fun p : ℂ × ℂ => ‖p.2‖) q := contDiffAt_snd.norm ℝ nz
  have read : ContDiffAt ℝ ∞ (readCorrection a s) q :=
    ((contDiffAt_const.div nr (norm_ne_zero_iff.mpr nz)).sub contDiffAt_const).div_const _
  have pos : 0 < readCorrection a s q := (readCorrection_position ha k L v hs he x).symm ▸ Real.exp_pos _
  exact contDiffAt_fst.mul (circleRotation_smooth.contDiffAt.comp _
    ((contDiffAt_const.mul ((Real.contDiffAt_log.mpr pos.ne').comp _ read)).neg))

private theorem rotation_scale_regular (k : ℤˣ) (x : ℝ) :
    deriv (fun y : ℝ => circleRotation (((k:ℤ):ℝ)*y)) x ≠ 0 := by
  have hs := (circleRotation_deriv (((k:ℤ):ℝ)*x)).scomp x ((hasDerivAt_id' x).const_mul ((k:ℤ):ℝ))
  have nz : ((k:ℤ):ℝ) ≠ 0 := by exact_mod_cast k.ne_zero
  have nc : circleRotation (((k:ℤ):ℝ)*x) ≠ 0 := by
    apply norm_ne_zero_iff.mp
    rw [circleRotation_norm]
    norm_num
  exact hs.deriv ▸ smul_ne_zero (mul_ne_zero nz one_ne_zero) (mul_ne_zero nc Complex.I_ne_zero)

/-- Every intermediate curve is immersed. At the initial shell this uses the
given immersion of the original boundary curve. -/
theorem shellPosition_regular {a : ℝ} (ha : 0 < a) (k : ℤˣ) (L : C(Circle,ℝ)) (v : C(Circle,Circle))
    (hl : ContDiff ℝ ∞ (fun x : ℝ => L (Circle.exp x)))
    (hv : ContDiff ℝ ∞ (fun x : ℝ => (v (Circle.exp x):ℂ)))
    (start : ∀ x : ℝ, deriv (fun y : ℝ => shellPosition a k L v (0,y)) x ≠ 0)
    (s : unitInterval) (x : ℝ) : deriv (fun y : ℝ => shellPosition a k L v (s,y)) x ≠ 0 := by
  by_cases h0 : s = 0
  · subst s
    exact start x
  let f (y : ℝ) := shellPosition a k L v (s,y)
  have df : DifferentiableAt ℝ f x := ((shellPosition_smoothAt hl hv (p := ((s:ℝ),x)) s.property.1).comp x
    (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)
  intro zero
  by_cases h1 : s = 1
  · subst s
    have ef : (fun y : ℝ => (f y).1) = fun y : ℝ => circleRotation (((k:ℤ):ℝ)*y) := by
      funext y
      simp [f,shellPosition]
    have dd := ((ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt x df.hasDerivAt).deriv
    change deriv (fun y : ℝ => (f y).1) x = (deriv f x).1 at dd
    rw [ef] at dd
    exact rotation_scale_regular k x (dd.trans (congrArg Prod.fst zero))
  have s0 : 0 < s := lt_of_le_of_ne s.property.1 (Ne.symm h0)
  have s1 : s < 1 := lt_of_le_of_ne s.property.2 h1
  let R := readSignedAngle a s
  have dR : DifferentiableAt ℝ R (f x) :=
    (readSignedAngle_smoothAt ha k L v s0 s1 x).differentiableAt (by simp)
  have comp := dR.hasFDerivAt.comp_hasDerivAt x df.hasDerivAt
  have ef : R ∘ f = fun y : ℝ => circleRotation (((k:ℤ):ℝ)*y) :=
    funext (readSignedAngle_position ha k L v s0 s1)
  have res := comp.deriv
  rw [ef] at res
  change deriv f x = 0 at zero
  rw [zero,map_zero] at res
  exact rotation_scale_regular k x res

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression
