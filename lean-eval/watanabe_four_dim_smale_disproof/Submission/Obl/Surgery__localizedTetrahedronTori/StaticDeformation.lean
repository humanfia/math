import Submission.Obl.Surgery__localizedTetrahedronTori.StaticExtensionPath
import Submission.Obl.Surgery__localizedTetrahedronTori.StaticExtensions

/-! The stationary extension with arbitrary fixed controls lies in a
single smooth family of ambient diffeomorphisms starting at the identity.
Every member has support in the same physical slab for all unit times. -/

namespace Submission.Obl.Surgery__localizedTetrahedronTori.StaticDeformation

open StaticDeletions TypeIPush BallMotion StaticExtensionPath
open Submission.Lib.StaticSurgeryCoordinates Set Metric
open scoped Manifold ContDiff unitInterval

noncomputable section

variable {M : Model} (K : Family M)

private def ball (rev : Bool) (s : ℝ) : Space ≃ₘ[ℝ] Space :=
  if rev then (path K.ballMotion K.ballMotion s).symm else path K.ballMotion K.ballMotion s

private theorem smooth_ball (rev : Bool) : ContDiff ℝ ∞ (fun p : ℝ × Space ↦ ball K rev p.1 p.2) := by
  cases rev
  · exact (StaticExtensionPath.motion K.ballMotion K.ballMotion).smooth
  · exact (StaticExtensionPath.motion K.ballMotion K.ballMotion).smooth_inv

private theorem ball_zero (rev : Bool) : ball K rev 0 = Diffeomorph.refl _ _ _ := by
  have H := StaticExtensionPath.start (B := K.ballMotion) (L := K.ballMotion) (K.start ..) (K.start ..)
  have h : path K.ballMotion K.ballMotion 0 = Diffeomorph.refl _ _ _ :=
    DFunLike.ext _ _ fun x ↦ congrArg (fun e : Equiv.Perm Space ↦ e x) H
  cases rev <;> simp [ball,h]

private theorem ball_one (rev : Bool) : ball K rev 1 = K.extDir rev 0 0 := by
  have H := StaticExtensionPath.finish K.ballMotion K.ballMotion
  have h : path K.ballMotion K.ballMotion 1 = extension K.ballMotion K.ballMotion :=
    DFunLike.ext _ _ fun x ↦ congrArg (fun e : Equiv.Perm Space ↦ e x) H
  cases rev <;> simp [ball,h,Family.extDir,Family.extMap]

private theorem ball_outside (rev : Bool) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1)
    {x : Space} (hx : x ∉ K.carrier) : ball K rev s x = x := by
  have hf (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) (v : V) (hv : v ∉ closedBall 0 M.R) :
      K.ballMotion.perm t v = v := by
    rw [mem_closedBall_zero_iff,not_le] at hv
    exact K.far (0,0,⟨t,ht⟩) v (by linarith [M.positive])
  have h := same_supported K.ballMotion (K.start ..) hf hs hx
  cases rev
  · exact h
  · exact (path K.ballMotion K.ballMotion s).symm_apply_eq.mpr h.symm

/-- The two controls are contracted through genuine extensions. Their common
zero-control endpoint is joined to the identity by running the same ball
path on the two sides of the suspended page. -/
def deform (rev : Bool) (m b s : ℝ) : Space ≃ₘ[ℝ] Space :=
  ((ball K rev s).trans (K.extDir rev 0 0).symm).trans (K.extDir rev (s*m) (s*b))

theorem smooth_deform (rev : Bool) :
    ContDiff ℝ ∞ (fun z : Parameters × Space ↦ deform K rev z.1.1 z.1.2.1 z.1.2.2 z.2) := by
  simp only [deform,Diffeomorph.coe_trans,Function.comp_apply]
  let s (z : Parameters × Space) := z.1.2.2
  have hs : ContDiff ℝ ∞ s := contDiff_snd.comp (contDiff_snd.comp contDiff_fst)
  let v (z : Parameters × Space) := ball K rev (s z) z.2
  have hv : ContDiff ℝ ∞ v := (smooth_ball K rev).comp
    (f := fun z : Parameters × Space ↦ (s z,z.2)) (hs.prodMk contDiff_snd)
  let w (z : Parameters × Space) := (K.extDir rev 0 0).symm (v z)
  have hw : ContDiff ℝ ∞ w := (K.extDir rev 0 0).symm.contDiff.comp hv
  let p (z : Parameters × Space) : Parameters := (s z*z.1.1,s z*z.1.2.1,s z)
  have hp : ContDiff ℝ ∞ p := (hs.mul (contDiff_fst.comp contDiff_fst)).prodMk
    ((hs.mul (contDiff_fst.comp (contDiff_snd.comp contDiff_fst))).prodMk hs)
  exact (K.smooth_extDir rev).comp (f := fun z ↦ (p z,w z)) (hp.prodMk hw)

theorem deform_zero (rev : Bool) (m b : ℝ) : deform K rev m b 0 = Diffeomorph.refl _ _ _ := by
  ext1 x
  simp [deform,ball_zero]

theorem deform_one (rev : Bool) (m b : ℝ) : deform K rev m b 1 = K.extDir rev m b := by
  ext1 x
  simp [deform,ball_one]

theorem deform_outside (rev : Bool) (m b : ℝ) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1)
    {x : Space} (hx : x ∉ K.carrier) : deform K rev m b s x = x := by
  change K.extDir rev (s*m) (s*b) ((K.extDir rev 0 0).symm (ball K rev s x)) = x
  have hz : (K.extDir rev 0 0).symm x = x := (K.extDir rev 0 0).symm_apply_eq.mpr (K.bounded rev 0 0 hx).symm
  rw [ball_outside K rev hs hx,hz,K.bounded rev _ _ hx]

end
end Submission.Obl.Surgery__localizedTetrahedronTori.StaticDeformation
