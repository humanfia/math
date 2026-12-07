-- Adapted from o003/x0014, 68b6b99, Submission/Obl/Disk__nontrivialFundamentalGroup/AmbientFrames.lean.
import Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison.HomotopyData

/-!
# Smooth ambient coordinates with the prescribed end loops

A smooth loop has a global displacement and a smooth residual relative to
the affine reference frame. Correct both smooth approximations by their
endpoint errors. This gives the original motion and the original frame,
including their given ambient extensions, at both ends.
-/

namespace Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison.AmbientFrames

open Set Function Filter Topology
open Submission.Lib Submission.Lib.TetrahedronIntegral
open Submission.Obl.Disk__smoothFramedLoopRepresentative
open Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison.RelativeApproximation
open Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison.HomotopyData
open scoped ContDiff unitInterval Distributions

noncomputable section

def rawDisp (l : SmoothLoop) (z : ℝ × E) := l.motion z - z.2

def reference (d : E → E) (s : ℝ) (x : E) := ContinuousLinearMap.id ℝ E + s • fderiv ℝ d x

def rawResidual (l : SmoothLoop) (z : Base × E) :=
  l.frame z - reference (fun x ↦ rawDisp l (z.1.2,x)) z.1.1 z.2

theorem smooth_rawDisp (l : SmoothLoop) : ContDiff ℝ ∞ (rawDisp l) := l.smooth_motion.sub contDiff_snd

theorem smooth_reference {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {d : X → E → E}
    {s : X → ℝ} {m : X → E} (hd : ContDiff ℝ ∞ d.uncurry) (hs : ContDiff ℝ ∞ s) (hm : ContDiff ℝ ∞ m) :
    ContDiff ℝ ∞ (fun z ↦ reference (d z) (s z) (m z)) :=
  contDiff_const.add (hs.smul (ContDiff.fderiv (m := ∞) hd hm (by simp)))

theorem smooth_rawResidual (l : SmoothLoop) : ContDiff ℝ ∞ (rawResidual l) := by
  apply l.smooth_frame.sub
  apply smooth_reference (d := fun z : Base × E ↦ fun y ↦ rawDisp l (z.1.2,y))
  · exact (smooth_rawDisp l).comp (by fun_prop : ContDiff ℝ ∞ (fun z : (Base × E) × E ↦ (z.1.1.2,z.2)))
  all_goals fun_prop

theorem reference_eq (d : DiskDisplacement) (s : ℝ) (x : E) : reference d s x = referenceFrame d s x := by
  rw [reference,referenceFrame,spatialDeriv_apply]

theorem rawDisp_eq (l : SmoothLoop) (t : I) : (fun x ↦ rawDisp l (t,x)) = displacement l.path t := by
  funext x
  change l.motion (t,x)-x = _
  rw [l.motion_eq]
  change x + displacement l.path t x - x = _
  abel

theorem rawResidual_eq (l : SmoothLoop) (z : Parameters) :
    rawResidual l (chartPoint z) = Submission.Obl.Disk__smoothFramedLoopRepresentative.residual l.path z := by
  change l.frame ((z.2.1,z.1),z.2.2) - reference (fun x ↦ rawDisp l (z.1,x)) z.2.1 z.2.2 = _
  rw [l.frame_eq,rawDisp_eq,reference_eq]
  rfl

theorem smooth_correct {X V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {a : X → ℝ} {g p g₀ q g₁ : X → V} (ha : ContDiff ℝ ∞ a) (hg : ContDiff ℝ ∞ g)
    (hp : ContDiff ℝ ∞ p) (hg₀ : ContDiff ℝ ∞ g₀) (hq : ContDiff ℝ ∞ q) (hg₁ : ContDiff ℝ ∞ g₁) :
    ContDiff ℝ ∞ (fun z ↦ correct (a z) (g z) (p z) (g₀ z) (q z) (g₁ z)) :=
  (hg.add ((contDiff_const.sub ha).smul (hp.sub hg₀))).add (ha.smul (hq.sub hg₁))

def motionD (p q : SmoothLoop) (g : Base → DiskDisplacement) (z : Base × E) : E :=
  correct z.1.1 (g z.1 z.2) (rawDisp p (z.1.2,z.2)) (g (0,z.1.2) z.2)
    (rawDisp q (z.1.2,z.2)) (g (1,z.1.2) z.2)

def frameR (p q : SmoothLoop) (f : FrameChart → MatrixSpace) (z : FrameChart) :=
  correct z.1 (f z) (rawResidual p z.2) (f (0,z.2)) (rawResidual q z.2) (f (1,z.2))

def frame (p q : SmoothLoop) (g : Base → DiskDisplacement) (f : FrameChart → MatrixSpace) (z : FrameChart) :=
  reference (fun x ↦ motionD p q g ((z.1,z.2.1.2),x)) z.2.1.1 z.2.2 + frameR p q f z

theorem smooth_motionD (p q : SmoothLoop) (g : Base → DiskDisplacement) (hg : ContDiff ℝ ∞ (fun z : Base × E ↦ g z.1 z.2)) :
    ContDiff ℝ ∞ (motionD p q g) := by
  apply smooth_correct (contDiff_fst.comp contDiff_fst) hg
  · exact (smooth_rawDisp p).comp (by fun_prop : ContDiff ℝ ∞ (fun z : Base × E ↦ (z.1.2,z.2)))
  · exact hg.comp (by fun_prop : ContDiff ℝ ∞ (fun z : Base × E ↦ (((0:ℝ),z.1.2),z.2)))
  · exact (smooth_rawDisp q).comp (by fun_prop : ContDiff ℝ ∞ (fun z : Base × E ↦ (z.1.2,z.2)))
  · exact hg.comp (by fun_prop : ContDiff ℝ ∞ (fun z : Base × E ↦ (((1:ℝ),z.1.2),z.2)))

theorem smooth_frame (p q : SmoothLoop) (g : Base → DiskDisplacement) (f : FrameChart → MatrixSpace)
    (hg : ContDiff ℝ ∞ (fun z : Base × E ↦ g z.1 z.2)) (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (frame p q g f) := by
  apply ContDiff.add
  · apply smooth_reference (d := fun z : FrameChart ↦ fun x ↦ motionD p q g ((z.1,z.2.1.2),x))
    · exact (smooth_motionD p q g hg).comp (by fun_prop : ContDiff ℝ ∞ (fun y : FrameChart × E ↦ ((y.1.1,y.1.2.1.2),y.2)))
    all_goals fun_prop
  · exact smooth_correct contDiff_fst hf ((smooth_rawResidual p).comp contDiff_snd)
      (hf.comp (contDiff_const.prodMk contDiff_snd)) ((smooth_rawResidual q).comp contDiff_snd)
      (hf.comp (contDiff_const.prodMk contDiff_snd))

theorem motionD_zero (p q : SmoothLoop) (g : Base → DiskDisplacement) (t : ℝ) (x : E) :
    motionD p q g ((0,t),x) = rawDisp p (t,x) := correct_zero ..

theorem motionD_one (p q : SmoothLoop) (g : Base → DiskDisplacement) (t : ℝ) (x : E) :
    motionD p q g ((1,t),x) = rawDisp q (t,x) := correct_one ..

theorem frame_zero (p q : SmoothLoop) (g : Base → DiskDisplacement) (f : FrameChart → MatrixSpace) (z : Base × E) :
    frame p q g f (0,z) = p.frame z := by
  simp only [frame,motionD_zero,frameR,correct_zero,rawResidual,add_sub_cancel]

theorem frame_one (p q : SmoothLoop) (g : Base → DiskDisplacement) (f : FrameChart → MatrixSpace) (z : Base × E) :
    frame p q g f (1,z) = q.frame z := by
  simp only [frame,motionD_one,frameR,correct_one,rawResidual,add_sub_cancel]

variable {p q : SmoothLoop} (P : p.path.Homotopy q.path)

theorem eval_correct (s : ℝ) (g p g₀ q g₁ : DiskDisplacement) (x : E) :
    correct s g p g₀ q g₁ x = correct s (g x) (p x) (g₀ x) (q x) (g₁ x) := by simp [correct]

theorem motionD_eq (g : Base → DiskDisplacement) (z : Times) (x : E) :
    motionD p q g (timesPoint z,x) = adjustedD P g z x := by
  rw [adjustedD,eval_correct]
  unfold motionD
  simp only [timesPoint,disp,Path.Homotopy.eval_zero,Path.Homotopy.eval_one]
  rw [congrFun (rawDisp_eq p z.2) x,congrFun (rawDisp_eq q z.2) x]

theorem frameR_eq (f : FrameChart → MatrixSpace) (z : FrameTimes) :
    frameR p q f (framePoint z) = adjustedR P f z := by
  simp only [adjustedR,resid,Path.Homotopy.eval_zero,Path.Homotopy.eval_one,frameR,framePoint,rawResidual_eq]

theorem frame_eq (g : Base → DiskDisplacement) (f : FrameChart → MatrixSpace) (z : FrameTimes) :
    frame p q g f (framePoint z) = referenceFrame (adjustedD P g (times z)) z.2.2.1 z.2.2.2 + adjustedR P f z := by
  change reference (fun x ↦ motionD p q g (timesPoint (times z),x)) _ _ + frameR p q f (framePoint z) = _
  rw [funext (motionD_eq P g (times z)),reference_eq,frameR_eq P]
  rfl

end

end Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison.AmbientFrames
