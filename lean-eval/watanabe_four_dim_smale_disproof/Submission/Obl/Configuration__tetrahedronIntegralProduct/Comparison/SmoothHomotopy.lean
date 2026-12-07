-- Adapted from o003/x0014, 56d732a, Submission/Obl/Disk__nontrivialFundamentalGroup/SmoothHomotopy.lean.
import Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison.FramedSquare

/-! # A smooth homotopy between any two representatives of a framed loop class -/

namespace Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison.SmoothHomotopy

open Set Function Topology
open Submission.Lib Submission.Lib.TetrahedronIntegral
open Submission.Obl.Disk__smoothFramedLoopRepresentative
open Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison.RelativeApproximation
open Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison.HomotopyData
open Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison.AmbientFrames
open Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison.FramedSquare
open scoped ContDiff unitInterval

noncomputable section

variable {p q : SmoothLoop} (P : p.path.Homotopy q.path) (A : Approximation P)

def slicePath (a : I) : FramedLoop where
  toFun t := compactSquare P A (a,t)
  continuous_toFun := (compactSquare P A).continuous.comp (continuous_const.prodMk continuous_id)
  source' := based P A P.source a
  target' := based P A P.target a

def slice (a : I) : SmoothLoop where
  path := slicePath P A a
  motion := fun z ↦ z.2 + motionD p q A.g ((a,z.1),z.2)
  frame := fun z ↦ AmbientFrames.frame p q A.g A.f (a,z)
  smooth_motion := contDiff_snd.add ((smooth_motionD p q A.g A.smooth_g).comp (by fun_prop))
  smooth_frame := (smooth_frame p q A.g A.f A.smooth_g A.smooth_f).comp (contDiff_const.prodMk contDiff_id)
  motion_eq := by
    intro t x
    change x + motionD p q A.g (timesPoint (a,t),x) = x + adjustedD P A.g (a,t) x
    rw [motionD_eq P]
  frame_eq := by
    intro s t x
    exact AmbientFrames.frame_eq P A.g A.f (a,t,s,x)
  collar := by
    obtain ⟨r,hr,h⟩ := Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison.HomotopyCollar.common A
    exact ⟨r,hr,fun b hb x hx ↦ ⟨(congrArg (x + ·) (h a b hb x hx).1).trans (add_zero _),(h a b hb x hx).2⟩⟩

theorem smoothLoop_ext {l m : SmoothLoop} (hp : l.path = m.path) (hm : l.motion = m.motion)
    (hf : l.frame = m.frame) : l = m := by
  cases l
  cases m
  cases hp
  cases hm
  cases hf
  rfl

theorem start : slice P A 0 = p := by
  apply smoothLoop_ext
  · exact Path.ext (funext (first P A))
  · funext z
    change z.2 + motionD p q A.g ((0,z.1),z.2) = p.motion z
    rw [motionD_zero,rawDisp,add_sub_cancel]
  · exact funext (frame_zero p q A.g A.f)

theorem finish : slice P A 1 = q := by
  apply smoothLoop_ext
  · exact Path.ext (funext (last P A))
  · funext z
    change z.2 + motionD p q A.g ((1,z.1),z.2) = q.motion z
    rw [motionD_one,rawDisp,add_sub_cancel]
  · exact funext (frame_one p q A.g A.f)

def clamp (a : ℝ) : I := ⟨Real.smoothTransition a,Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩

theorem clamp_zero : clamp 0 = 0 := Subtype.ext Real.smoothTransition.zero
theorem clamp_one : clamp 1 = 1 := Subtype.ext Real.smoothTransition.one

def fromApproximation : ClutchingCylinder.SmoothFamily p q where
  slice a := slice P A (clamp a)
  start := clamp_zero ▸ start P A
  finish := clamp_one ▸ finish P A
  smooth_motion := by
    change ContDiff ℝ ∞ (fun z : ℝ × ℝ × E ↦ z.2.2 + motionD p q A.g ((Real.smoothTransition z.1,z.2.1),z.2.2))
    exact (contDiff_snd.comp contDiff_snd).add ((smooth_motionD p q A.g A.smooth_g).comp
      (((Real.smoothTransition.contDiff.comp contDiff_fst).prodMk (contDiff_fst.comp contDiff_snd)).prodMk
        (contDiff_snd.comp contDiff_snd)))
  smooth_frame := (smooth_frame p q A.g A.f A.smooth_g A.smooth_f).comp
    ((Real.smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd)

theorem of_homotopic (h : p.path.Homotopic q.path) : Nonempty (ClutchingCylinder.SmoothFamily p q) := by
  obtain ⟨P⟩ := h
  obtain ⟨A⟩ := exists_approximation P
  exact ⟨fromApproximation P A⟩

theorem of_loopClass (h : p.loopClass = q.loopClass) : Nonempty (ClutchingCylinder.SmoothFamily p q) := by
  apply of_homotopic
  exact Path.Homotopic.Quotient.eq.mp (congrArg FundamentalGroup.toPath h)

end

end Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison.SmoothHomotopy
