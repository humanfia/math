-- Adapted from this LOT tree, o014 (x0096, x0043), f1bea47, Submission/Obl/Piccirillo__vertexMovesOfTopEquivalence/FramedKnotMotion.lean.
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.FramedShell
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.SmoothShellMotion
import Submission.Lib.KnotMotion

/-! Realization of the primitive-longitude motion as a smooth family of knots
in the physical, possibly knotted, solid torus. -/

noncomputable section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression

open Set Function Metric Topology LeanEval.KnotTheory
open Submission.Lib.KnotTrace (IsZeroFraming)
open Submission.Lib.MeridianModels (Tube)
open Submission.Lib.KnotMotion (SmoothMotion)
open Submission.Lib.RoundTorusWinding (signedCircle)
open scoped ContDiff

/-- A smooth knot motion for which every intermediate image lies in the prescribed set. -/
def SmoothMotionIn (U A B : Set R3) : Prop :=
  ∃ F : unitInterval → Knot,
    Continuous (fun p : unitInterval × ℝ => (F p.1).curve p.2) ∧
    Continuous (fun p : unitInterval × ℝ => deriv (F p.1).curve p.2) ∧
    range (F 0).curve = A ∧ range (F 1).curve = B ∧
    ∀ s : unitInterval, range (F s).curve ⊆ U

theorem SmoothMotionIn.smoothMotion {U A B : Set R3} (h : SmoothMotionIn U A B) :
    SmoothMotion A B := by
  obtain ⟨F, hF, dF, hA, hB, _⟩ := h
  exact ⟨F, hF, dF, hA, hB⟩

theorem SmoothMotionIn.mono {U V A B : Set R3} (h : SmoothMotionIn U A B) (sub : U ⊆ V) :
    SmoothMotionIn V A B := by
  obtain ⟨F, hF, dF, hA, hB, within⟩ := h
  exact ⟨F, hF, dF, hA, hB, fun s => (within s).trans sub⟩

private theorem periodic_strip_motion (U : Set R3) (H : ℝ × ℝ → R3)
    (smooth : ∀ (s : unitInterval) (x : ℝ), ContDiffAt ℝ ∞ H ((s:ℝ),x))
    (per : ∀ (s : unitInterval) x, H (s,x+2*Real.pi) = H (s,x))
    (inj : ∀ s : unitInterval, InjOn (fun x : ℝ => H (s,x)) (Ico 0 (2*Real.pi)))
    (regular : ∀ (s : unitInterval) (x : ℝ), deriv (fun y : ℝ => H (s,y)) x ≠ 0)
    (within : ∀ (s : unitInterval) (x : ℝ), H (s,x) ∈ U) :
    SmoothMotionIn U (range (fun x : ℝ => H (0,x))) (range (fun x : ℝ => H (1,x))) := by
  let F (s : unitInterval) : Knot :=
    ⟨fun x => H (s,x),contDiff_iff_contDiffAt.mpr (fun x => (smooth s x).comp x (contDiffAt_const.prodMk contDiffAt_id)),
      per s,inj s,regular s⟩
  let j (p : unitInterval × ℝ) : ℝ × ℝ := (p.1,p.2)
  have cj : Continuous j := (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
  have position : Continuous (fun p : unitInterval × ℝ => H (j p)) := continuous_iff_continuousAt.mpr
    (fun p => (smooth p.1 p.2).continuousAt.comp (f := j) (x := p) cj.continuousAt)
  have D : Continuous (fun p : unitInterval × ℝ => fderiv ℝ H (j p) (0,1)) := by
    apply continuous_iff_continuousAt.mpr
    intro p
    exact (((smooth p.1 p.2).continuousAt_fderiv (by simp)).comp (f := j) (x := p) cj.continuousAt).clm_apply continuousAt_const
  refine ⟨F,position,D.congr (fun p => ?_),rfl,rfl,fun s => range_subset_iff.mpr (within s)⟩
  exact (((smooth p.1 p.2).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt p.2
    ((hasDerivAt_const p.2 (p.1:ℝ)).prodMk (hasDerivAt_id p.2))).deriv.symm

/-- A smooth regular knot on a framed torus with a primitive angular
presentation moves to the central knot by a smooth family of embeddings. -/
theorem smooth_motion_in_framed_solid {J K : Knot} {t : Tube} (ht : IsZeroFraming J t)
    {a : ℝ} (ha : 0 < a) (h2 : a < 2) (k : ℤˣ) (L : C(Circle,ℝ)) (v : C(Circle,Circle))
    (hl : ContDiff ℝ ∞ (fun x : ℝ => L (Circle.exp x)))
    (hv : ContDiff ℝ ∞ (fun x : ℝ => (v (Circle.exp x):ℂ)))
    (hi : Injective (fun z => (z^(k:ℤ)*Circle.exp (L z),v z)))
    (start : ∀ x : ℝ, framedEval t (shellPosition a k L v (0,x)) = K.curve x) :
    SmoothMotionIn (framedSolid t a) (range K.curve) (range J.curve) := by
  let f := shellPosition a k L v
  let H := framedEval t ∘ f
  obtain ⟨q,inverse⟩ := framedEval_inverse ht
  have unit (s : unitInterval) (x : ℝ) : ‖(f (s,x)).1‖ = 1 := by
    rw [show f = shellPosition a k L v from rfl,shellPosition_model]
    exact Circle.norm_coe _
  have bounded (s : unitInterval) (x : ℝ) : ‖(f (s,x)).2‖ ≤ a := by
    rw [show f = shellPosition a k L v from rfl,shellPosition_model,shellMotion_radius ha.le]
    exact straightRadius_le ha.le s _
  have small (s : unitInterval) (x : ℝ) : ‖(f (s,x)).2‖ < 2 := (bounded s x).trans_lt h2
  have sf (s : unitInterval) (x : ℝ) : ContDiffAt ℝ ∞ f ((s:ℝ),x) :=
    shellPosition_smoothAt hl hv s.property.1
  have evalSmooth (s : unitInterval) (x : ℝ) := framedEval_smoothAt ht (unit s x) (small s x)
  have sH (s : unitInterval) (x : ℝ) : ContDiffAt ℝ ∞ H ((s:ℝ),x) :=
    (evalSmooth s x).comp _ (sf s x)
  have recover (s : unitInterval) (x : ℝ) : q (H (s,x)) = f (s,x) :=
    (inverse _ (unit s x) (small s x)).1
  have r0 (x : ℝ) : deriv (fun y : ℝ => f (0,y)) x ≠ 0 := by
    intro zero
    have d := ((sf 0 x).comp x (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)
    have comp := ((evalSmooth 0 x).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt x d.hasDerivAt
    have de := comp.deriv
    change deriv (fun y : ℝ => framedEval t (f (0,y))) x = _ at de
    rw [show (fun y : ℝ => framedEval t (f (0,y))) = K.curve from funext start] at de
    exact K.immersion x (de.trans ((congrArg (fderiv ℝ (framedEval t) (f (0,x))) zero).trans (map_zero _)))
  have hreg (s : unitInterval) (x : ℝ) : deriv (fun y : ℝ => H (s,y)) x ≠ 0 := by
    intro zero
    have dh := ((sH s x).comp x (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)
    have dq := ((inverse _ (unit s x) (small s x)).2.differentiableAt (by simp)).hasFDerivAt
    have de := (dq.comp_hasDerivAt x dh.hasDerivAt).deriv
    change deriv (fun y : ℝ => q (H (s,y))) x = _ at de
    rw [show (fun y : ℝ => q (H (s,y))) = (fun y : ℝ => f (s,y)) from funext (recover s)] at de
    exact shellPosition_regular ha k L v hl hv r0 s x (de.trans ((congrArg (fderiv ℝ q (H (s,x))) zero).trans (map_zero _)))
  have model (s : unitInterval) (x : ℝ) : f (s,x) =
      (((shellMotion a k L v (s,Circle.exp x)).1:ℂ),(shellMotion a k L v (s,Circle.exp x)).2) :=
    shellPosition_model a k L v s x
  have per (s : unitInterval) (x : ℝ) : H (s,x+2*Real.pi) = H (s,x) := by
    apply congrArg (framedEval t)
    rw [model,model,Circle.periodic_exp x]
  have inj (s : unitInterval) : InjOn (fun x : ℝ => H (s,x)) (Ico 0 (2*Real.pi)) := by
    intro x hx y hy h
    have e := (recover s x).symm.trans ((congrArg q h).trans (recover s y))
    rw [model,model] at e
    have u : shellMotion a k L v (s,Circle.exp x) = shellMotion a k L v (s,Circle.exp y) :=
      Prod.ext (Subtype.ext (congrArg (fun p : ℂ × ℂ => p.1) e)) (congrArg (fun p : ℂ × ℂ => p.2) e)
    exact Circle.exp_injOn_Ico (by simp) hx hy (shellMotion_injective ha k L v hi s u)
  have e0 : (fun x : ℝ => H (0,x)) = K.curve := funext start
  have e1 : range (fun x : ℝ => H (1,x)) = range J.curve := by
    rw [← framedEval_core ht]
    have val (x : ℝ) : H (1,x) = framedEval t ((signedCircle k (Circle.exp x):ℂ),0) := by
      apply congrArg (framedEval t)
      exact (model 1 x).trans (congrArg (fun p : Circle × ℂ => ((p.1:ℂ),p.2)) (shellMotion_end a k L v (Circle.exp x)))
    ext y
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨_,(val x).symm⟩
    · rintro ⟨z,rfl⟩
      obtain ⟨w,rfl⟩ := (signedCircle k).surjective z
      obtain ⟨x,rfl⟩ := Circle.exp_surjective w
      exact ⟨x,val x⟩
  simpa only [e0,e1] using periodic_strip_motion (framedSolid t a) H sH per inj hreg
    (fun s x => framedEval_mem_solid t (unit s x) (bounded s x) h2)

theorem smooth_motion_on_framed_shell {J K : Knot} {t : Tube} (ht : IsZeroFraming J t)
    {a : ℝ} (ha : 0 < a) (h2 : a < 2) (k : ℤˣ) (L : C(Circle,ℝ)) (v : C(Circle,Circle))
    (hl : ContDiff ℝ ∞ (fun x : ℝ => L (Circle.exp x)))
    (hv : ContDiff ℝ ∞ (fun x : ℝ => (v (Circle.exp x):ℂ)))
    (hi : Injective (fun z => (z^(k:ℤ)*Circle.exp (L z),v z)))
    (start : ∀ x : ℝ, framedEval t (shellPosition a k L v (0,x)) = K.curve x) :
    SmoothMotion (range K.curve) (range J.curve) :=
  (smooth_motion_in_framed_solid ht ha h2 k L v hl hv hi start).smoothMotion

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression
