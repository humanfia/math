-- Adapted from o003/x0014, 56d732a, Submission/Obl/Disk__nontrivialFundamentalGroup/FramedSquare.lean.
import Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison.HomotopyCollar

/-! # The corrected based square of framed diffeomorphisms -/

namespace Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison.FramedSquare

open Set Function Filter Topology
open Submission.Lib Submission.Lib.TetrahedronIntegral
open Submission.Obl.Disk__smoothFramedLoopRepresentative
open Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison.RelativeApproximation
open Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison.HomotopyData
open Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison.AmbientFrames
open scoped ContDiff unitInterval Distributions

noncomputable section

variable {p q : SmoothLoop} (P : p.path.Homotopy q.path) (A : Approximation P)

theorem cont_correct {X V : Type*} [TopologicalSpace X] [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] {a : X → ℝ} {g p g₀ q g₁ : X → V}
    (ha : Continuous a) (hg : Continuous g) (hp : Continuous p) (hg₀ : Continuous g₀) (hq : Continuous q) (hg₁ : Continuous g₁) :
    Continuous (fun z ↦ correct (a z) (g z) (p z) (g₀ z) (q z) (g₁ z)) :=
  (hg.add ((continuous_const.sub ha).smul (hp.sub hg₀))).add (ha.smul (hq.sub hg₁))

theorem cont_d : Continuous (adjustedD P A.g) :=
  cont_correct continuous_fst.subtype_val (A.cont_g.comp continuous_timesPoint)
    ((cont_disp P).comp (continuous_const.prodMk continuous_snd))
    (A.cont_g.comp (continuous_const.prodMk continuous_snd.subtype_val))
    ((cont_disp P).comp (continuous_const.prodMk continuous_snd))
    (A.cont_g.comp (continuous_const.prodMk continuous_snd.subtype_val))

theorem cont_r : Continuous (adjustedR P A.f) :=
  cont_correct continuous_fst.subtype_val (A.smooth_f.continuous.comp continuous_framePoint)
    ((cont_resid P).comp (continuous_const.prodMk continuous_snd))
    (A.smooth_f.continuous.comp (continuous_const.prodMk (continuous_chartPoint.comp continuous_snd)))
    ((cont_resid P).comp (continuous_const.prodMk continuous_snd))
    (A.smooth_f.continuous.comp (continuous_const.prodMk (continuous_chartPoint.comp continuous_snd)))

theorem r_zero {z : Parameters} (h : ∀ a, resid P (a,z) = 0) (a : I) : adjustedR P A.f (a,z) = 0 := by
  have hz (b : I) : A.f (b,chartPoint z) = 0 := A.f_zero (b,z) (h b)
  change correct (a:ℝ) (A.f (a,chartPoint z)) (resid P (0,z)) (A.f ((0:I),chartPoint z))
    (resid P (1,z)) (A.f ((1:I),chartPoint z)) = 0
  rw [hz,h 0,hz,h 1,hz]
  simp only [correct,sub_zero,smul_zero (A := MatrixSpace),add_zero]

theorem d_zero {t : I} (h : ∀ a, disp P (a,t) = 0) (a : I) : adjustedD P A.g (a,t) = 0 := by
  have hz (b : I) : A.g (b,t) = 0 := A.g_zero (b,t) (h b)
  change correct (a:ℝ) (A.g (a,t)) (disp P (0,t)) (A.g ((0:I),t)) (disp P (1,t)) (A.g ((1:I),t)) = 0
  rw [hz,h 0,hz,h 1,hz]
  simp only [correct,sub_zero,smul_zero,add_zero]

def compactSquare : C(Times,FramedDisk.Space 4) :=
  framedFamily ⟨adjustedD P A.g,cont_d P A⟩
    ⟨fun z : Times × FrameDomain ↦ adjustedR P A.f (z.1.1,z.1.2,z.2),
      (cont_r P A).comp (continuous_fst.fst.prodMk (continuous_fst.snd.prodMk continuous_snd))⟩
    A.diffeo (by
      obtain ⟨r,hr,h⟩ := Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison.HomotopyCollar.common A
      intro b
      refine ⟨r,hr,fun x hx ↦ ?_⟩
      have he := (h b.1 (0,b.2) ⟨by simp,b.2.property⟩ x hx).1
      exact (motionD_eq P A.g b x).symm.trans he)
    (fun z ↦ A.invertible (z.1.1,z.1.2,z.2))
    (fun b x ↦ r_zero P A (z := (b.2,0,x)) (fun a ↦ residual_bottom (P.eval a) b.2 x) b.1)
    (fun b x ↦ r_zero P A (z := (b.2,1,x)) (fun a ↦ residual_top (P.eval a) b.2 x) b.1)
    (fun b s x hx ↦ r_zero P A (z := (b.2,s,x)) (fun a ↦ residual_boundary (P.eval a) _ hx) b.1)

theorem coordinates_determine {x y : FramedDisk.Space 4} (hd : x.val.1.val.val = y.val.1.val.val)
    (hf : ∀ z : FrameDomain, (x.val.2 z).val = (y.val.2 z).val) : x = y :=
  Subtype.ext (Prod.ext (Subtype.ext (Subtype.ext hd)) (ContinuousMap.ext fun z ↦ Subtype.ext (hf z)))

theorem equals_given {b : Times} (hd : adjustedD P A.g b = disp P b)
    (hr : ∀ z : FrameDomain, adjustedR P A.f (b.1,b.2,z) = resid P (b.1,b.2,z)) :
    compactSquare P A b = P b := by
  apply coordinates_determine hd
  intro z
  change referenceFrame (adjustedD P A.g b) z.1 z.2 + adjustedR P A.f (b.1,b.2,z) = _
  rw [hd,hr]
  exact add_sub_cancel _ _

theorem first (t : I) : compactSquare P A (0,t) = p.path t := by
  refine (equals_given P A (b := (0,t)) (correct_zero ..) (fun _ ↦ correct_zero ..)).trans ?_
  exact congrArg (fun l : FramedLoop ↦ l t) P.eval_zero

theorem last (t : I) : compactSquare P A (1,t) = q.path t := by
  refine (equals_given P A (b := (1,t)) (correct_one ..) (fun _ ↦ correct_one ..)).trans ?_
  exact congrArg (fun l : FramedLoop ↦ l t) P.eval_one

theorem based {t : I} (h : ∀ a, P (a,t) = FramedDisk.basepoint 4) (a : I) :
    compactSquare P A (a,t) = FramedDisk.basepoint 4 := by
  have hd (b : I) : disp P (b,t) = 0 := displacement_at_base (P.eval b) (h b)
  have hr (b : I) (z : FrameDomain) : resid P (b,t,z) = 0 := residual_at_base (P.eval b) (h b) z
  refine (equals_given P A ((d_zero P A hd a).trans (hd a).symm) ?_).trans (h a)
  exact fun z ↦ (r_zero P A (z := (t,z)) (fun b ↦ hr b z) a).trans (hr a z).symm

end

end Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison.FramedSquare
