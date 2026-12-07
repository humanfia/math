-- Adapted from o003/x0014, 4571082, Submission/Obl/Disk__nontrivialFundamentalGroup/HomotopyCollar.lean.
import Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison.AmbientFrames

/-! # A common strict collar for the corrected homotopy -/

namespace Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison.HomotopyCollar

open Set Filter Topology Function
open Submission.Lib Submission.Lib.TetrahedronIntegral
open Submission.Obl.Disk__smoothFramedLoopRepresentative
open Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison.RelativeApproximation
open Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison.HomotopyData
open Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison.AmbientFrames
open scoped ContDiff unitInterval

noncomputable section

theorem reference_outside {d : E → E} {r : ℝ} (h : ∀ x, r < ‖x‖ → d x = 0) (s : ℝ) {x : E}
    (hx : r < ‖x‖) : reference d s x = ContinuousLinearMap.id ℝ E := by
  have he : d =ᶠ[𝓝 x] fun _ ↦ 0 := ((isOpen_lt continuous_const continuous_norm).eventually_mem hx).mono h
  rw [reference,he.fderiv_eq,(hasFDerivAt_const (𝕜 := ℝ) (0:E) x).fderiv,smul_zero (A := MatrixSpace) s,add_zero]

def OnCollar (l : SmoothLoop) (r : ℝ) := ∀ b ∈ square, ∀ x, r < ‖x‖ →
  l.motion (b.2,x) = x ∧ l.frame (b,x) = ContinuousLinearMap.id ℝ E

theorem rawDisp_zero {l : SmoothLoop} {r : ℝ} (h : OnCollar l r) {t : ℝ} (ht : t ∈ Icc 0 1)
    {x : E} (hx : r < ‖x‖) : rawDisp l (t,x) = 0 := sub_eq_zero.mpr (h (0,t) ⟨by simp,ht⟩ x hx).1

theorem rawResidual_zero {l : SmoothLoop} {r : ℝ} (h : OnCollar l r) {b : Base} (hb : b ∈ square)
    {x : E} (hx : r < ‖x‖) : rawResidual l (b,x) = 0 := by
  unfold rawResidual
  rw [(h b hb x hx).2,reference_outside (fun y hy ↦ rawDisp_zero h hb.2 (x := y) hy) b.1 hx,sub_self]

variable {p q : SmoothLoop} {P : p.path.Homotopy q.path}

theorem common (A : Approximation P) : ∃ c < (1:ℝ), ∀ a b, b ∈ square → ∀ x, c < ‖x‖ →
    motionD p q A.g ((a,b.2),x) = 0 ∧ frame p q A.g A.f (a,b,x) = ContinuousLinearMap.id ℝ E := by
  obtain ⟨cp,hcp,hp⟩ := p.collar
  obtain ⟨cq,hcq,hq⟩ := q.collar
  obtain ⟨cg,hcg,hg⟩ := A.g_support
  obtain ⟨cf,hcf,hf⟩ := A.f_support
  let c := max (max cp cq) (max cg cf)
  have hp' : cp ≤ c := (le_max_left cp cq).trans (le_max_left ..)
  have hq' : cq ≤ c := (le_max_right cp cq).trans (le_max_left ..)
  have hg' : cg ≤ c := (le_max_left cg cf).trans (le_max_right ..)
  have hf' : cf ≤ c := (le_max_right cg cf).trans (le_max_right ..)
  have hm (a : ℝ) {t : ℝ} (ht : t ∈ Icc 0 1) (x : E) (hx : c < ‖x‖) :
      motionD p q A.g ((a,t),x) = 0 := by
    simp only [motionD,hg _ x (hg'.trans_lt hx),rawDisp_zero hp ht (hp'.trans_lt hx),
      rawDisp_zero hq ht (hq'.trans_lt hx),correct,sub_self,smul_zero,add_zero]
  refine ⟨c,max_lt (max_lt hcp hcq) (max_lt hcg hcf),?_⟩
  intro a b hb x hx
  refine ⟨hm a hb.2 x hx,?_⟩
  change reference _ b.1 x + frameR p q A.f (a,b,x) = _
  rw [reference_outside (hm a hb.2) b.1 hx]
  simp only [frameR,hf _ _ x (hf'.trans_lt hx),rawResidual_zero hp hb (hp'.trans_lt hx),
    rawResidual_zero hq hb (hq'.trans_lt hx),correct,sub_self,smul_zero (A := MatrixSpace),add_zero]

end

end Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison.HomotopyCollar
