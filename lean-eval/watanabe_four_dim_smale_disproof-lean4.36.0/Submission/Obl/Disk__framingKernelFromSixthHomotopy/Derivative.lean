import Submission.Lib.FramedDisk
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Tactic

namespace Submission.Obl.Disk__framingKernelFromSixthHomotopy

open Filter Topology
open scoped Manifold ContDiff
open Submission.Lib.FixedDisk
open Submission.Lib.FramedDisk

noncomputable section

variable {n : ℕ}

/-- The derivative of a collared diffeomorphism in Euclidean coordinates. -/
def derivativeFrame (g : Collared n) (x : V n) : Frame n := by
  refine ⟨fderiv ℝ (eval g.val) x, ?_⟩
  obtain ⟨e, he⟩ := g.val.property
  have h : eval g.val = e := funext fun y ↦ (he y).symm
  have hd : mfderiv 𝓘(ℝ, V n) 𝓘(ℝ, V n) e x = fderiv ℝ e x := mfderiv_eq_fderiv
  rw [h, ← hd]
  exact (e.isInvertible_mfderiv (by simp)).bijective

theorem continuous_derivativeFrame :
    Continuous (fun p : Collared n × V n ↦ derivativeFrame p.1 p.2) := by
  apply Continuous.subtype_mk
  let D := ContDiffMapSupportedIn.fderivCLM ℝ ⊤ ⊤
    (K := ball n) (E := V n) (F := V n)
  have hc : Continuous (fun p : Collared n × V n ↦ (D p.1.val.val) p.2) :=
    continuous_eval.comp ((D.continuous.comp continuous_fst.subtype_val.subtype_val).prodMk continuous_snd)
  convert continuous_const.add hc using 1
  ext1 p
  change fderiv ℝ (fun y ↦ id y + p.1.val.val y) p.2 =
    ContinuousLinearMap.id ℝ _ + (D p.1.val.val) p.2
  rw [((hasFDerivAt_id p.2).fun_add
    (p.1.val.val.contDiff.differentiable (by simp) p.2).hasFDerivAt).fderiv]
  exact congrArg (_ + ·) (congrFun
    (ContDiffMapSupportedIn.fderivCLM_apply_of_le ℝ p.1.val.val (k := ⊤) le_top) p.2).symm

theorem derivativeFrame_boundary (g : Collared n) {x : V n} (hx : ‖x‖ = 1) :
    derivativeFrame g x = standard n := by
  obtain ⟨r, hr, hg⟩ := g.property
  have h : eval g.val =ᶠ[𝓝 x] id := by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds (show r < ‖x‖ by rwa [hx])] with y hy
    simp [eval, hg y hy]
  exact Subtype.ext (h.fderiv_eq.trans (fderiv_id ..))

theorem derivativeFrame_basepoint (x : V n) :
    derivativeFrame (forget n (basepoint n)) x = standard n := by
  have h : eval (forget n (basepoint n)).val = id := funext fun y ↦ add_zero y
  apply Subtype.ext
  change fderiv ℝ (eval _) x = _
  rw [h, fderiv_id]
  rfl

end

end Submission.Obl.Disk__framingKernelFromSixthHomotopy
