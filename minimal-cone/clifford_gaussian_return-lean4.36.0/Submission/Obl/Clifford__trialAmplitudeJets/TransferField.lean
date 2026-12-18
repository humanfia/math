import Submission.Obl.Clifford__trialAmplitudeJets.TransferMatrix
import Submission.Lib.CliffordBernsteinFit

/-! # Complex representatives of the physical derivatives

Differentiate the amplitude after pulling it back to the band, and apply
the inverse differential Y to the direction. Repeat with the resulting
scalar field for a fixed physical direction to get the Hessian. -/

open Set Metric
open scoped ContDiff Topology
open Submission.Lib.CliffordEllipse.Ellipse (Space Plane emb)
open Submission.Lib.CliffordHessianBoxes (Kc)
open Submission.Lib.CliffordBernsteinFit (Data)
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__trialAmplitudeJets.Transfer

def B (P : Space → ℂ) (z : Space) := root z.1 * P z
def B₁ (P : Space → ℂ) (z v : Space) :=
  root z.1 * fderiv ℂ P z v + root₁ z.1 * v.1 * P z
def B₂ (P : Space → ℂ) (z u v : Space) :=
  root z.1 * fderiv ℂ (fderiv ℂ P) z u v +
  root₁ z.1 * u.1 * fderiv ℂ P z v + root₁ z.1 * v.1 * fderiv ℂ P z u +
  root₂ z.1 * u.1 * v.1 * P z

def A₁ (P : Space → ℂ) (v z : Space) := B₁ P z (Y z v)
def A₂ (P : Space → ℂ) (u v z : Space) := fderiv ℂ (A₁ P v) z (Y z u)
def T₂ (P : Space → ℂ) (u v z : Space) :=
  u.2 * A₁ P v z + v.2 * A₁ P u z + z.2 / Kc z.1 * A₂ P u v z

variable {P : Space → ℂ} {z : Space} (d : Data P) (h : Regular z.1)

theorem Regular.smooth_root₁ {s : ℂ} (hs : Regular s) : ContDiffAt ℂ ∞ root₁ s :=
  (hs.smooth_K₁.mul (contDiffAt_const.div hs.smooth_root hs.root_ne)).div_const 2

include d h

theorem smooth_B : ContDiffAt ℂ ∞ (B P) z :=
  (h.smooth_root.comp z contDiffAt_fst).mul d.smooth.contDiffAt

theorem smooth_A₁ (v : Space) : ContDiffAt ℂ ∞ (A₁ P v) z := by
  have hy := smooth_Y h v
  have hd : ContDiff ℂ ∞ (fderiv ℂ P) := d.smooth.fderiv_right (by simp)
  exact ((h.smooth_root.comp z contDiffAt_fst).mul (hd.contDiffAt.clm_apply hy)).add
    (((h.smooth_root₁.comp z contDiffAt_fst).mul (contDiffAt_fst.comp z hy)).mul d.smooth.contDiffAt)

theorem smooth_A₂ (u v : Space) : ContDiffAt ℂ ∞ (A₂ P u v) z := by
  exact ((smooth_A₁ d h v).fderiv_right (by simp)).clm_apply (smooth_Y h u)

theorem smooth_T₂ (u v : Space) : ContDiffAt ℂ ∞ (T₂ P u v) z :=
  ((contDiffAt_const.mul (smooth_A₁ d h v)).add
   (contDiffAt_const.mul (smooth_A₁ d h u))).add
    ((contDiffAt_snd.div (h.smooth_K.comp z contDiffAt_fst) h.ne).mul (smooth_A₂ d h u v))

theorem B_deriv (v : Space) : fderiv ℂ (B P) z v = B₁ P z v := by
  have hr := h.root_deriv.comp_hasFDerivAt (f := fun q : Space => q.1) z
    (ContinuousLinearMap.fst ℂ ℂ ℂ).hasFDerivAt
  have hp := (d.smooth.differentiable (by simp) z).hasFDerivAt
  unfold B
  erw [(hr.fun_mul hp).fderiv]
  change root z.1 * fderiv ℂ P z v + P z * (root₁ z.1 * v.1) = _
  unfold B₁
  ring

omit h d in
theorem fst_path {q : ℂ → Space} {u : Space} (hq : HasDerivAt q u 0) :
    HasDerivAt (fun t => (q t).1) u.1 0 :=
  (ContinuousLinearMap.fst ℂ ℂ ℂ).hasFDerivAt.comp_hasDerivAt 0 hq

omit h in
theorem B₁_path {q y : ℂ → Space} {u w : Space} (hx : Regular (q 0).1)
    (hq : HasDerivAt q u 0) (hy : HasDerivAt y w 0) : HasDerivAt (fun t => B₁ P (q t) (y t))
      (B₂ P (q 0) u (y 0) + B₁ P (q 0) w) 0 := by
  have hf := fst_path hq
  have hy₁ := fst_path hy
  have hr := hx.root_deriv.comp (h := fun t => (q t).1) 0 hf
  have hr₁ := hx.root₁_deriv.comp (h := fun t => (q t).1) 0 hf
  have hp := (d.smooth.differentiable (by simp) (q 0)).hasFDerivAt.comp_hasDerivAt 0 hq
  have hd : ContDiff ℂ ∞ (fderiv ℂ P) := d.smooth.fderiv_right (by simp)
  have hp₁ := (hd.differentiable (by simp) (q 0)).hasFDerivAt.comp_hasDerivAt 0 hq
  have hw := (hr.fun_mul (hp₁.clm_apply hy)).fun_add ((hr₁.fun_mul hy₁).fun_mul hp)
  refine hw.congr_deriv ?_
  simp only [Function.comp_apply,B₁,B₂]
  ring

theorem A₁_deriv (u v : Space) :
    fderiv ℂ (A₁ P v) z u = B₂ P z u (Y z v) + B₁ P z (Y₁ z u v) := by
  let q : ℂ → Space := fun t => z + t • u
  have hq : HasDerivAt q u 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℂ)).smul_const u).const_add z
  have he : q 0 = z := by simp [q]
  have hx : Regular (q 0).1 := by rw [he]; exact h
  have hw := B₁_path d hx hq (Y_path hx hq v)
  rw [he] at hw
  exact HasDerivAt.unique
    (((smooth_A₁ d h v).differentiableAt (by simp)).hasFDerivAt.hasLineDerivAt u) hw

theorem A₂_eq (u v : Space) : A₂ P u v z =
    B₂ P z (Y z u) (Y z v) + B₁ P z (Y₁ z (Y z u) v) :=
  A₁_deriv d h (Y z u) v

end Submission.Obl.Clifford__trialAmplitudeJets.Transfer
