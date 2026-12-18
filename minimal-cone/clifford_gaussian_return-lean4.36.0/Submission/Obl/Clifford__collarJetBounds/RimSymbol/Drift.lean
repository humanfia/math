import Submission.Obl.Clifford__collarJetBounds.RimSymbol.Representation
import Submission.Lib.CliffordStationary.Covariance

/-! # The lower-order term and the inward drift -/

open CliffordGaussianReturn Submission.Lib.CliffordProfile Submission.Lib.CliffordGauge
open Submission.Lib.CliffordRim Submission.Lib.CliffordSamples
open Submission.Lib.CliffordElliptic
open Submission.Lib.CliffordJacobi (dir dir_dir timeDir space regular_near)
open Submission.Lib.CliffordRimJets (component)
open Submission.Obl.Clifford__interiorJetBounds.ChartEqn
open Filter Set
open scoped Topology ContDiff
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__collarJetBounds.RimSymbol
open Submission.Lib
variable {H w : Profile} {b : Move} {δ l t : ℝ} {p o : Point} {z : Args}
  {D : Dual Point} {F : Point →L[ℝ] Point} {c : Point}

open Submission.Lib.CliffordStationary (spatial equation_spatial)

def sdir := ContinuousLinearMap.snd ℝ X ℝ

theorem affine_height {q : Point} {r : ℝ} {U : Profile} (hh : ContDiffAt ℝ ∞ H q)
    (he : U =ᶠ[𝓝 q] fun y => H y + r * (y.2 - p.2)) :
    equation 0 U q = equation 0 H q + 2 * dot (gx H q) (gx H q) * r := by
  have hd : fderiv ℝ U =ᶠ[𝓝 q] fun y => fderiv ℝ H y + r • sdir := by
    filter_upwards [he.fderiv (𝕜 := ℝ),near_diff hh] with y hy hs
    rw [hy]
    exact (hs.hasFDerivAt.add ((sdir.hasFDerivAt.sub_const p.2).const_mul r)).fderiv
  have hg : gx U =ᶠ[𝓝 q] gx H := by
    filter_upwards [hd] with y hy
    funext i
    delta gx
    rw [hy]
    change fderiv ℝ H y (axis i,0) + r * 0 = _
    rw [mul_zero,add_zero]
  have hs : ds U q = ds H q + r := by
    delta ds
    rw [hd.eq_of_nhds]
    change fderiv ℝ H q (0,1) + r * 1 = _
    rw [mul_one]
  rw [equation_spatial,equation_spatial,hs]
  delta CliffordJacobi.Q spatial
  rw [hg.eq_of_nhds,hg.fderiv_eq]
  ring

def ztime (p : Point) (t r : ℝ) : Args := (p,0,t,0,r • sdir)

theorem low_time (h : Patch H b p 0) (t r : ℝ) :
    (law H b).lower (ztime p t r) =
      equation 0 H (b (p,0)) + 2 * dot (gx H (b (p,0))) (gx H (b (p,0))) * r := by
  let w : Profile := fun y => r * (y.2-p.2)
  have hz : w p = 0 := by simp [w]
  have hv : ContDiffAt ℝ ∞ w p := by unfold w; fun_prop
  have hd : fderiv ℝ w = fun _ => r • sdir := funext fun _ =>
    ((sdir.hasFDerivAt.sub_const p.2).const_mul r).fderiv
  have hdd : dd w p = 0 := by
    delta dd
    rw [hd]
    exact fderiv_const_apply ..
  have hw : Patch H b p (w p) := by rwa [hz]
  have he : arg p 0 t w = ztime p t r := by
    delta arg ztime oneJet
    rw [hd,hz]
  have hl := (law_eval (l := 0) (t := t) (b := b) (H := H) (w := w) hw hv).symm.trans
    (law_pulled hw hv 0 t)
  rw [hdd,map_zero,zero_add,he] at hl
  change low H b (ztime p t r) = _
  rw [hl]
  delta pulled CliffordGauge.residual
  have ht : (fun s => w (b (p,s))) =ᶠ[𝓝 (H p)] fun _ => (0:ℝ) := by
    have hc : ContinuousAt (fun s : ℝ => (p,s)) (H p) := by fun_prop
    filter_upwards [hc.eventually h.along_ht] with s hs
    change (b (p,s)).2 = p.2 at hs
    simp [w,hs]
  have hh : H + (fun y => w (b (y,H p))) =ᶠ[𝓝 (b (p,-0))]
      (fun y => H y + r * (y.2 - p.2)) := by
    have hc : ContinuousAt (fun y : Point => (y,H p)) (b (p,-0)) := by fun_prop
    filter_upwards [hc.eventually h.back_ht] with y hy
    change (b (y,H p)).2 = y.2 at hy
    change H y + r * ((b (y,H p)).2 - p.2) = _
    rw [hy]
  rw [hz,affine_height h.at_end hh,ht.deriv.deriv_eq,neg_zero]
  simp

theorem low_zero (he : Solves 0 H) (h : Patch H b p 0) (hp : 0 ≤ p.2) (t : ℝ) :
    (law H b).lower (p,0,t,0) = 0 := by
  have hq : b (p,-0) = b (p,0) := by rw [neg_zero]
  have hz := he (b (p,-0)) (hp.trans (ge_of_eq h.height)) h.end_ne
    (h.level.trans (neg_zero : -(0:ℝ) = 0))
  rw [hq] at hz
  simpa only [ztime,hz,zero_smul,mul_zero,add_zero] using! low_time h t 0

theorem inward (hh : Admissible H) (h : Patch H b o 0) (hz : H o = 0)
    (ho : 0 ≤ o.2) (t : ℝ) :
    0 < deriv (fun r : ℝ => (law H b).lower (o,0,t,0,r • sdir)) 0 := by
  have hb := h.start
  rw [hz] at hb
  have he : (fun r : ℝ => (law H b).lower (o,0,t,0,r • sdir)) =
      fun r => equation 0 H o + 2 * dot (gx H o) (gx H o) * r :=
    funext fun r => by simpa only [hb,ztime] using low_time h t r
  have hd := ((hasDerivAt_id' (0:ℝ)).const_mul
    (2 * dot (gx H o) (gx H o))).const_add (equation 0 H o)
  rw [he,hd.deriv,mul_one]
  exact mul_pos (by norm_num) (hh.regular o ho h.base_ne hz)

end Submission.Obl.Clifford__collarJetBounds.RimSymbol
