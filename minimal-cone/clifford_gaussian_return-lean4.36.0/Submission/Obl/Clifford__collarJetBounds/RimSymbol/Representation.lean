import Submission.Obl.Clifford__collarJetBounds.RimSymbol.Law

/-! # Identifying the value of the law on a smooth test function -/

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

theorem principal_part {Y : Point → Point} {q : Point}
    (hh : ContDiffAt ℝ ∞ H q) (hy : ContDiffAt ℝ ∞ Y q)
    (he : Y q = p) (hw : ContDiffAt ℝ ∞ w p) (l : ℝ) :
    let g := graph H (fun _ => 1) Y (affine p (oneJet w p))
    equation l (H + (w ∘ Y)) q =
      principal l q (fderiv ℝ g q) (fderiv ℝ Y q) (dd w p) + jetOp l q g := by
  intro g
  have hg : H + (w ∘ Y) = graph H (fun _ => 1) Y w := by
    funext x
    change H x + w (Y x) = H x + 1 * w (Y x)
    rw [one_mul]
  have hc : ContDiffAt ℝ ∞ w (Y q) := by rwa [he]
  obtain ⟨hd,hb⟩ := graph_compare hh (contDiffAt_const (c := (1:ℝ))) hy he rfl hw
  rw [hg,equation_parts (graph_sm hh contDiffAt_const hy hc),hd,principal_apply]
  delta jetOp paired
  simp only [hb,mul_add,Finset.sum_add_distrib]
  unfold g
  ring

theorem curve_part {a : ℝ} {Y : ℝ → Point}
    (hy : ContDiffAt ℝ ∞ Y a) (he : Y a = p) (hw : ContDiffAt ℝ ∞ w p) :
    deriv (deriv (w ∘ Y)) a =
      fderiv ℝ w p (fderiv ℝ (fderiv ℝ Y) a 1 1) + dd w p (fderiv ℝ Y a 1) (fderiv ℝ Y a 1) := by
  subst p
  exact (dir_dir (hw.comp a hy) 1 1).trans (dd_comp hy hw 1 1)

def arg (p : Point) (l t : ℝ) (w : Profile) : Args := (p,l,t,oneJet w p)

theorem law_eval (h : At H b (arg p l t w)) (hw : ContDiffAt ℝ ∞ w p) :
    (law H b).eval l t w p = A H b (arg p l t w) (dd w p) + low H b (arg p l t w) := by
  let a := arg p l t w
  change (∑ i, ∑ j, (law H b).entry a i j * partials w [i,j] p) + low H b a = _
  apply congrArg (· + low H b a)
  rw [← contract (A H b (arg p l t w))]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    congrArg₂ (· * ·) (entries h i j) (dir_dir hw _ _)

theorem law_pulled (h : Patch H b p (w p)) (hw : ContDiffAt ℝ ∞ w p) (l t : ℝ) :
    (law H b).eval l t w p = pulled H b l t w p := by
  let a := arg p l t w
  have ha : At H b a := h
  have hh : ContDiffAt ℝ ∞ H (point b a) := h.at_end
  have he : backMap H b a (point b a) = p := h.finish
  have hs : alongMap b a (H p) = p := h.start
  rw [law_eval ha hw]
  change A H b a (dd w p) + low H b a = equation l (H + w ∘ backMap H b a) (point b a) -
    t * (equation l H (point b a) - equation 0 H (point b a)) +
    deriv (deriv (w ∘ alongMap b a)) (H p)
  rw [principal_part hh (back_smooth ha) he hw,curve_part (a := H p) (along_smooth ha) hs hw,
    equation_parts hh,equation_parts hh]
  change total l (point b a) (slope H b a) (jac H b a) (vec H b a) (dd w p) +
    (jetOp l (point b a) (G H b a) - t * (jetOp l (point b a) H - jetOp 0 (point b a) H) +
    fderiv ℝ w p (accel H b a)) =
      principal l (point b a) (slope H b a) (jac H b a) (dd w p) +
      jetOp l (point b a) (G H b a) - t * (jetOp l (point b a) H - jetOp 0 (point b a) H) +
      (fderiv ℝ w p (accel H b a) + dd w p (vec H b a) (vec H b a))
  rw [total,add_apply,quad_eq]
  ring

theorem represents (hh : Admissible H) (ho : o ≠ 0) (hz : H o = 0) (hb : Fiber H δ o b) :
    Represents (law H b) H b o := by
  filter_upwards [patch_near hh ho hz hb] with y hy l t w hw hv
  exact law_pulled (by rwa [hw]) hv l t

end Submission.Obl.Clifford__collarJetBounds.RimSymbol
