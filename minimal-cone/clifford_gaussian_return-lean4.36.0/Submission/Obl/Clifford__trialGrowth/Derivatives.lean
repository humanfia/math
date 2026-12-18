import Submission.Obl.Clifford__trialGrowth.Compute
import Submission.Lib.CliffordAngularCenter

/-! # The jet of the rational reference -/
open Set Submission.Lib.CliffordAngular.Angular
open Submission.Lib.CliffordAngular.Spectral (cheb cheb_smooth)
open scoped ContDiff
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__trialGrowth.Series
open Compute Tensor

theorem rows_smooth (i k : ℕ) (L : Rows) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ => rest k (L.map (fun l => scalar i l p.1)) p.2) := by
  induction L generalizing k with
  | nil => exact contDiff_const
  | cons a L ih =>
    have ha : ContDiff ℝ ∞ (scalar i a) := smooth _
    have hh : ContDiff ℝ ∞ (fun p : ℝ × ℝ => 2*p.2-1) := by fun_prop
    exact ((contDiff_const.mul ((cheb_smooth _).comp hh)).mul
      (ha.comp contDiff_fst)).add (ih _)

theorem rows_rad (i k : ℕ) (L : Rows) (s t : ℝ) :
    HasDerivAt (fun u => rest k (L.map (fun l => scalar i l u)) t)
      (rest k (L.map (fun l => scalar (i+1) l s)) t) s := by
  induction L generalizing k with
  | nil => exact hasDerivAt_const _ _
  | cons a L ih =>
    have ha : HasDerivAt (scalar i a) (scalar (i+1) a s) s := derivative _ _
    exact (ha.const_mul _).fun_add (ih _)

def sectionAt (r : Grid) (L : Rows) (i j : ℕ) (p : ℝ × ℝ) :=
  Compute.read r L i j p.1 p.2

theorem section_smooth (r : Grid) (L : Rows) (i : ℕ) :
    ContDiff ℝ ∞ (sectionAt r L i 0) := by
  cases L with
  | nil => exact contDiff_const
  | cons a L =>
    have ha : ContDiff ℝ ∞ (scalar i a) := smooth _
    exact ((ha.comp contDiff_fst).add (rows_smooth i 0 L)).div_const _

theorem section_dr (r : Grid) (L : Rows) (i : ℕ) :
    dr (sectionAt r L i 0) = sectionAt r L (i+1) 0 := by
  funext ⟨s,t⟩
  have hd :=
    (((section_smooth r L i).differentiable (by simp)) (s,t)).hasFDerivAt.comp_hasDerivAt s
      (show HasDerivAt (fun u : ℝ => (u,t)) (1,0) s from
        (hasDerivAt_id' s).prodMk (hasDerivAt_const s t))
  apply hd.unique
  cases L with
  | nil =>
    change HasDerivAt (fun _ : ℝ => (0+0:ℝ)/r.unit) ((0+0:ℝ)/r.unit) s
    simp
    exact hasDerivAt_const _ _
  | cons a L =>
    have ha : HasDerivAt (scalar i a) (scalar (i+1) a s) s := derivative _ _
    exact (ha.fun_add (rows_rad i 0 L s t)).div_const _

theorem section_dt (r : Grid) (L : Rows) (i j : ℕ) (h : ContDiff ℝ ∞ (sectionAt r L i j)) :
    dt (sectionAt r L i j) = sectionAt r L i (j+1) := by
  funext ⟨s,t⟩
  exact (Submission.Lib.CliffordAngularCenter.axis_dt h s t).unique ((derivative (repeatDiff j (L.map (fun l => scalar i l s))) t).div_const (r.unit:ℝ))

theorem jet_read (r : Grid) (L : Rows) (s t : ℝ) :
    jet (sectionAt r L 0 0) (s,t) =
      ⟨Compute.read r L 0 0 s t, Compute.read r L 1 0 s t, Compute.read r L 0 1 s t,
       Compute.read r L 2 0 s t, 2*Compute.read r L 1 1 s t, Compute.read r L 0 2 s t⟩ := by
  have hu := section_smooth r L 0
  have hv := section_dt r L 0 0 hu
  have hw := dt_smooth hu
  rw [hv] at hw
  rw [jet,← Submission.Lib.CliffordAngularCenter.mixed hu,section_dr,section_dr,
    section_dt _ _ 1 0 (section_smooth _ _ _),hv,section_dt _ _ 0 1 hw,two_mul (Compute.read r L 1 1 s t)]
  rfl

end Submission.Obl.Clifford__trialGrowth.Series
