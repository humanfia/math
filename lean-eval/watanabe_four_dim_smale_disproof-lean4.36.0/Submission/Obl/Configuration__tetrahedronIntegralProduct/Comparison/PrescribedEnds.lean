-- Adapted from o003/x0014, 3944e92, Submission/Obl/Disk__nontrivialFundamentalGroup/PrescribedEnds.lean.
import Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison.CylinderExchange

/-!
# Prescribing the two end propagators of a smooth family

Both transported corrections have homogeneous collision, exterior and seam
values. Reversing time in the second correction allows the two end traces to
be prescribed independently over the original smooth family.
-/

namespace Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison.PrescribedEnds

open Set
open Submission.Lib Submission.Lib.TetrahedronIntegral
open Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison
open Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison.CylinderExchange
open Submission.Obl.Configuration__existsClutchingPropagator (pull_add closed_pull)
open scoped ContDiff

noncomputable section

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem pull_sum (f : X → Y) (a b : ThreeForm Y) : pull f (a+b) = pull f a + pull f b :=
  funext fun x ↦ pull_add f a b x

theorem pairForm_sum (a b : ThreeForm Polars) : ClutchingCylinder.pairForm (a+b) =
    ClutchingCylinder.pairForm a + ClutchingCylinder.pairForm b := pull_sum coordinates a b

def backwards (t : ℝ) := 1-t
theorem smooth_backwards : ContDiff ℝ ∞ backwards := contDiff_const.sub contDiff_id

def correction {p : SmoothLoop} (u v : Propagator p) (h : ℝ → ℝ) := sym (timed u v h)

theorem correction_reg {p : SmoothLoop} (u v : Propagator p) {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h)
    {w : Polars} (hw : CanonicalPolar.Valid w.2) :
    ContDiffAt ℝ ∞ (correction u v h) w ∧ extDeriv (correction u v h) w = 0 :=
  sym_regular _ (fun _ hw ↦ timed_regular u v hh hw) hw

theorem correction_pair_reg {p : SmoothLoop} (u v : Propagator p) {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h)
    {z : Pairs} (hq : z.2.1 ∈ square) (hd : z.2.2.1 ≠ z.2.2.2) :
    ContDiffAt ℝ ∞ (ClutchingCylinder.pairForm (correction u v h)) z ∧
      extDeriv (ClutchingCylinder.pairForm (correction u v h)) z = 0 := by
  have hr := correction_reg u v hh (w := coordinates z) (coords_valid hq hd)
  exact ⟨AngularPullback.contDiffAt_pull (smooth_coords hd) hr.1,closed_pull (smooth_coords hd) hr.1 hr.2⟩

variable {p q : SmoothLoop} {H : ClutchingCylinder.SmoothFamily p q} {u₀ : Propagator p} {v₀ : Propagator q}

private theorem extension_pair_smooth (W : ClutchingCylinder.Extension H u₀ v₀)
    {z : Pairs} (ht : z.1 ∈ Icc 0 1) (hq : z.2.1 ∈ square) (hd : z.2.2.1 ≠ z.2.2.2) :
    ContDiffAt ℝ ∞ (ClutchingCylinder.pairForm W.form) z :=
  AngularPullback.contDiffAt_pull (smooth_coords hd) (W.smooth z.1 ht (coordinates z).2 hq (norm_nonneg _)
    (NormedSpace.norm_normalize (sub_ne_zero.mpr hd.symm)))

private theorem side_correct (W : ClutchingCylinder.Extension H u₀ v₀)
    (u : Propagator p) (v : Propagator q) (i : Fin 4) {g : ℝ × ℝ × E → E}
    (hw : ClutchingCylinder.SideTrace W.form (ExteriorModel.sideCurve i) g) :
    ClutchingCylinder.SideTrace (W.form + correction u u₀ id + correction v v₀ backwards)
      (ExteriorModel.sideCurve i) g := by
  intro z ha ht hd
  change pull (sideMap i) (ClutchingCylinder.pairForm _) z = _
  simp only [pairForm_sum,pull_sum,Pi.add_apply]
  rw [show pull (sideMap i) (ClutchingCylinder.pairForm (correction u u₀ id)) z = 0 from
      sym_side u u₀ contDiff_id i ht hd,
    show pull (sideMap i) (ClutchingCylinder.pairForm (correction v v₀ backwards)) z = 0 from
      sym_side v v₀ smooth_backwards i ht hd,add_zero,add_zero]
  exact hw z ha ht hd

/-- Any extension over the given family can be corrected to have any chosen
initial and final propagator on those two loops. -/
def replaceEnds (W : ClutchingCylinder.Extension H u₀ v₀)
    (u : Propagator p) (v : Propagator q) : ClutchingCylinder.Extension H u v where
  form := W.form + correction u u₀ id + correction v v₀ backwards
  smooth := by
    intro a ha z hq hr hu
    have hn : z.2.2.2 ≠ 0 := norm_ne_zero_iff.mp (hu ▸ one_ne_zero)
    have hz : CanonicalPolar.Valid z := ⟨hq,hr,hn⟩
    exact ((W.smooth _ ha z hq hr hu).add (correction_reg u u₀ contDiff_id (w := (a,z)) hz).1).add
      (correction_reg v v₀ smooth_backwards hz).1
  closed := by
    intro z ht hq hd
    obtain ⟨ha,ha'⟩ := correction_pair_reg u u₀ contDiff_id (z := z) hq hd
    obtain ⟨hb,hb'⟩ := correction_pair_reg v v₀ smooth_backwards (z := z) hq hd
    have hw := extension_pair_smooth W ht hq hd
    have hwa : DifferentiableAt ℝ (ClutchingCylinder.pairForm W.form +
        ClutchingCylinder.pairForm (correction u u₀ id)) z := (hw.add ha).differentiableAt (by simp)
    rw [pairForm_sum,pairForm_sum,extDeriv_add hwa (hb.differentiableAt (by simp)),
      extDeriv_add (hw.differentiableAt (by simp)) (ha.differentiableAt (by simp)),ha',hb',W.closed z ht hq hd,add_zero,add_zero]
  symmetric := by
    intro z ht hq hd
    change pull exchangePair (ClutchingCylinder.pairForm _) z = _
    simp only [pairForm_sum,pull_sum,Pi.add_apply]
    rw [show pull exchangePair (ClutchingCylinder.pairForm W.form) z = _ from W.symmetric z ht hq hd,
      show pull exchangePair (ClutchingCylinder.pairForm (correction u u₀ id)) z = _ from pair_sym_exchange _ hd,
      show pull exchangePair (ClutchingCylinder.pairForm (correction v v₀ backwards)) z = _ from pair_sym_exchange _ hd]
    rfl
  collision := by
    intro z ht hq hu
    change pull collisionMap _ z = _
    simp only [pull_sum,Pi.add_apply]
    rw [show pull collisionMap (correction u u₀ id) z = 0 from sym_collision u u₀ contDiff_id hq hu,
      show pull collisionMap (correction v v₀ backwards) z = 0 from sym_collision v v₀ smooth_backwards hq hu,
      add_zero,add_zero]
    exact W.collision z ht hq hu
  exterior := by
    obtain ⟨R,hR,he⟩ := W.exterior
    let U := max R (max (EndTransport.radiusBound u u₀) (EndTransport.radiusBound v v₀))
    refine ⟨U,lt_of_lt_of_le hR (le_max_left ..),?_⟩
    intro z ht hq hd hU
    have ha := (le_max_left (EndTransport.radiusBound u u₀) (EndTransport.radiusBound v v₀)).trans (le_max_right R _)
    have hb := (le_max_right (EndTransport.radiusBound u u₀) (EndTransport.radiusBound v v₀)).trans (le_max_right R _)
    simp only [pairForm_sum,Pi.add_apply]
    rw [show ClutchingCylinder.pairForm (correction u u₀ id) z = 0 from sym_pair_far u u₀ id hq hd (ha.trans_lt hU),
      show ClutchingCylinder.pairForm (correction v v₀ backwards) z = 0 from sym_pair_far v v₀ backwards hq hd (hb.trans_lt hU),
      add_zero,add_zero]
    exact he z ht hq hd ((le_max_left ..).trans_lt hU)
  bottom := side_correct W u v 0 W.bottom
  top := side_correct W u v 1 W.top
  left := side_correct W u v 2 W.left
  right := side_correct W u v 3 W.right
  start := by
    intro z hq hd
    simp only [pairForm_sum,pull_sum,Pi.add_apply]
    rw [W.start z hq hd,endValue_eq 0 _ hd,endValue_eq 0 _ hd,
      show endValue 0 (correction u u₀ id) z = _ from sym_start_value u u₀ contDiff_id (b := 0) rfl hq hd,
      show endValue 0 (correction v v₀ backwards) z = _ from sym_finish_value v v₀ (b := 0) (by simp [backwards]) hd]
    abel
  finish := by
    intro z hq hd
    simp only [pairForm_sum,pull_sum,Pi.add_apply]
    rw [W.finish z hq hd,endValue_eq 1 _ hd,endValue_eq 1 _ hd,
      show endValue 1 (correction u u₀ id) z = _ from sym_finish_value u u₀ (b := 1) rfl hd,
      show endValue 1 (correction v v₀ backwards) z = _ from sym_start_value v v₀ smooth_backwards (b := 1) (by simp [backwards]) hq hd]
    abel

end

end Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison.PrescribedEnds
