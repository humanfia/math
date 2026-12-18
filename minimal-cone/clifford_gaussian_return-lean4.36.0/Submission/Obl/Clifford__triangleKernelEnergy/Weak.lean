import Submission.Obl.Clifford__triangleKernelEnergy.Swap

/-! # Testing the linearized strip equation against smooth amplitudes

The directions need only be smooth, with no edge conditions or parity
restrictions. The two factors removed from the fluxes in Box vanish
exactly at their respective edges. -/

open Submission.Lib.CliffordAngular.Angular
open Submission.Lib.CliffordWindow
open Submission.Lib.CliffordEnergy hiding weight
open Submission.Lib.CliffordTriangle.Triangle
open MeasureTheory Set Filter
open scoped ContDiff Topology
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__triangleKernelEnergy.Euler

variable {A F V H : ℝ × ℝ → ℝ} {p : Point}

theorem linearized (ha : Data A) (hf : ContDiff ℝ ∞ F) (hv : ContDiff ℝ ∞ V)
    (hp : p ∈ strip) {y : ℝ}
    (hh : HasDerivAt (fun s => defect (bend A F s) p * variation V p) y 0) :
    dr (radialFlux (impulse posR A F V)) p + dt (angularFlux (impulse posZ A F V)) p =
      pair A F V p - y := by
  refine (flux_variation ha hf hv hp).unique
    (((first_variation ha hf hv hp).fun_sub hh).congr_of_eventuallyEq ?_)
  filter_upwards [line_pos ha hf hp] with s hs
  have hb : ContDiffAt ℝ ∞ (bend A F s) p :=
    (shape_smooth ha p.1 p.2 hp.1.1).add (contDiffAt_const.smul (var_smooth hf hp))
  exact product hp.1.2 hb hs ((var_smooth hv hp).differentiableAt (by simp))

theorem weak (ha : Data A) (hf : ContDiff ℝ ∞ F) (hv : ContDiff ℝ ∞ V)
    (hi : IntegrableOn H strip)
    (hh : ∀ p ∈ strip, HasDerivAt (fun s => defect (bend A F s) p * variation V p) (H p) 0) :
    form A F V = ∫ p in strip, H p := by
  have hl : ∀ x, 0 < mass x → ContDiffAt ℝ ∞ posR x := fun _ h => (regularity h).1
  have ht : ∀ x, 0 < mass x → ContDiffAt ℝ ∞ posZ x := fun _ h => (regularity h).2
  have hd := integrate (F := impulse posR A F V) (G := impulse posZ A F V)
    (fun p hp => (impulse_smooth ha hf hv hp (hl _ (mass_pos ha (strip_subset hp)))).of_le
      (by simp))
    (fun p hp => (impulse_smooth ha hf hv hp (ht _ (mass_pos ha (strip_subset hp)))).of_le
      (by simp))
    (impulse_cont ha hf hv hl) (impulse_cont ha hf hv ht) ((pair_int ha hf hv).sub hi)
    (fun p hp => linearized ha hf hv hp (hh p hp))
  simp only [Pi.sub_apply] at hd
  rw [integral_sub (pair_int ha hf hv) hi] at hd
  exact sub_eq_zero.mp hd

def multiplier (A : Function2) (p : Point) :=
  weight p.1 * (p.2 * (1 + shape A p ^ 2)) / (mass (base A p) * lag (base A p))

theorem defect_deriv (ha : Data A) (he : Equation 0 A) (hf : ContDiff ℝ ∞ F)
    (hp : p ∈ strip) {y : ℝ}
    (hh : HasDerivAt (fun s => op 0 p.1 p.2 (jet (bend A F s) p)) y 0) :
    HasDerivAt (fun s => defect (bend A F s) p) (multiplier A p * y) 0 := by
  let f := fun s => weight p.1 * (p.2 * (1 + (shape A p + s * variation F p)^2))
  let g := fun s => mass (line A F (s,p))
  have hfg : DifferentiableAt ℝ f 0 := by unfold f; fun_prop
  have hg : DifferentiableAt ℝ g 0 :=
    (show Differentiable ℝ mass by
      unfold mass Submission.Lib.CliffordTriangle.Cylinder.area
      fun_prop).differentiableAt.comp 0 (line_d A F p).differentiableAt
  have hg0 : 0 < g 0 := by unfold g; rw [line_zero]; exact mass_pos ha (strip_subset hp)
  have hzero : op 0 p.1 p.2 (jet (bend A F 0) p) = 0 := by
    simp only [bend,zero_smul,add_zero]
    exact he _ _ hp.1.1 hp.1.2.le (abs_le.mpr ⟨hp.2.1.le,hp.2.2.le⟩)
  have hq := (hfg.hasDerivAt.fun_mul hh).fun_div
    (hg.hasDerivAt.fun_mul (hg.hasDerivAt.sqrt hg0.ne'))
    (mul_pos hg0 (Real.sqrt_pos.mpr hg0)).ne'
  refine (hq.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)).congr_deriv ?_
  · dsimp only [defect]
    rw [← mass_eq,frame_bend ha hf hp]
    rfl
  · rw [hzero]
    simp only [zero_mul,mul_zero,zero_add,add_zero,sub_zero,multiplier,f,g,line_zero,lag]
    have hx := mass_pos ha (strip_subset hp)
    have hz := Real.sqrt_pos.mpr hx
    field_simp

theorem null (ha : Data A) (he : Equation 0 A) (hf : ContDiff ℝ ∞ F)
    (hj : ∀ p ∈ strip, HasDerivAt (fun s => op 0 p.1 p.2 (jet (bend A F s) p)) 0 0)
    (hv : ContDiff ℝ ∞ V) : form A F V = 0 := by
  have hzero : IntegrableOn (fun _ : Point => (0:ℝ)) strip := by simp
  rw [weak ha hf hv hzero]
  · simp
  intro p hp
  simpa only [mul_zero,zero_mul] using
    (defect_deriv ha he hf hp (hj p hp)).mul_const (variation V p)

theorem energy_null (ha : Data A) (he : Equation 0 A) (hf : ContDiff ℝ ∞ F)
    (hj : ∀ p ∈ strip, HasDerivAt (fun s => op 0 p.1 p.2 (jet (bend A F s) p)) 0 0)
    (hv : ContDiff ℝ ∞ V) : energy A (F + V) = energy A V :=
  energy_add_of_null ha hf (fun _ hv' => null ha he hf hj hv') hv

end Submission.Obl.Clifford__triangleKernelEnergy.Euler
