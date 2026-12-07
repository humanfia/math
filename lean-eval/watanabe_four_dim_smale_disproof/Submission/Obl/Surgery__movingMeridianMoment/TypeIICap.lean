-- Adapted from o012/x0027, Surgery__nonzeroClutchedTetrahedronIntegral/TypeIICap.lean, in this LOT tree.
-- Adapted from o005/x0066, commit c2a3d7c, Submission/Obl/Disk__framedTetrahedronPeriod/TypeIICap.lean.
import Submission.Obl.Surgery__movingMeridianMoment.TypeIIPhysicalFlux
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# The three-dimensional meridian cap at a type-II vertex

Use the tunnel-filled contraction to fill the peg map while the circle
coordinate is constant. Then turn on the actual lifted axial coordinate
with the peg coordinate fixed. The upper trace is the actual moving pair.
-/

namespace Submission.Obl.Surgery__movingMeridianMoment.TypeIICap

open Set Metric Topology Filter MeasureTheory TypeIISurface TypeIIFlux TypeIIMeridians
open scoped ContDiff

noncomputable section

abbrev Domain := ℝ × ℂ

def ramp (t : ℝ) := Real.smoothTransition (3*t-2)
def release (t : ℝ) := 1-Real.smoothTransition (3*t)

theorem smooth_ramp : ContDiff ℝ ∞ ramp := Real.smoothTransition.contDiff.comp
  ((contDiff_const.mul contDiff_id).sub contDiff_const)

theorem smooth_release : ContDiff ℝ ∞ release :=
  contDiff_const.sub (Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id))

def capLift (p : Domain) := ramp p.1 * lift p.2

def capSphere (p : Domain) := pegSphere (eraseTunnel (release p.1, p.2))

theorem smooth_capLift : ContDiff ℝ ∞ capLift :=
  (smooth_ramp.comp contDiff_fst).mul (smooth_lift.comp contDiff_snd)

theorem smooth_capSphere : ContDiff ℝ ∞ capSphere := by
  have he : ContDiff ℝ ∞ (fun p : Domain ↦ eraseTunnel (release p.1,p.2)) :=
    smooth_eraseTunnel.comp ((smooth_release.comp contDiff_fst).prodMk contDiff_snd)
  apply contDiff_iff_contDiffAt.mpr
  intro p
  exact (smooth_pegSphere (eraseTunnel_avoids (release p.1) p.2)).comp p he.contDiffAt

theorem cap_bottom (w : ℂ) :
    turns (capLift (0,w)) = 1 ∧ capSphere (0,w) = pegSphere mark := by
  have r0 : ramp 0 = 0 := Real.smoothTransition.zero_of_nonpos (by norm_num)
  have h0 : release 0 = 1 := by simp [release]
  simp [capLift, capSphere, turns, r0, h0, eraseTunnel_end]

theorem cap_top (w : ℂ) :
    turns (capLift (1,w)) = axial (surface w).fst ∧ capSphere (1,w) = pegSphere (surface w) := by
  have r1 : ramp 1 = 1 := Real.smoothTransition.one_of_one_le (by norm_num)
  have h1 : release 1 = 0 := by
    simp [release, Real.smoothTransition.one_of_one_le (show (1:ℝ) ≤ 3 by norm_num)]
  simp [capLift, capSphere, r1, h1, eraseTunnel_start, lift_projects]

theorem cap_border (t : ℝ) {w : ℂ} (h : 6 ≤ |w.re| ∨ 6 ≤ |w.im|) :
    capLift (t,w) = 0 ∧ capSphere (t,w) = pegSphere mark := by
  have hw : 6 ≤ ‖w‖ := h.elim (fun a ↦ a.trans (Complex.abs_re_le_norm w))
    (fun a ↦ a.trans (Complex.abs_im_le_norm w))
  have hl : lift w = 0 := by simp [lift, cover_exterior hw, surface_exterior hw, mark, correction]
  simp [capLift, capSphere, hl, eraseTunnel_border _ h]

private theorem ramp_early {t : ℝ} (ht : t < 2/3) : ramp t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

private theorem release_late {t : ℝ} (ht : 1/3 < t) : release t = 0 := by
  rw [release, Real.smoothTransition.one_of_one_le (by linarith), sub_self]

/-- The alternating determinant of the real coordinate covectors. -/
def coordinateVolume (n : ℕ) : (Fin n → ℝ) [⋀^Fin n]→L[ℝ] ℝ :=
  ⟨⟨Matrix.detRowAlternating.toMultilinearMap, by
    change Continuous (Matrix.det : Matrix (Fin n) (Fin n) ℝ → ℝ)
    fun_prop⟩, Matrix.detRowAlternating.map_eq_zero_of_eq'⟩

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The lifted circle one-form wedged with the localized sphere area. -/
def meridianForm (a : X → ℝ) (u : X → ℂ × ℝ) (p : X) : X [⋀^Fin 3]→L[ℝ] ℝ :=
  let D := fderiv ℝ (stereo ∘ u) p
  weight (u p) • (coordinateVolume 3).compContinuousLinearMap (ContinuousLinearMap.pi
    ![fderiv ℝ a p, Complex.reCLM.comp D, Complex.imCLM.comp D])

private def area (z y : ℂ) := z.re*y.im-z.im*y.re

theorem meridianForm_eval (a : X → ℝ) (u : X → ℂ × ℝ) (p : X) (v : Fin 3 → X) :
    meridianForm a u p v =
      let A := fderiv ℝ a p
      let D := fderiv ℝ (stereo ∘ u) p
      weight (u p) * (A (v 0)*area (D (v 1)) (D (v 2)) -
        A (v 1)*area (D (v 0)) (D (v 2)) + A (v 2)*area (D (v 0)) (D (v 1))) := by
  let A := fderiv ℝ a p
  let D := fderiv ℝ (stereo ∘ u) p
  change weight _ * (Matrix.of (fun i j : Fin 3 ↦
    (![A, Complex.reCLM.comp D, Complex.imCLM.comp D] j) (v i))).det = _
  congr 1
  simp [Matrix.det_fin_three, area, A, D]
  ring

def frame : Fin 3 → Domain := ![(1,0),(0,1),(0,Complex.I)]

def capDensity (p : Domain) := meridianForm capLift capSphere p frame

private theorem time_derivative (t : ℝ) (w : ℂ) :
    fderiv ℝ capLift (t,w) (1,0) = deriv ramp t * lift w := by
  have hh := (smooth_capLift.differentiable (by simp) (t,w)).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_id t).prodMk (hasDerivAt_const t w))
  exact hh.deriv.symm.trans ((smooth_ramp.differentiable (by simp) t).hasDerivAt.mul_const (lift w)).deriv

private theorem ramp_early_near {t : ℝ} (ht : t ≤ 1/2) : ramp =ᶠ[𝓝 t] fun _ ↦ 0 := by
  filter_upwards [gt_mem_nhds (show t < 2/3 by linarith)] with y hy
  exact ramp_early hy

private theorem early_density (t : ℝ) (w : ℂ) (ht : t ≤ 1/2) : capDensity (t,w) = 0 := by
  have h : capLift =ᶠ[𝓝 (t,w)] fun _ ↦ 0 := by
    filter_upwards [(continuousAt_fst (p := (t,w))).eventually (ramp_early_near ht)] with p hp
    change ramp p.1 = 0 at hp
    simp [capLift, hp]
  rw [capDensity, meridianForm_eval, h.fderiv_eq]
  simp

private theorem late_germ (t : ℝ) (w : ℂ) (ht : 1/2 ≤ t) :
    capSphere =ᶠ[𝓝 (t,w)] (boundarySphere ∘ Prod.snd) := by
  filter_upwards [(continuousAt_fst (p := (t,w))).eventually
    (lt_mem_nhds (show 1/3 < t by linarith))] with p hp
  change 1/3 < p.1 at hp
  simp [capSphere, release_late hp, eraseTunnel_start, boundarySphere]

theorem density_formula (t : ℝ) (w : ℂ) :
    capDensity (t,w) = deriv ramp t * (lift w * boundaryDensity w) := by
  rcases le_total t (1/2) with ht | ht
  · rw [early_density t w ht, (ramp_early_near ht).deriv_eq, deriv_const, zero_mul]
  · have hg := late_germ t w ht
    have hf := smooth_stereo.comp smooth_boundarySphere
    have hd : fderiv ℝ (stereo ∘ capSphere) (t,w) =
        (fderiv ℝ (stereo ∘ boundarySphere) w).comp (ContinuousLinearMap.snd ℝ ℝ ℂ) := by
      rw [(hg.fun_comp stereo).fderiv_eq]
      change fderiv ℝ ((stereo ∘ boundarySphere) ∘ (Prod.snd : Domain → ℂ)) (t,w) = _
      exact fderiv_comp (t,w) (hf.differentiable (by simp) w) differentiableAt_snd |>.trans (by rw [fderiv_snd])
    rw [capDensity, meridianForm_eval, hg.eq_of_nhds, hd]
    simp [frame, area, time_derivative, boundaryDensity, jacobian]
    ring

/-- The meridian product integrates to one unit with negative orientation over the cap. -/
theorem cap_integral : (∫ t in (0:ℝ)..1, ∫ w, capDensity (t,w)) = -1 := by
  have ht (t : ℝ) : (∫ w, capDensity (t,w)) = -deriv ramp t := by
    simp_rw [density_formula]
    rw [integral_const_mul, integral_lift_density]
    ring
  simp_rw [ht]
  rw [intervalIntegral.integral_neg, intervalIntegral.integral_deriv_eq_sub
    (fun t _ ↦ smooth_ramp.differentiable (by simp) t)
      ((smooth_ramp.continuous_deriv (by simp)).intervalIntegrable _ _)]
  norm_num [ramp, Real.smoothTransition.one_of_one_le,
    Real.smoothTransition.zero_of_nonpos (show -(2:ℝ) ≤ 0 by norm_num)]

end
end Submission.Obl.Surgery__movingMeridianMoment.TypeIICap
