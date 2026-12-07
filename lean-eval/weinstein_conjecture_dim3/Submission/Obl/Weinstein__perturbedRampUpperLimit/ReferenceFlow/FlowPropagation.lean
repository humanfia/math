-- Adapted from this LOT tree, o058/x0145 at 978f5b8, FlowPropagation.lean.
-- Adapted from this LOT tree, o008/x0024 at 4f740b0, FlowPropagation.lean.
import Submission.Obl.Weinstein__abelianInsertedHeatCoefficient.Evolution.HeatDuhamel
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # A short-time high-frequency estimate for the two spectral polarizations -/

noncomputable section

namespace Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.FlowPropagation

open Real Filter Set Metric MeasureTheory
open scoped Topology Interval
open Submission.Obl.Weinstein__abelianInsertedHeatCoefficient.Evolution.HeatDuhamel (duhamel)

variable {ι : Type*} [Fintype ι]
local notation "V" => EuclideanSpace ℝ ι

/-- A diagonal operator in finite real Euclidean coordinates. -/
def diagonal (a : ι → ℝ) (z : V) : V := WithLp.toLp 2 (fun i => a i * z i)

omit [Fintype ι] in
@[simp] theorem diagonal_apply (a : ι → ℝ) (z : V) (i : ι) : diagonal a z i = a i*z i := rfl

theorem diagonal_bound {a : ι → ℝ} {K : ℝ} (hK : 0 ≤ K) (ha : ∀ i, |a i| ≤ K) (z : V) :
    ‖diagonal a z‖ ≤ K*‖z‖ := by
  apply le_of_sq_le_sq _ (mul_nonneg hK (norm_nonneg _))
  rw [mul_pow,PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  simp only [diagonal_apply,norm_mul,mul_pow,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (ha i) 2) (sq_nonneg _)

private theorem exponential_bound {ev d : ℝ} (hl : 0 ≤ ev) (hd : 0 < d) :
    |ev*exp (-d*ev)| ≤ d⁻¹ := by
  rw [abs_of_nonneg (mul_nonneg hl (exp_pos _).le),← one_div,le_div_iff₀ hd]
  have h := Real.add_one_le_exp (d*ev)
  rw [neg_mul,Real.exp_neg]
  have he : 0 < exp (d*ev) := exp_pos _
  field_simp
  rw [mul_comm ev d]
  linarith

private theorem integral_kernel {h C α : ℝ} (hα : 0 < α) :
    (∫ s in (0:ℝ)..h, C*(h-s)^(α-1)) = C*(h^α/α) := by
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_sub_left
    (fun z : ℝ => z^(α-1)) h,sub_self,sub_zero,integral_rpow (Or.inl (by linarith : -1 < α-1))]
  simp [sub_add_cancel,Real.zero_rpow hα.ne']

/-- After subtracting the terminal forcing, the singular derivative of the
semigroup integrates against a time increment of positive exponent. -/
theorem stable_remainder (ev : ι → ℝ) {h C α : ℝ} (hl : ∀ i, 0 ≤ ev i)
    (hh : 0 < h) (hα : 0 < α) (u f : ℝ → V) (hf : Continuous f)
    (hd : ∀ i s, HasDerivAt (fun t => u t i) (-(ev i * u s i)-f s i) s)
    (modulus : ∀ s ∈ Icc 0 h, ‖f h-f s‖ ≤ C*(h-s)^α) :
    ‖diagonal ev (u h)+f h‖ ≤
      ‖diagonal (fun i => exp (-h*ev i)) (diagonal ev (u 0)+f h)‖ + C*(h^α/α) := by
  let w (s : ℝ) := diagonal ev (u s)+f h
  let F (s : ℝ) := diagonal (fun i => ev i*exp ((s-h)*ev i)) (f h-f s)
  have hfcoord (i : ι) : Continuous (fun s => f s i) := (PiLp.proj 2 (𝕜 := ℝ) (fun _ : ι => ℝ) i).continuous.comp hf
  have hF : Continuous F := by
    let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι => ℝ)).symm
    change Continuous (e ∘ fun s i => (ev i*exp ((s-h)*ev i))*(f h i-f s i))
    apply e.continuous.comp
    apply continuous_pi
    intro i
    exact (continuous_const.mul (((continuous_id.sub continuous_const).mul continuous_const).rexp)).mul
      (continuous_const.sub (hfcoord i))
  have variation (i : ι) : w h i - exp (-h*ev i)*w 0 i = ∫ s in (0:ℝ)..h, F s i := by
    let W s := ev i * u s i + f h i
    let R s := ev i*(f h i-f s i)
    have hW : Continuous W := continuous_const.mul (continuous_iff_continuousAt.mpr
      (fun s => (hd i s).continuousAt)) |>.add continuous_const
    have hR : Continuous R := continuous_const.mul (continuous_const.sub (hfcoord i))
    have he : (sqrt (ev i))^2 = ev i := Real.sq_sqrt (hl i)
    have hcoord := duhamel (t := h) (e := sqrt (ev i)) (R := R) hh.le hW.continuousOn
      (fun s _ => by
        convert ((hd i s).const_mul (ev i)).add_const (f h i) using 1
        dsimp [R,W]; rw [he]; ring)
      ((show Continuous (fun s => Real.exp ((s-h)*(Real.sqrt (ev i))^2) • R s) from
        (((continuous_id.sub continuous_const).mul continuous_const).rexp).smul hR).intervalIntegrable ..)
    simpa only [Submission.Obl.Weinstein__abelianInsertedHeatCoefficient.Evolution.HeatDuhamel.weight,
      he,zero_sub,smul_eq_mul,w,W,R,F,PiLp.add_apply,PiLp.sub_apply,diagonal_apply,mul_left_comm,mul_assoc] using hcoord
  have heq : w h = diagonal (fun i => exp (-h*ev i)) (w 0) + ∫ s in (0:ℝ)..h, F s := by
    ext i
    have hproj := (PiLp.proj 2 (𝕜 := ℝ) (fun _ : ι => ℝ) i).intervalIntegral_comp_comm (hF.intervalIntegrable (μ := volume) 0 h)
    change (∫ s in (0:ℝ)..h, F s i) = (∫ s in (0:ℝ)..h, F s) i at hproj
    have hi := (variation i).trans hproj
    change w h i = exp (-h*ev i)*w 0 i + (∫ s in (0:ℝ)..h, F s) i
    linarith only [hi]
  have hi : IntervalIntegrable (fun s : ℝ => C*(h-s)^(α-1)) volume 0 h := by
    apply IntervalIntegrable.const_mul
    have hz : IntervalIntegrable (fun s : ℝ => s^(α-1)) volume 0 h := intervalIntegral.intervalIntegrable_rpow' (by linarith)
    simpa using (hz.comp_sub_left h).symm
  have intbd : ‖∫ s in (0:ℝ)..h, F s‖ ≤ C*(h^α/α) := by
    rw [← integral_kernel hα]
    apply intervalIntegral.norm_integral_le_of_norm_le hh.le _ hi
    apply Filter.Eventually.of_forall
    intro s hs
    rcases lt_or_eq_of_le hs.2 with hsh | rfl
    · have hpos := sub_pos.mpr hsh
      have est : ‖F s‖ ≤ (h-s)⁻¹ * ‖f h - f s‖ := by
        apply diagonal_bound (inv_nonneg.mpr hpos.le)
        intro i
        simpa only [neg_sub] using exponential_bound (hl i) hpos
      apply est.trans
      apply (mul_le_mul_of_nonneg_left (modulus s ⟨hs.1.le,hs.2⟩) (inv_nonneg.mpr hpos.le)).trans
      rw [← Real.rpow_neg_one,show α-1 = -1 + α by ring,Real.rpow_add hpos]
      ring_nf
      rfl
    · have hC : 0 ≤ C := by
        have hb := modulus 0 ⟨le_rfl,hh.le⟩
        rw [sub_zero] at hb
        exact nonneg_of_mul_nonneg_left ((norm_nonneg _).trans hb) (Real.rpow_pos_of_pos hh _)
      have hz : F s = 0 := by ext i; simp [F]
      rw [hz,norm_zero,sub_self]
      exact mul_nonneg hC (Real.rpow_nonneg (by norm_num) _)
  change ‖w h‖ ≤ _
  rw [heq]
  exact (norm_add_le _ _).trans (add_le_add le_rfl intbd)

/-- A stable finite block forgets its initial velocity exponentially. The
forcing increment contributes an error uniform in the largest eigenvalue.
Time reversal gives the corresponding estimate in the negative polarization. -/
theorem stable_estimate (ev : ι → ℝ) {N h C : ℝ} (hN : 0 ≤ N) (hl : ∀ i, N ≤ ev i)
    (hh : 0 < h) (u f : ℝ → V) (hf : Continuous f)
    (hd : ∀ i s, HasDerivAt (fun t => u t i) (-(ev i * u s i)-f s i) s)
    (modulus : ∀ s ∈ Icc 0 h, ‖f h - f s‖ ≤ C*(h-s)^(1/4:ℝ)) :
    ‖diagonal ev (u h) + f h‖ ≤ exp (-N*h)*‖diagonal ev (u 0) + f h‖ + 4*C*h^(1/4:ℝ) := by
  let w (s : ℝ) := diagonal ev (u s)+f h
  have damp : ‖diagonal (fun i => exp (-h*ev i)) (w 0)‖ ≤ exp (-N*h)*‖w 0‖ := by
    apply diagonal_bound (exp_pos _).le
    intro i
    rw [abs_of_pos (exp_pos _)]
    apply exp_le_exp.mpr
    nlinarith only [mul_le_mul_of_nonneg_left (hl i) hh.le]
  have h := stable_remainder ev (fun i => hN.trans (hl i)) hh (by norm_num : (0:ℝ) < 1/4) u f hf hd modulus
  linarith only [h,damp]

/-- On a finite stable block the initial field itself bounds the smoothed
initial action. This bound is uniform in the frequencies of the block. -/
theorem stable_from_field (ev : ι → ℝ) {h C α : ℝ} (hl : ∀ i, 0 ≤ ev i) (hh : 0 < h) (hα : 0 < α)
    (u f : ℝ → V) (hf : Continuous f)
    (hd : ∀ i s, HasDerivAt (fun t => u t i) (-(ev i*u s i)-f s i) s)
    (modulus : ∀ s ∈ Icc 0 h, ‖f h-f s‖ ≤ C*(h-s)^α) :
    ‖diagonal ev (u h)‖ ≤ h⁻¹*‖u 0‖+2*‖f h‖+C*(h^α/α) := by
  let d i := exp (-h*ev i)
  have sum : diagonal d (diagonal ev (u 0)+f h) =
      diagonal (fun i => ev i*d i) (u 0)+diagonal d (f h) := by
    ext i
    simp only [diagonal_apply,PiLp.add_apply]
    ring
  have hu := diagonal_bound (inv_nonneg.mpr hh.le) (fun i => exponential_bound (hl i) hh) (u 0)
  have hdec (i : ι) : |d i| ≤ 1 := by
    dsimp [d]
    rw [abs_of_pos (exp_pos _),exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hh.le) (hl i)
  have hsf : ‖diagonal d (f h)‖ ≤ ‖f h‖ := by simpa using diagonal_bound zero_le_one hdec (f h)
  have hs := stable_remainder ev hl hh hα u f hf hd modulus
  change ‖diagonal ev (u h)+f h‖ ≤ ‖diagonal d (diagonal ev (u 0)+f h)‖ + _ at hs
  rw [sum] at hs
  have hu' : ‖diagonal (fun i => ev i*d i) (u 0)‖ ≤ h⁻¹*‖u 0‖ := hu
  have tri : ‖diagonal ev (u h)‖ ≤ ‖diagonal ev (u h)+f h‖+‖f h‖ := by
    simpa only [add_sub_cancel_right] using norm_sub_le (diagonal ev (u h)+f h) (f h)
  linarith only [hs,tri,hu',hsf,norm_add_le (diagonal (fun i => ev i*d i) (u 0)) (diagonal d (f h))]

end Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.FlowPropagation
