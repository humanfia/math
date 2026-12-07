-- Adapted from this LOT tree, o047/x0095 at 8e8414f, Submission/Obl/Weinstein__abelianInsertedHeatCoefficient/Geometry/GaussianMass.lean.
-- Adapted from this LOT tree, o020/x0036 at 988ad35, Submission/Obl/Weinstein__chargeBoundInFixedGrading/GaussianMass.lean.
import Submission.Obl.Weinstein__magneticTrialColumnIntegral.Geometry.Gaussian

/-! # Integrating squared Gaussian columns with a Lipschitz volume error -/

namespace Submission.Obl.Weinstein__magneticTrialColumnIntegral.Geometry

open MeasureTheory NavierStokesR3.Comparison
noncomputable section

theorem gaussian_integrable {t : ℝ} (ht : 0 < t) :
    Integrable (heatKernel t : HeatSpace → ℝ) := by
  apply Integrable.of_integral_ne_zero
  rw [gaussian_integral ht]
  exact one_ne_zero

theorem gaussian_sq_eq_half {t : ℝ} (ht : 0 < t) (x : HeatSpace) :
    heatKernel t x ^ 2 = (8*Real.pi*t)^(-(3/2 : ℝ)) * heatKernel (t/2) x := by
  unfold heatKernel
  rw [mul_pow, sq (Real.exp _), ← Real.exp_add,
    show (-(‖x‖^2)/(4*t) + -(‖x‖^2)/(4*t)) = -(‖x‖^2)/(4*(t/2)) by ring]
  rw [← mul_assoc, sq, ← Real.mul_rpow (by positivity) (by positivity),
    ← Real.mul_rpow (by positivity) (by positivity)]
  congr 2
  ring

theorem gaussian_sq_integrable {t : ℝ} (ht : 0 < t) :
    Integrable (fun x : HeatSpace ↦ heatKernel t x ^ 2) := by
  simp_rw [gaussian_sq_eq_half ht]
  exact (gaussian_integrable (half_pos ht)).const_mul _

/-- In normalized chart coordinates a cutoff times the framed density equals
one at the center. An error bounded by K times the distance changes the
squared Gaussian mass by at most a relative O(K sqrt t). -/
theorem gaussian_sq_weight_error :
    ∃ C : ℝ, 0 < C ∧ ∀ {t K : ℝ}, 0 < t → 0 ≤ K → ∀ (w : HeatSpace → ℝ),
      AEStronglyMeasurable w volume → (∀ x, |w x - 1| ≤ K*‖x‖) →
      |(∫ x, w x * heatKernel t x ^ 2) - (8*Real.pi*t)^(-(3/2 : ℝ))| ≤
        C*K*Real.sqrt t*(8*Real.pi*t)^(-(3/2 : ℝ)) := by
  obtain ⟨C,hC,hbound⟩ := gaussian_polynomial_envelope 1
  refine ⟨C,hC,?_⟩
  intro t K ht hK w hw hdev
  let b := (8*Real.pi*t)^(-(3/2 : ℝ))
  let c := C*K*Real.sqrt t*b
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hk := gaussian_sq_integrable ht
  have h := (gaussian_integrable ht).const_mul c
  have he (x : HeatSpace) : |(w x - 1) * heatKernel t x ^ 2| ≤ c*heatKernel t x := by
    have hp := hbound (half_pos ht) x
    rw [pow_one,pow_one,show 2*(t/2)=t by ring] at hp
    rw [abs_mul,abs_of_nonneg (sq_nonneg (heatKernel t x)),gaussian_sq_eq_half ht]
    change |w x - 1| * (b * heatKernel (t/2) x) ≤ _
    have hhalf := heatKernel_nonneg (half_pos ht).le x
    calc
      _ ≤ (K*‖x‖) * (b * heatKernel (t/2) x) := by gcongr; exact hdev x
      _ = K*b * (‖x‖ * heatKernel (t/2) x) := by ring
      _ ≤ K*b * (C*Real.sqrt (t/2)*heatKernel t x) := by gcongr
      _ ≤ K*b * (C*Real.sqrt t*heatKernel t x) := by
        gcongr <;> first | exact heatKernel_nonneg ht.le x | linarith
      _ = _ := by dsimp [c]; ring
  have hd : Integrable (fun x : HeatSpace ↦ (w x - 1)*heatKernel t x ^ 2) := by
    apply h.mono' ((hw.sub aestronglyMeasurable_const).mul hk.aestronglyMeasurable)
    exact Filter.Eventually.of_forall fun x ↦ (Real.norm_eq_abs _).trans_le (he x)
  have hadd := integral_add hd hk
  simp only [show ∀ x : HeatSpace, (w x-1)*heatKernel t x^2 + heatKernel t x^2 = w x*heatKernel t x^2 by intro x; ring] at hadd
  rw [gaussian_sq_integral ht] at hadd
  rw [hadd, add_sub_cancel_right]
  let d : HeatSpace → ℝ := fun x ↦ (w x-1)*heatKernel t x^2
  have hn := norm_integral_le_integral_norm (μ := volume) d
  simp only [Real.norm_eq_abs] at hn
  change |∫ x, d x| ≤ _
  calc
    _ ≤ ∫ x : HeatSpace, |d x| := hn
    _ ≤ ∫ x : HeatSpace, c*heatKernel t x := integral_mono hd.abs h he
    _ = _ := by rw [integral_const_mul,gaussian_integral ht,mul_one]

/-- At the time dictated by spectral width W, the normalized real trace
coefficient is independent of W. -/
theorem realSpin_heat_coefficient {W : ℝ} (hW : 0 < W) :
    let t := 1/(2*W^2)
    (Real.sqrt Real.pi)⁻¹ * W⁻¹ * (8*t*(8*Real.pi*t)^(-(3/2 : ℝ))) =
      (2*Real.pi^2)⁻¹ := by
  dsimp only
  let u := 2*Real.sqrt Real.pi/W
  have hu : 0 < u := by dsimp [u]; positivity
  have hsq : 8*Real.pi*(1/(2*W^2)) = u^2 := by
    dsimp [u]
    rw [div_pow,mul_pow,Real.sq_sqrt Real.pi_pos.le]
    ring
  have hpow : (u^2)^(-(3/2 : ℝ)) = (u^3)⁻¹ := by
    rw [← Real.rpow_natCast u 2,← Real.rpow_mul hu.le]
    norm_num [show (2 : ℝ) * -(3/2) = -(3:ℝ) by norm_num,Real.rpow_neg hu.le]
  rw [hsq,hpow]
  dsimp [u]
  have hπ := Real.sq_sqrt Real.pi_pos.le
  have hπ' := Real.sqrt_pos.2 Real.pi_pos
  field_simp
  nlinarith only [hπ,congrArg (fun x : ℝ ↦ x^2) hπ]

end
end Submission.Obl.Weinstein__magneticTrialColumnIntegral.Geometry
