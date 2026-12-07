-- Adapted from this LOT tree, o047/x0089 at 623680e, Submission/Obl/Weinstein__abelianInsertedHeatCoefficient/Geometry/ParabolicScale.lean.
-- Adapted from this LOT tree, o020/x0036 at 988ad35, Submission/Obl/Weinstein__chargeBoundInFixedGrading/ParabolicScale.lean.
import Submission.Obl.Weinstein__localizedMagneticHeatResidual.Geometry.Gaussian

/-! # Uniform time scale for the local Dirac heat remainder -/

namespace Submission.Obl.Weinstein__localizedMagneticHeatResidual.Geometry

open NavierStokesR3.Comparison

noncomputable section

/-- Weight of the local error before absorbing powers of the chart distance
into a wider Gaussian. -/
def spatialErrorWeight (r t z : ℝ) : ℝ :=
  1 + z/t + z^3/t^2 + r*Real.sqrt r*z + r*z^3/t + r^2*(z^2+t)

/-- The wider Gaussian has the same heat mass, with an integrable coefficient
at time zero for every fixed r. -/
theorem parabolic_residual_envelope :
    ∃ C : ℝ, 0 < C ∧ ∀ {r t : ℝ}, 1 ≤ r → 0 < t → r*t ≤ 1 → ∀ x : HeatSpace,
      heatKernel t x * spatialErrorWeight r t ‖x‖ ≤
        C * (1/Real.sqrt t + r*Real.sqrt r*Real.sqrt t + r^2*t) * heatKernel (2*t) x := by
  obtain ⟨C₀,h₀,p₀⟩ := gaussian_polynomial_envelope 0
  obtain ⟨C₁,h₁,p₁⟩ := gaussian_polynomial_envelope 1
  obtain ⟨C₂,h₂,p₂⟩ := gaussian_polynomial_envelope 2
  obtain ⟨C₃,h₃,p₃⟩ := gaussian_polynomial_envelope 3
  let K := C₀+C₁+C₂+C₃
  have hk : 0 < K := by dsimp [K]; positivity
  refine ⟨3*K, by positivity, ?_⟩
  intro r t hr ht hrt x
  let z := ‖x‖
  let s := Real.sqrt t
  let G := heatKernel t x
  let G₂ := heatKernel (2*t) x
  have hg : 0 ≤ G₂ := heatKernel_nonneg (by positivity) x
  have hr' : 0 ≤ r := by linarith
  have hs : 0 < s := Real.sqrt_pos.2 ht
  have hs₂ : s^2 = t := Real.sq_sqrt ht.le
  have h₁t : t ≤ 1 := (by simpa using mul_le_mul_of_nonneg_right hr ht.le : t ≤ r*t) |>.trans hrt
  have hs₁ : s ≤ 1 := by dsimp [s]; exact Real.sqrt_le_one.mpr h₁t
  have hsi : 1 ≤ 1/s := (one_le_div hs).mpr hs₁
  have hsr : 1 ≤ Real.sqrt r := Real.one_le_sqrt.mpr hr
  have h₀' : G ≤ K*G₂ := by
    have hp := p₀ ht x
    simp only [pow_zero,one_mul,mul_one] at hp
    exact hp.trans (mul_le_mul_of_nonneg_right (by dsimp [K]; linarith) hg)
  have h₁' : z*G ≤ K*s*G₂ := by
    have hp := p₁ ht x
    simp only [pow_one] at hp
    exact hp.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by dsimp [K]; linarith) hs.le) hg)
  have h₂' : z^2*G ≤ K*s^2*G₂ := (p₂ ht x).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by dsimp [K]; linarith) (sq_nonneg s)) hg)
  have h₃' : z^3*G ≤ K*s^3*G₂ := (p₃ ht x).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by dsimp [K]; linarith) (by positivity : 0 ≤ s^3)) hg)
  have hst : s/t = 1/s := by rw [← hs₂]; field_simp
  have hs₃t : s^3/t = s := by rw [← hs₂]; field_simp
  have hs₃t₂ : s^3/t^2 = 1/s := by rw [← hs₂]; field_simp
  have hscale :
      1 + s/t + s^3/t^2 + r*Real.sqrt r*s + r*s^3/t + r^2*(s^2+t) ≤
          3*(1/s + r*Real.sqrt r*s + r^2*t) := by
    rw [hst,hs₃t₂, mul_div_assoc, hs₃t,hs₂]
    have hsm : r*s ≤ r*Real.sqrt r*s := mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right hr' hsr) hs.le
    linarith only [hsm,hsi, le_of_lt (by positivity : 0 < 1/s),
      mul_nonneg (mul_nonneg hr' (Real.sqrt_nonneg r)) hs.le,
      mul_nonneg (sq_nonneg r) ht.le]
  change G*spatialErrorWeight r t z ≤ _
  calc
    _ = G*(1+r^2*t) + (z*G)*(1/t+r*Real.sqrt r) +
        (z^3*G)*(1/t^2+r/t) + (z^2*G)*r^2 := by unfold spatialErrorWeight; ring
    _ ≤ (K*G₂)*(1+r^2*t) + (K*s*G₂)*(1/t+r*Real.sqrt r) +
        (K*s^3*G₂)*(1/t^2+r/t) + (K*s^2*G₂)*r^2 := by
      gcongr
    _ = (K*G₂)*(1+s/t+s^3/t^2+r*Real.sqrt r*s+r*s^3/t+r^2*(s^2+t)) := by ring
    _ ≤ (K*G₂)*(3*(1/s+r*Real.sqrt r*s+r^2*t)) :=
      mul_le_mul_of_nonneg_left hscale (mul_nonneg hk.le hg)
    _ = _ := by dsimp only [s,G₂]; ring

end
end Submission.Obl.Weinstein__localizedMagneticHeatResidual.Geometry
