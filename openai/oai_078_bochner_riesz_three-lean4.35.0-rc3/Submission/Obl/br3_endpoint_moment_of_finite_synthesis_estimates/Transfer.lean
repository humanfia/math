import Submission.Obl.br3_endpoint_moment_of_finite_synthesis_estimates.EndpointPacking
import Submission.Obl.br3_endpoint_moment_of_finite_synthesis_estimates.MomentError

/-!
The last step of the analytic reduction. Its input is a finite synthesis
whose endpoint pairings approximate the original input with a fixed
quadratic decay in frequency. All constants below precede the frequency.
-/

namespace Submission.Obl.br3_endpoint_moment_of_finite_synthesis_estimates

open Finset MeasureTheory
open scoped BigOperators ENNReal

/-- A model moment estimate and a uniform small pairing error imply the
original moment estimate with a comparison constant independent of the
frequency and the model constant. -/
theorem moment_transfer_of_approximation
    {n : ℕ} (u v : Fin n → ℂ) {K E B F Cm lam δ s : ℝ}
    (hK : 0 ≤ K) (hE : 0 ≤ E) (hB : 0 ≤ B) (hF : 0 ≤ F)
    (hCm : 0 ≤ Cm) (hlam : 1 ≤ lam) (hδ : 0 ≤ δ) (hs : 0 ≤ s)
    (hcount : (n : ℝ) ≤ K * lam ^ 3) (hnorm : F ^ 3 ≤ B * s)
    (hmodel : (∑ i, ‖v i‖ ^ 3) ≤ Cm * lam ^ (δ / 2) * s)
    (herror : ∀ i, ‖u i - v i‖ ≤ E * lam⁻¹ ^ 2 * F) :
    (∑ i, ‖u i‖ ^ 3) ≤
      (4 + 4 * K * E ^ 3 * B) * (Cm + 1) * lam ^ δ * s := by
  have he : 0 ≤ E * lam⁻¹ ^ 2 * F := by positivity
  have hc := cardinal_mul_error_cube_le hK hE hF hlam hcount
  have herr : (n : ℝ) * (E * lam⁻¹ ^ 2 * F) ^ 3 ≤ K * E ^ 3 * (B * s) :=
    hc.trans (mul_le_mul_of_nonneg_left hnorm (by positivity))
  have htriangle := sum_norm_cube_le_of_uniform_error univ u v he (fun i _ => herror i)
  simp only [card_univ, Fintype.card_fin] at htriangle
  calc
    _ ≤ 4 * (Cm * lam ^ (δ / 2) * s) + (4 * K * E ^ 3 * B) * s := by
      nlinarith only [htriangle, hmodel, herr]
    _ ≤ _ := moment_absorb_half_loss hlam hδ hs hCm (by positivity)

/-- The concrete endpoint-pairing form of the last reduction step. -/
theorem endpoint_transfer_of_approximation
    {R E B Cm lam δ s : ℝ} (hR : 0 ≤ R) (hE : 0 ≤ E) (hB : 0 ≤ B)
    (hCm : 0 ≤ Cm) (hlam : 1 ≤ lam) (hδ : 0 ≤ δ) (hs : 0 ≤ s)
    (Φ : ℝ → Plane → Plane → ℝ) (f g : Plane → ℂ)
    (hnorm : eLpNorm f 2 volume ^ 3 ≤ ENNReal.ofReal (B * s))
    {n : ℕ} (c : Fin n → ℝ) (X : Fin n → Plane) (ψ : Fin n → Plane → ℂ)
    (hsep : ∀ i j, i ≠ j → lam⁻¹ ≤ |c i - c j| ∨ lam⁻¹ ≤ ‖X i - X j‖)
    (hc : ∀ i, c i ∈ Set.Icc (0 : ℝ) 1) (hX : ∀ i, ‖X i‖ ≤ R)
    (hmodel : (∑ i, ‖∫ v, Complex.exp (Complex.I * ((lam * Φ (c i) (X i) v : ℝ) : ℂ)) *
      ψ i v * g v‖ ^ 3) ≤ Cm * lam ^ (δ / 2) * s)
    (herror : ∀ i,
      ‖(∫ v, Complex.exp (Complex.I * ((lam * Φ (c i) (X i) v : ℝ) : ℂ)) * ψ i v * f v) -
        (∫ v, Complex.exp (Complex.I * ((lam * Φ (c i) (X i) v : ℝ) : ℂ)) * ψ i v * g v)‖ ≤
          E * lam⁻¹ ^ 2 * (eLpNorm f 2 volume).toReal) :
    (∑ i, ‖∫ v, Complex.exp (Complex.I * ((lam * Φ (c i) (X i) v : ℝ) : ℂ)) *
      ψ i v * f v‖ ^ 3) ≤
      (4 + 4 * (3 * (8 * R + 2) ^ 2) * E ^ 3 * B) * (Cm + 1) * lam ^ δ * s := by
  apply moment_transfer_of_approximation _ _ (by positivity) hE hB ENNReal.toReal_nonneg
    hCm hlam hδ hs (endpoint_fin_count_le c X hR hlam hsep hc hX)
    (toReal_cube_le_of_le_ofReal hB hs hnorm) hmodel herror

theorem comparisonConstant_pos {R E B : ℝ} (hE : 0 ≤ E) (hB : 0 ≤ B) :
    0 < 4 + 4 * (3 * (8 * R + 2) ^ 2) * E ^ 3 * B := by positivity

end Submission.Obl.br3_endpoint_moment_of_finite_synthesis_estimates
