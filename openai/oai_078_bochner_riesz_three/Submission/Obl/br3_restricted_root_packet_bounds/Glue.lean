import Mathlib
import Submission.Obl.br3_restricted_root_packet_bounds.GramRows

/-!
The Hilbert-space glue for the root Bessel bound: compactly supported continuous
packets are elements of `L²`, their pairings with the input and with one another
are the displayed integrals, and the analytic Gram estimate gives the total
root mass bound through `analysis_bessel_of_separation`.
-/

namespace Submission.Obl.br3_restricted_root_packet_bounds

open MeasureTheory
open scoped ComplexConjugate ENNReal

/-- The conjugate of a continuous compactly supported packet, as an element of `L²`. -/
noncomputable def conjPacketL2 (W : Plane → ℂ) (hc : Continuous W)
    (hs : HasCompactSupport W) : Lp ℂ 2 (volume : Measure Plane) :=
  (Continuous.memLp_of_hasCompactSupport (μ := volume) (p := 2)
    (Complex.continuous_conj.comp hc) (hs.comp_left (map_zero _))).toLp _

theorem conjPacketL2_coeFn (W : Plane → ℂ) (hc : Continuous W) (hs : HasCompactSupport W) :
    (conjPacketL2 W hc hs : Plane → ℂ) =ᵐ[volume] fun v => conj (W v) :=
  MemLp.coeFn_toLp _

/-- The pairing of a packet with an input is the packet integral. -/
theorem inner_conjPacketL2_toLp (W : Plane → ℂ) (hc : Continuous W) (hs : HasCompactSupport W)
    (f : Plane → ℂ) (hf : MemLp f 2 volume) :
    inner ℂ (conjPacketL2 W hc hs) (hf.toLp f) = ∫ v, W v * f v := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [conjPacketL2_coeFn W hc hs, hf.coeFn_toLp] with v h1 h2
  rw [h1, h2, RCLike.inner_apply, Complex.conj_conj, mul_comm]

/-- The pairing of two packets is their Gram integral. -/
theorem inner_conjPacketL2 (W₁ W₂ : Plane → ℂ) (hc₁ : Continuous W₁)
    (hs₁ : HasCompactSupport W₁) (hc₂ : Continuous W₂) (hs₂ : HasCompactSupport W₂) :
    inner ℂ (conjPacketL2 W₁ hc₁ hs₁) (conjPacketL2 W₂ hc₂ hs₂) =
      ∫ v, W₁ v * conj (W₂ v) := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [conjPacketL2_coeFn W₁ hc₁ hs₁, conjPacketL2_coeFn W₂ hc₂ hs₂] with v h1 h2
  rw [h1, h2, RCLike.inner_apply, Complex.conj_conj, mul_comm]

/-- Root Bessel bound from the analytic Gram estimate, for any square-integrable
input. The constant depends only on the Gram constant `D`. -/
theorem root_mass_le_of_gram {n : ℕ} (W : Fin n → Plane → ℂ)
    (hWc : ∀ i, Continuous (W i)) (hWs : ∀ i, HasCompactSupport (W i))
    (V X : Fin n → Plane) {ρ D : ℝ} (hρ : 0 < ρ) (hD : 0 ≤ D)
    (hsep : ∀ i j, i ≠ j → ρ ≤ ‖V i - V j‖ ∨ ρ ≤ ‖X i - X j‖)
    (hgram : ∀ i j, ‖∫ v, W i v * conj (W j v)‖ ≤
      if ‖V i - V j‖ ≤ 200 * ρ then ρ ^ 2 * D / (1 + ‖X i - X j‖ / ρ) ^ 3 else 0)
    (f : Plane → ℂ) (hf : MemLp f 2 volume) :
    ∑ i, (ρ⁻¹ * ‖∫ v, W i v * f v‖) ^ 2 ≤
      D * (800 * (8 * 200 + 2) ^ 2) * (eLpNorm f 2 volume).toReal ^ 2 := by
  let g : Fin n → Lp ℂ 2 (volume : Measure Plane) := fun i => conjPacketL2 (W i) (hWc i) (hWs i)
  have hg : ∀ i j, ‖inner ℂ (g i) (g j)‖ ≤
      if ‖V i - V j‖ ≤ 200 * ρ then ρ ^ 2 * D / (1 + ‖X i - X j‖ / ρ) ^ (0 + 3) else 0 := by
    intro i j
    simp only [g, inner_conjPacketL2]
    exact hgram i j
  have hb := analysis_bessel_of_separation V X g hρ (by norm_num) (by positivity) hsep 0 hg
    (hf.toLp f)
  simp only [g, inner_conjPacketL2_toLp, Lp.norm_toLp] at hb
  have hρ2 : (ρ⁻¹) ^ 2 * ρ ^ 2 = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ hρ.ne', one_pow]
  calc
    ∑ i, (ρ⁻¹ * ‖∫ v, W i v * f v‖) ^ 2 = (ρ⁻¹) ^ 2 * ∑ i, ‖∫ v, W i v * f v‖ ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    _ ≤ (ρ⁻¹) ^ 2 * (ρ ^ 2 * D * (800 * (8 * 200 + 2) ^ 2) *
        (eLpNorm f 2 volume).toReal ^ 2) :=
      mul_le_mul_of_nonneg_left hb (by positivity)
    _ = (ρ⁻¹ ^ 2 * ρ ^ 2) * (D * (800 * (8 * 200 + 2) ^ 2) *
        (eLpNorm f 2 volume).toReal ^ 2) := by ring
    _ = _ := by rw [hρ2, one_mul]

end Submission.Obl.br3_restricted_root_packet_bounds
