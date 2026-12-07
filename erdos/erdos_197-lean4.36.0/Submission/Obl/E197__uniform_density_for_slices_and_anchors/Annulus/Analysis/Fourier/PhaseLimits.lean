-- Source in the supplied problem: Submission/Erdos197/Analysis/Fourier/PhaseLimits.lean
import Mathlib
import Submission.Obl.E197__full_extension_of_dyadic_samples.Limit.PhaseEquidistribution

namespace Submission.Obl.E197__uniform_density_for_slices_and_anchors.Annulus

open Submission.Obl.E197__full_extension_of_dyadic_samples.Limit.Erdos197

open Submission.Obl.E197__uniform_density_for_slices_and_anchors.Annulus
open _root_.Filter Set
open scoped Topology

namespace Erdos197

private theorem norm_nsmul_eq_of_mul_norm_le_half {order : ℕ} {point : AddCircle (1 : ℝ)}
    (hsmall : (order : ℝ) * ‖point‖ ≤ 1 / 2) : ‖order • point‖ = (order : ℝ) * ‖point‖ := by
  let repr := AddCircle.equivIco (1 : ℝ) (-(1 / 2)) point
  have hrepr : ((repr : ℝ) : AddCircle (1 : ℝ)) = point := AddCircle.coe_equivIco
  have hnorm : ‖point‖ = |(repr : ℝ)| := by
    rw [← hrepr]
    apply (AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).2
    have hleft := repr.property.1
    have hright := repr.property.2
    rw [abs_one, abs_le]
    exact ⟨hleft, by linarith⟩
  have hscaled : |(order : ℝ) * (repr : ℝ)| ≤ |(1 : ℝ)| / 2 := by
    rwa [abs_mul, abs_of_nonneg (Nat.cast_nonneg order), ← hnorm, abs_one]
  calc
    ‖order • point‖ = |(order : ℝ) * (repr : ℝ)| := by
      rw [← hrepr, ← AddCircle.coe_nsmul, nsmul_eq_mul]
      exact (AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).2 hscaled
    _ = (order : ℝ) * ‖point‖ := by rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg order), hnorm]

theorem HasPhaseRates.mem_phaseRelations_of_torsion_of_phaseCharacter_eq_zero
    {group : AddSubgroup PhaseProduct} {scale : ℕ → ℝ} {frequency : ℕ → PhaseProduct}
    {shift : PhaseProduct} (hrates : HasPhaseRates scale frequency (phaseRelations group))
    (hfrequency : Tendsto frequency atTop (𝓝 shift)) (character : ℕ →₀ ℤ)
    (htorsion : ∃ order : ℕ, 0 < order ∧ ∀ point ∈ group,
      order • phaseCharacter character point = 0)
    (hshift : phaseCharacter character shift = 0) :
    ∀ point ∈ group, phaseCharacter character point = 0 := by
  obtain ⟨order, horder, hzero⟩ := htorsion
  have hrelation : order • character ∈ phaseRelations group := by
    intro point hpoint
    rw [phaseCharacter_nsmul_left, hzero point hpoint]
  have hvalue : Tendsto (fun index ↦ phaseCharacter character (frequency index)) atTop (𝓝 0) :=
    hshift ▸ (continuous_phaseCharacter character).continuousAt.tendsto.comp hfrequency
  have hnorm : Tendsto (fun index ↦ (order : ℝ) * ‖phaseCharacter character (frequency index)‖)
      atTop (𝓝 0) := by
    simpa only [norm_zero, mul_zero] using hvalue.norm.const_mul (order : ℝ)
  have hsmall := hnorm.eventually_lt_const (show (0 : ℝ) < 1 / 2 by norm_num)
  have hrate : Tendsto (fun index ↦ (order : ℝ) *
      (scale index * ‖phaseCharacter character (frequency index)‖)) atTop (𝓝 0) := by
    refine ((hrates _).1 hrelation).congr' ?_
    filter_upwards [hsmall] with index hindex
    rw [phaseCharacter_nsmul_left, norm_nsmul_eq_of_mul_norm_le_half hindex.le, mul_left_comm]
  have hcast : (order : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt horder)
  have hrateZero : Tendsto (fun index ↦ scale index *
      ‖phaseCharacter character (frequency index)‖) atTop (𝓝 0) := by
    simpa only [mul_zero, ← mul_assoc, inv_mul_cancel₀ hcast, one_mul] using
      hrate.const_mul (order : ℝ)⁻¹
  by_contra hnot
  have hdiverge := (hrates character).2 (show character ∉ phaseRelations group from hnot)
  exact not_tendsto_atTop_of_tendsto_nhds hrateZero hdiverge

-- Adapted from the supplied Submission/Erdos197/Analysis/Fourier/PhaseEquidistribution.lean.
theorem phaseCharacter_eq_zero_of_tendsto_nsmul {scale : ℕ → ℝ}
    (hscale : ∀ index, 0 < scale index) {frequency : ℕ → PhaseProduct} {entry : ℕ → ℕ}
    {phase : PhaseProduct} (hphase : Tendsto (fun index ↦ entry index • frequency index)
      atTop (𝓝 phase))
    (hentry : Tendsto (fun index ↦ (entry index : ℝ) / scale index) atTop (𝓝 0))
    {character : ℕ →₀ ℤ}
    (hrate : Tendsto (fun index ↦ scale index * ‖phaseCharacter character (frequency index)‖)
      atTop (𝓝 0)) : phaseCharacter character phase = 0 := by
  have hbound := hentry.mul hrate
  rw [zero_mul] at hbound
  have hzero : Tendsto (fun index ↦ ‖phaseCharacter character (entry index • frequency index)‖)
      atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun index ↦ ?_) hbound
    change ‖phaseCharacterHom character (entry index • frequency index)‖ ≤ _
    rw [map_nsmul]
    refine norm_nsmul_le.trans ?_
    change (entry index : ℝ) * ‖phaseCharacter character (frequency index)‖ ≤ _
    rw [← mul_assoc, div_mul_cancel₀ _ (hscale index).ne']
  exact norm_eq_zero.mp (tendsto_nhds_unique
    (((continuous_phaseCharacter character).tendsto phase).comp hphase).norm hzero)

end Erdos197

end Submission.Obl.E197__uniform_density_for_slices_and_anchors.Annulus
