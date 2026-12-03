/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/AnisotropicCoarseRecovery.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0559, commit d0db9c033091c297f2c2d84711a88e0052aebd62.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/AnisotropicCoarseRecovery.lean. Written in this workspace; all nested original attributions retained below.
Relocated to o134 by x0483.
-/

/-
Adapted from this LOT tree, obligation o040, branch x0145, commit cad7e04d0ac834b513c8aa681591e54946b0a571.
Source: Submission/Obl/br3_transport_of_cap_bounds/AnisotropicCoarseRecovery.lean.
Relocated into o080; all previous provenance comments retained.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.AnisotropicCoarseCells
import Submission.Obl.br3_selected_profile_affine_block_laws.PrefixedGridInformation
import Submission.Obl.br3_selected_profile_affine_block_laws.ComplexGrid
import Submission.Obl.br3_selected_profile_affine_block_laws.LocalizationInformation
import Submission.Obl.br3_particle_predictable_angle_localization.RowGrid

namespace Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile

open Finset MeasureTheory
open Submission.Lib.BR3Transport
open Submission.Lib.BR3PacketFinite.Information
open Submission.Obl.br3_particle_predictable_angle_localization
open Submission.Obl.br3_fixed_shape_cap_standardization (rescale)
open scoped Classical

lemma anisotropicCoordinates_difference_norm_le {s δ X Y : ℝ} {Q R o v z : ℂ}
    (hs : 0 < s) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hQ : ‖Q‖ = 1) (hR : ‖R‖ = 1)
    (hangle : |(R * star Q).im| ≤ 48 * δ) (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hYX : Y ≤ X * δ) (hv : InRectangle v z R X Y) :
    ‖anisotropicCoordinates s δ Q o v - anisotropicCoordinates s δ Q o z‖ ≤ 128 * X / s := by
  have hh := scaledStretch_rectangle_norm_le hδ hδ1 hQ hR hangle hX hY hYX hv
  have hraw : ‖stretch δ Q o v - stretch δ Q o z‖ ≤ 128 * X := by
    have heq : stretch δ Q o v - stretch δ Q o z = stretch δ Q 0 v - stretch δ Q 0 z := by
      rw [stretch_sub, stretch_sub]
    rw [heq]
    simp only [scaledStretch, rescale, sub_zero, ← smul_sub, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by norm_num : (0 : ℝ) < 128⁻¹)] at hh
    exact (inv_mul_le_iff₀ (by norm_num : (0 : ℝ) < 128)).mp hh
  calc
    _ = s⁻¹ * ‖stretch δ Q o v - stretch δ Q o z‖ := by
      simp only [anisotropicCoordinates, ← smul_sub, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hs)]
    _ ≤ s⁻¹ * (128 * X) := mul_le_mul_of_nonneg_left hraw (inv_pos.mpr hs).le
    _ = _ := by ring

lemma complex_half_grid_close {u v : ℂ} (h : ‖u - v‖ ≤ 256) :
    |⌊u.re / 2⌋ - ⌊v.re / 2⌋| ≤ (128 : ℤ) ∧ |⌊u.im / 2⌋ - ⌊v.im / 2⌋| ≤ (128 : ℤ) := by
  have hf (x y : ℝ) (hxy : |x - y| ≤ 256) : |⌊x / 2⌋ - ⌊y / 2⌋| ≤ (128 : ℤ) := by
    have hreal : |x / 2 - y / 2| ≤ (128 : ℝ) := by
      rw [← sub_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr (by norm_num; exact hxy)
    have hh := mem_Icc.mp (floor_mem_integer_neighbors 128 hreal)
    rw [abs_le]
    constructor <;> omega
  have hre : |u.re - v.re| ≤ 256 := by
    simpa only [Complex.sub_re] using (Complex.abs_re_le_norm (u - v)).trans h
  have him : |u.im - v.im| ≤ 256 := by
    simpa only [Complex.sub_im] using (Complex.abs_im_le_norm (u - v)).trans h
  exact ⟨hf _ _ hre, hf _ _ him⟩

/-- A fine aperture determines only a fixed number of canonical coarse
cells. Time is transported to the actual coarse anchor, and both columns
are compared as uncertainty rectangles with no restriction on their centers. -/
lemma coarsePhaseGrid_recovery {ρ b d e t r c₀ c : ℝ} {Q R V A z w : ℂ}
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hd : 0 ≤ d) (hde : d ≤ e) (hrt : r ≤ t)
    (hQ : ‖Q‖ = 1) (hR : ‖R‖ = 1) (hangle : |(R * star Q).im| ≤ 48 * ρ ^ d)
    (htime : |c₀ - c| ≤ ρ ^ r)
    (hv : InRectangle V z R (ρ ^ b) (ρ ^ (b + e)))
    (hp : InRectangle (A + c • V) w R (ρ ^ (b + t)) (ρ ^ (b + e + t))) :
    ∀ k, |coarsePhaseGrid ρ b d r c₀ Q V A k -
      coarsePhaseGrid ρ b d r c₀ Q z (w - c • z) k| ≤ (128 : ℤ) := by
  have hδ := Real.rpow_pos_of_pos hρ d
  have hδ1 := Real.rpow_le_one hρ.le hρ1 hd
  have he : ρ ^ e ≤ ρ ^ d := Real.rpow_le_rpow_of_exponent_ge hρ hρ1 hde
  have hvel := anisotropicCoordinates_difference_norm_le (o := 0) (Real.rpow_pos_of_pos hρ b)
    hδ hδ1 hQ hR hangle (Real.rpow_pos_of_pos hρ b).le (Real.rpow_pos_of_pos hρ (b + e)).le
    (by rw [Real.rpow_add hρ]; exact mul_le_mul_of_nonneg_left he (Real.rpow_pos_of_pos hρ b).le) hv
  have hvel' : ‖anisotropicCoordinates (ρ ^ b) (ρ ^ d) Q 0 V -
      anisotropicCoordinates (ρ ^ b) (ρ ^ d) Q 0 z‖ ≤ 256 := by
    have hh : 128 * ρ ^ b / ρ ^ b = (128 : ℝ) := mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos hρ b).ne'
    exact (hvel.trans_eq hh).trans (by norm_num)
  have hp' : InRectangle (A + c • V) w R (ρ ^ b * ρ ^ r) (ρ ^ (b + e) * ρ ^ r) := by
    constructor
    · rw [← Real.rpow_add hρ]
      exact hp.1.trans (Real.rpow_le_rpow_of_exponent_ge hρ hρ1 (by linarith only [hrt]))
    · rw [← Real.rpow_add hρ]
      exact hp.2.trans (Real.rpow_le_rpow_of_exponent_ge hρ hρ1 (by linarith only [hrt]))
  have hshift := rectangle_shift_time htime hv hp'
  have hpos := anisotropicCoordinates_difference_norm_le (s := ρ ^ (b + r))
    (o := 0) (Real.rpow_pos_of_pos hρ (b + r)) hδ hδ1 hQ hR hangle
    (by positivity) (by positivity)
    (show 2 * (ρ ^ (b + e) * ρ ^ r) ≤ 2 * (ρ ^ b * ρ ^ r) * ρ ^ d by
      rw [Real.rpow_add hρ]
      nlinarith only [mul_le_mul_of_nonneg_left he
        (mul_nonneg (Real.rpow_pos_of_pos hρ b).le (Real.rpow_pos_of_pos hρ r).le)]) hshift
  have hpos' : ‖anisotropicCoordinates (ρ ^ (b + r)) (ρ ^ d) Q 0 (A + c₀ • V) -
      anisotropicCoordinates (ρ ^ (b + r)) (ρ ^ d) Q 0 (w - c • z + c₀ • z)‖ ≤ 256 := by
    have hc : w + (c₀ - c) • z = w - c • z + c₀ • z := by rw [sub_smul]; abel
    rw [hc] at hpos
    have hh : 128 * (2 * (ρ ^ b * ρ ^ r)) / ρ ^ (b + r) = (256 : ℝ) := by
      rw [Real.rpow_add hρ]
      field_simp
      <;> ring
    exact hpos.trans_eq hh
  have hVgrid := complex_half_grid_close hvel'
  have hXgrid := complex_half_grid_close hpos'
  intro k
  fin_cases k
  · exact hVgrid.1
  · exact hVgrid.2
  · exact hXgrid.1
  · exact hXgrid.2

section FiniteLaw

variable {Ω I P G : Type*} [Fintype Ω] [Nonempty Ω] [Fintype I] [Fintype P] [Fintype G]
  [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  [MeasurableSpace I] [MeasurableSingletonClass I]
  [MeasurableSpace P] [MeasurableSingletonClass P]
  [MeasurableSpace G] [MeasurableSingletonClass G]

/-- An actual fine observation predicts the entire canonical coarse label
with fixed entropy cost. Its retained prefix is charged at zero cost; no
bound on the prefix alphabet or cell masses is used. -/
theorem coarsePhysicalTag_entropy_le (μ : Measure Ω) [IsProbabilityMeasure μ]
    {ρ b d e t r : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hd : 0 ≤ d) (hde : d ≤ e) (hrt : r ≤ t)
    (particle : Ω → I) (pre : Ω → P) (fine : Ω → G) (knownPre : G → P)
    (V A : I → ℂ) (time : P → ℝ) (frame : P → ℂ)
    (c : G → ℝ) (R z w : G → ℂ) (hframe : ∀ p, ‖frame p‖ = 1) (hR : ∀ g, ‖R g‖ = 1)
    (hpre : pre =ᵐ[μ] knownPre ∘ fine)
    (htime : ∀ g, |time (knownPre g) - c g| ≤ ρ ^ r)
    (hangle : ∀ g, |(R g * star (frame (knownPre g))).im| ≤ 48 * ρ ^ d)
    (hcompat : ∀ᵐ ω ∂μ,
      InRectangle (V (particle ω)) (z (fine ω)) (R (fine ω)) (ρ ^ b) (ρ ^ (b + e)) ∧
      InRectangle (A (particle ω) + c (fine ω) • V (particle ω)) (w (fine ω)) (R (fine ω))
        (ρ ^ (b + t)) (ρ ^ (b + e + t))) :
    conditional μ (coarsePhysicalTag ρ b d r particle pre V A time frame) fine ≤
      Real.log ((257 ^ 4 : ℕ) : ℝ) := by
  letI : Nonempty ↑(univ.image (coarsePhysicalCode ρ b d r particle pre V A time frame)) :=
    ⟨coarsePhysicalTag ρ b d r particle pre V A time frame (Classical.choice inferInstance)⟩
  apply conditional_le_prefixed_grid_ambiguity μ
    (coarsePhysicalTag ρ b d r particle pre V A time frame) fine Subtype.val
    (fun g => (knownPre g, coarsePhaseGrid ρ b d r (time (knownPre g)) (frame (knownPre g))
      (z g) (w g - c g • z g))) Subtype.val_injective 128
  filter_upwards [hpre, hcompat] with ω hω hc
  refine ⟨hω, ?_⟩
  change ∀ k, |coarsePhaseGrid ρ b d r (time (pre ω)) (frame (pre ω))
      (V (particle ω)) (A (particle ω)) k -
    coarsePhaseGrid ρ b d r (time (knownPre (fine ω))) (frame (knownPre (fine ω)))
      (z (fine ω)) (w (fine ω) - c (fine ω) • z (fine ω)) k| ≤ (128 : ℤ)
  change pre ω = knownPre (fine ω) at hω
  rw [hω]
  exact coarsePhaseGrid_recovery hρ hρ1 hd hde hrt (hframe _) (hR _) (hangle _) (htime _) hc.1 hc.2

end FiniteLaw

section PrefixEntropy

variable {Ω I C Θ : Type*} [Fintype Ω] [Nonempty Ω] [Fintype I] [Fintype C] [Fintype Θ]
  [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  [MeasurableSpace I] [MeasurableSingletonClass I]
  [MeasurableSpace C] [MeasurableSingletonClass C]
  [MeasurableSpace Θ] [MeasurableSingletonClass Θ]

/-- The particle-conditional entropy of the actual coarse observation is
at most the coarse-time entropy plus the orientation-prefix uncertainty. -/
theorem coarsePhysicalTag_orientation_entropy (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ρ b d r : ℝ) (particle : Ω → I) (pre : Ω → C × Θ) (V A : I → ℂ)
    (time : C × Θ → ℝ) (frame : C × Θ → ℂ) :
    conditional μ (coarsePhysicalTag ρ b d r particle pre V A time frame) particle ≤
      conditional μ (fun ω => (pre ω).1) particle +
        conditional μ (fun ω => (pre ω).2) (fun ω => ((pre ω).1, particle ω)) := by
  letI : DecidableEq (C × Θ) := fun a b => Classical.propDecidable (a = b)
  letI : Nonempty ↑(univ.image (coarsePhysicalCode ρ b d r particle pre V A time frame)) :=
    ⟨coarsePhysicalTag ρ b d r particle pre V A time frame (Classical.choice inferInstance)⟩
  have hz : conditional μ (coarsePhysicalTag ρ b d r particle pre V A time frame)
      (fun ω => ((pre ω).2, (pre ω).1, particle ω)) = 0 := by
    apply conditional_eq_zero_of_factorsThrough μ _ _ Measurable.of_discrete
    intro ω ω' h
    apply Subtype.ext
    simp only [Prod.mk.injEq] at h
    have hp : pre ω = pre ω' := Prod.ext h.2.1 h.1
    simp only [coarsePhysicalTag, coarsePhysicalCode, hp, h.2.2]
  have hh := coarse_label_entropy_le μ particle
    (coarsePhysicalTag ρ b d r particle pre V A time frame)
    (fun ω => (pre ω).1) (fun ω => (pre ω).2) (err := 0) (by rw [hz])
  simpa only [add_zero] using hh

end PrefixEntropy

end Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile
