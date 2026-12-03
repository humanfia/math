import Mathlib
import Submission.Obl.br3_projective_slice_estimate.Phase

/-!
# The projective change of variables

Adapted from x0049's lib candidate `Submission.Lib.BR3ProjectivePhase.Integral`
(o015, branch x0049, commit 3be9077; this tree's own code, written from the pinned
Mathlib API), specialized to the coordinates `s = 1/4 + 8c`, `Z = 8x` of `Phase.lean`.

A point of output space is written height-first as `(t, z')`. The projective
coordinates `(c, x)` correspond to `t = 1 / s(c)` and `z' = (8 / s(c)) x`.
-/

noncomputable section

namespace Submission.Obl.br3_projective_slice_estimate

open MeasureTheory Set
open scoped ENNReal

/-- The height `1 / s(c)` of the output point with projective coordinate `c`. -/
def projHeight (c : ℝ) : ℝ := (reciprocalHeight c)⁻¹

lemma projHeight_pos {c : ℝ} (hc : 0 ≤ c) : 0 < projHeight c := by
  unfold projHeight reciprocalHeight
  apply inv_pos.mpr
  linarith

lemma projHeight_hasDerivAt {c : ℝ} (hc : reciprocalHeight c ≠ 0) :
    HasDerivAt projHeight (-8 / (reciprocalHeight c) ^ 2) c := by
  have h1 : HasDerivAt reciprocalHeight 8 c := by
    unfold reciprocalHeight
    simpa using ((hasDerivAt_id c).const_mul (8 : ℝ)).const_add (1 / 4 : ℝ)
  have h2 := h1.inv hc
  unfold projHeight
  convert h2 using 1

lemma projHeight_injective : Function.Injective projHeight := by
  intro c c' h
  have he : reciprocalHeight c = reciprocalHeight c' := inv_injective h
  unfold reciprocalHeight at he
  linarith

theorem lintegral_dilate_plane (F : E2 → ℝ≥0∞) {a : ℝ} (ha : 0 < a) :
    (∫⁻ x, F x) = ENNReal.ofReal (a ^ 2) * ∫⁻ x, F (a • x) := by
  let e : E2 ≃ₜ E2 := Homeomorph.smul (Units.mk0 a ha.ne')
  have he : MeasurableEmbedding (fun x : E2 => a • x) :=
    e.toMeasurableEquiv.measurableEmbedding
  have hmap := he.lintegral_map F (μ := volume)
  rw [Measure.map_addHaar_smul volume ha.ne', show Module.finrank ℝ E2 = 2 by simp,
    lintegral_smul_measure, smul_eq_mul] at hmap
  have hc : ENNReal.ofReal (a ^ 2) * ENNReal.ofReal (|(a ^ 2)⁻¹|) = 1 := by
    rw [abs_of_nonneg (inv_nonneg.mpr (sq_nonneg a)),
      ← ENNReal.ofReal_mul (sq_nonneg a), mul_inv_cancel₀ (pow_ne_zero 2 ha.ne')]
    exact ENNReal.ofReal_one
  calc
    _ = (ENNReal.ofReal (a ^ 2) * ENNReal.ofReal (|(a ^ 2)⁻¹|)) * ∫⁻ x, F x := by
      rw [hc, one_mul]
    _ = _ := by rw [mul_assoc, hmap]

/-- Every relevant height lies in the image of the time strip. -/
theorem relevant_heights_mem_image {t : ℝ} (ht : t ∈ Icc (1 / 8 : ℝ) 2) :
    t ∈ projHeight '' Icc (0 : ℝ) 1 := by
  have ht₀ : 0 < t := lt_of_lt_of_le (by norm_num) ht.1
  refine ⟨(t⁻¹ - 1 / 4) / 8, ⟨?_, ?_⟩, ?_⟩
  · have hi : (1 / 2 : ℝ) ≤ t⁻¹ := by
      simpa only [one_div] using one_div_le_one_div_of_le ht₀ ht.2
    linarith
  · have hi : t⁻¹ ≤ 8 := by
      have := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 8) ht.1
      norm_num at this
      linarith
    linarith
  · unfold projHeight reciprocalHeight
    rw [show (1 / 4 : ℝ) + 8 * ((t⁻¹ - 1 / 4) / 8) = t⁻¹ by ring, inv_inv]

theorem projective_jacobian_le {c : ℝ} (hc : 0 ≤ c) :
    |(-8) / (reciprocalHeight c) ^ 2| * (8 * projHeight c) ^ 2 ≤ 131072 := by
  have hS : 0 < reciprocalHeight c := by unfold reciprocalHeight; linarith
  have hh : 0 ≤ projHeight c := (projHeight_pos hc).le
  have hh₄ : projHeight c ≤ 4 := by
    unfold projHeight
    apply (inv_le_comm₀ hS (by norm_num)).mpr
    unfold reciprocalHeight
    linarith
  have heq : |(-8) / (reciprocalHeight c) ^ 2| * (8 * projHeight c) ^ 2 =
      512 * projHeight c ^ 4 := by
    rw [abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 8), abs_of_pos (pow_pos hS 2)]
    dsimp only [projHeight]
    field_simp
    norm_num
  rw [heq]
  calc
    _ ≤ 512 * (4 : ℝ) ^ 4 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hh hh₄ 4) (by norm_num)
    _ = _ := by norm_num

/-- The output integral in height-first physical coordinates is bounded by a fixed
multiple of the integral in the projective coordinates. No measurability is needed. -/
theorem lintegral_projective_le
    (F : ℝ → E2 → ℝ≥0∞) (hF : ∀ t, t ∉ Icc (1 / 8 : ℝ) 2 → ∀ x, F t x = 0) :
    (∫⁻ t, ∫⁻ x, F t x) ≤
      ENNReal.ofReal 131072 *
        ∫⁻ c, ∫⁻ x, F (projHeight c) ((8 * projHeight c) • x) := by
  let H := fun t => ∫⁻ x, F t x
  have hsupp : Function.support H ⊆ projHeight '' Icc (0 : ℝ) 1 := by
    intro t ht
    by_cases hmem : t ∈ Icc (1 / 8 : ℝ) 2
    · exact relevant_heights_mem_image hmem
    · have hz : H t = 0 := by simp only [H, hF t hmem, lintegral_zero]
      exact (ht hz).elim
  have hderiv : ∀ c ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt projHeight ((-8) / (reciprocalHeight c) ^ 2) (Icc 0 1) c := by
    intro c hc
    have hS : reciprocalHeight c ≠ 0 := by
      unfold reciprocalHeight; linarith [hc.1]
    exact (projHeight_hasDerivAt hS).hasDerivWithinAt
  calc
    (∫⁻ t, H t) = ∫⁻ t in projHeight '' Icc (0 : ℝ) 1, H t :=
      (setLIntegral_eq_of_support_subset hsupp).symm
    _ = ∫⁻ c in Icc (0 : ℝ) 1,
        ENNReal.ofReal (|(-8) / (reciprocalHeight c) ^ 2|) * H (projHeight c) :=
      lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Icc hderiv
        projHeight_injective.injOn H
    _ = ∫⁻ c in Icc (0 : ℝ) 1,
        ENNReal.ofReal (|(-8) / (reciprocalHeight c) ^ 2| * (8 * projHeight c) ^ 2) *
          ∫⁻ x, F (projHeight c) ((8 * projHeight c) • x) := by
      apply setLIntegral_congr_fun measurableSet_Icc
      intro c hc
      dsimp only
      have hch : 0 < projHeight c := projHeight_pos hc.1
      rw [show H (projHeight c) = ENNReal.ofReal ((8 * projHeight c) ^ 2) *
          ∫⁻ x, F (projHeight c) ((8 * projHeight c) • x) from
            lintegral_dilate_plane _ (mul_pos (by norm_num) hch),
        ENNReal.ofReal_mul (abs_nonneg _), mul_assoc]
    _ ≤ ∫⁻ c in Icc (0 : ℝ) 1, ENNReal.ofReal 131072 *
        ∫⁻ x, F (projHeight c) ((8 * projHeight c) • x) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Icc] with c hc
      exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (projective_jacobian_le hc.1)) _
    _ = ENNReal.ofReal 131072 *
        ∫⁻ c in Icc (0 : ℝ) 1, ∫⁻ x, F (projHeight c) ((8 * projHeight c) • x) :=
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ _ := by
      exact mul_le_mul_right (setLIntegral_le_lintegral _ _) _

/-- Projective coordinates `(c, x)` to height-first physical coordinates `(t, z')`. -/
def projCoords (q : ℝ × E2) : ℝ × E2 := (projHeight q.1, (8 * projHeight q.1) • q.2)

theorem measurable_projCoords : Measurable projCoords := by
  have hh : Measurable projHeight := by
    unfold projHeight reciprocalHeight
    exact (measurable_const.add (measurable_const.mul measurable_id)).inv
  exact (hh.comp measurable_fst).prodMk
    ((measurable_const.mul (hh.comp measurable_fst)).smul measurable_snd)

/-- A norm comparison without fractional powers in the constant. -/
theorem eLpNorm_three_projective_le
    (F : ℝ × E2 → ℂ) (hFm : StronglyMeasurable F)
    (hF : ∀ q, q.1 ∉ Icc (1 / 8 : ℝ) 2 → F q = 0) :
    eLpNorm F 3 volume ≤ ENNReal.ofReal 131073 * eLpNorm (F ∘ projCoords) 3 volume := by
  have hTm : StronglyMeasurable (F ∘ projCoords) := hFm.comp_measurable measurable_projCoords
  have hp (G : ℝ × E2 → ℂ) (hG : StronglyMeasurable G) :
      eLpNorm G 3 volume ^ 3 = ∫⁻ q, ‖G q‖ₑ ^ 3 := by
    simpa using eLpNorm_nnreal_pow_eq_lintegral (p := 3) (by norm_num) hG.aestronglyMeasurable
  apply (ENNReal.pow_le_pow_left_iff (n := 3) (by decide)).mp
  rw [hp F hFm, mul_pow, hp (F ∘ projCoords) hTm]
  have hC : ENNReal.ofReal 131072 ≤ ENNReal.ofReal 131073 ^ 3 := by
    rw [← ENNReal.ofReal_pow (by norm_num)]
    apply ENNReal.ofReal_le_ofReal
    norm_num
  calc
    (∫⁻ q : ℝ × E2, ‖F q‖ₑ ^ 3) = ∫⁻ t, ∫⁻ x, ‖F (t, x)‖ₑ ^ 3 :=
      lintegral_prod _ ((hFm.measurable.enorm).pow_const (3 : ℕ)).aemeasurable
    _ ≤ ENNReal.ofReal 131072 *
        ∫⁻ c, ∫⁻ x, ‖F (projCoords (c, x))‖ₑ ^ 3 := by
      apply lintegral_projective_le
      intro t ht x
      simp only [hF (t, x) ht, enorm_zero, zero_pow (by decide : 3 ≠ 0)]
    _ = ENNReal.ofReal 131072 * ∫⁻ q, ‖(F ∘ projCoords) q‖ₑ ^ 3 := by
      congr 1
      exact (lintegral_prod _ ((hTm.measurable.enorm).pow_const (3 : ℕ)).aemeasurable).symm
    _ ≤ _ := mul_le_mul_left hC _

end Submission.Obl.br3_projective_slice_estimate
