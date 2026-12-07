import Submission.Obl.br3_affine_block_law_closure_rules.ProjectiveGeometry
import Submission.Lib.BR3TwoSided.Packing

namespace Submission.Obl.br3_affine_block_law_closure_rules

open Finset Submission.Obl.br3_isotropic_uniform_rate_gap

theorem inverse_dist_le_one {a b : ℝ} (ha : 1 ≤ |a|) (hb : 1 ≤ |b|) :
    |a⁻¹ - b⁻¹| ≤ |a - b| := by
  have ha0 : a ≠ 0 := abs_pos.mp (by linarith : 0 < |a|)
  have hb0 : b ≠ 0 := abs_pos.mp (by linarith : 0 < |b|)
  have heq : a⁻¹ - b⁻¹ = (b - a) / (a * b) := by field_simp
  rw [heq, abs_div, abs_mul, abs_sub_comm]
  apply (div_le_iff₀ (mul_pos (abs_pos.mpr ha0) (abs_pos.mpr hb0))).mpr
  have hden : (1 : ℝ) ≤ |a| * |b| := by nlinarith
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hden (abs_nonneg (a - b))

theorem canonical_scalar_close_of_chart_eq {a b a' b' : ℝ}
    (ha : a ≠ 0) (ha' : a' ≠ 0)
    (hc : (projectiveDirection a b).chart = (projectiveDirection a' b').chart) :
    |(projectiveDirection a b).value - (projectiveDirection a' b').value| ≤
      |b / a - b' / a'| := by
  by_cases h : |b| ≤ |a|
  · by_cases h' : |b'| ≤ |a'|
    · simp only [projectiveDirection, dite_eq_left h, dite_eq_left h']
      exact le_rfl
    · simp only [projectiveDirection, dite_eq_left h, dite_eq_right h', Bool.false_eq_true] at hc
  · by_cases h' : |b'| ≤ |a'|
    · simp only [projectiveDirection, dite_eq_right h, dite_eq_left h', Bool.true_eq_false] at hc
    · have hw : 1 ≤ |b / a| := by
        rw [abs_div, one_le_div (abs_pos.mpr ha)]
        exact (not_le.mp h).le
      have hw' : 1 ≤ |b' / a'| := by
        rw [abs_div, one_le_div (abs_pos.mpr ha')]
        exact (not_le.mp h').le
      have hdist := inverse_dist_le_one hw hw'
      simpa only [projectiveDirection, dite_eq_right h, dite_eq_right h', inv_div] using hdist

/-- Coarse projective codes of a set whose scalar chart values have small
diameter cost only its diameter divided by the dyadic mesh, plus a constant. -/
theorem projective_code_card {Ω : Type*} (S : Finset Ω) (D : Ω → ProjectiveDirection)
    (b : ℕ) {R : ℝ} (hR : 0 ≤ R)
    (hclose : ∀ a ∈ S, ∀ a' ∈ S, (D a).chart = (D a').chart →
      |(D a).value - (D a').value| ≤ R) :
    ((S.image (fun a => ProjectiveDirection.dyadicCode b (D a))).card : ℝ) ≤
      4 * R * (2 : ℝ) ^ b + 4 := by
  classical
  let f := fun a => ProjectiveDirection.dyadicCode b (D a)
  let sq := fun q : Bool => S.filter (fun a => (D a).chart = q)
  have hbound (q : Bool) : (((sq q).image f).card : ℝ) ≤ 2 * R * (2 : ℝ) ^ b + 2 := by
    by_cases hne : (sq q).Nonempty
    · obtain ⟨a₀, ha₀⟩ := hne
      let g := fun a => scalarPrefix 2 b (D a).value
      have hinj : Set.InjOn (fun c : ProjectiveDirection.Code b => c.2.1) ((sq q).image f) := by
        intro c hc c' hc' hv
        obtain ⟨a, ha, rfl⟩ := mem_image.mp hc
        obtain ⟨a', ha', rfl⟩ := mem_image.mp hc'
        apply Prod.ext
        · exact (mem_filter.mp ha).2.trans (mem_filter.mp ha').2.symm
        · exact Subtype.ext hv
      have hcardeq : ((sq q).image f).card = ((sq q).image g).card := by
        have h := card_image_of_injOn hinj
        simpa only [image_image, Function.comp_def, f, g, ProjectiveDirection.dyadicCode] using h.symm
      have hsub : (sq q).image g ⊆
          Icc ⌊(2 : ℝ) ^ b * ((D a₀).value - R)⌋ ⌊(2 : ℝ) ^ b * ((D a₀).value + R)⌋ := by
        intro v hv
        obtain ⟨a, ha, rfl⟩ := mem_image.mp hv
        have hd := hclose a (mem_filter.mp ha).1 a₀ (mem_filter.mp ha₀).1
          ((mem_filter.mp ha).2.trans (mem_filter.mp ha₀).2.symm)
        obtain ⟨hlo, hhi⟩ := abs_le.mp hd
        apply mem_Icc.mpr
        constructor
        · exact Int.floor_le_floor (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
        · exact Int.floor_le_floor (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
      have hfloor := Submission.Lib.BR3TwoSided.Packing.cast_card_Icc_floor_le
        (show (2 : ℝ) ^ b * ((D a₀).value - R) ≤ (2 : ℝ) ^ b * ((D a₀).value + R) by
          gcongr <;> linarith)
      rw [hcardeq]
      have hc : (((sq q).image g).card : ℝ) ≤
          (Icc ⌊(2 : ℝ) ^ b * ((D a₀).value - R)⌋ ⌊(2 : ℝ) ^ b * ((D a₀).value + R)⌋).card := by
        exact_mod_cast card_le_card hsub
      linarith
    · have hz : sq q = ∅ := not_nonempty_iff_eq_empty.mp hne
      rw [hz, image_empty, card_empty, Nat.cast_zero]
      positivity
  have hsub : S.image f ⊆ (sq false).image f ∪ (sq true).image f := by
    intro v hv
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hv
    cases h : (D a).chart with
    | false => exact mem_union_left _ (mem_image.mpr ⟨a, mem_filter.mpr ⟨ha, h⟩, rfl⟩)
    | true => exact mem_union_right _ (mem_image.mpr ⟨a, mem_filter.mpr ⟨ha, h⟩, rfl⟩)
  have hcard := (card_le_card hsub).trans (card_union_le _ _)
  have hc : ((S.image f).card : ℝ) ≤ (((sq false).image f).card : ℝ) +
      (((sq true).image f).card : ℝ) := by exact_mod_cast hcard
  linarith [hbound false, hbound true]

end Submission.Obl.br3_affine_block_law_closure_rules
