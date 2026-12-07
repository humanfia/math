import Submission.Obl.qsec_clean_polygon_geometry.Periodic
import Submission.Obl.qsec_clean_polygon_geometry.Corners

open LeanEval.KnotTheory.Quadrisecant
open Submission.Seed.Quadrisecant
open scoped RealInnerProductSpace

namespace Submission.Obl.qsec_clean_polygon_geometry

noncomputable def lineCorner (p u v : Space) (c t : ℝ) : Space :=
  if t ≤ c then p + (t - c) • u else p + (t - c) • v

lemma lineCorner_projection {p u v z : Space} {c μ x y : ℝ}
    (hu : μ ≤ ⟪z, u⟫) (hv : μ ≤ ⟪z, v⟫) (hxy : x ≤ y) :
    μ * (y - x) ≤ ⟪z, lineCorner p u v c y - lineCorner p u v c x⟫ := by
  by_cases hx : x ≤ c
  · by_cases hy : y ≤ c
    · simp only [lineCorner, hx, hy, ite_true, inner_sub_right, inner_add_right, inner_smul_right]
      nlinarith [mul_nonneg (sub_nonneg.mpr hxy) (sub_nonneg.mpr hu)]
    · simp only [lineCorner, hx, hy, ite_true, ite_false, inner_sub_right, inner_add_right, inner_smul_right]
      nlinarith [mul_nonneg (show 0 ≤ c - x by linarith) (sub_nonneg.mpr hu),
        mul_nonneg (show 0 ≤ y - c by linarith) (sub_nonneg.mpr hv)]
  · have hy : ¬ y ≤ c := by linarith
    simp only [lineCorner, hx, hy, ite_false, inner_sub_right, inner_add_right, inner_smul_right]
    nlinarith [mul_nonneg (sub_nonneg.mpr hxy) (sub_nonneg.mpr hv)]

lemma scaled_projection {v e : Space} {m d : ℝ} (hm : 0 ≤ m)
    (hd : 0 < d) (hdT : d ≤ period) (he : m ≤ ⟪v, e⟫) :
    m / period ≤ ⟪v, d⁻¹ • e⟫ := by
  rw [inner_smul_right, ← div_eq_inv_mul]
  apply (le_div_iff₀ hd).mpr
  calc
    m / period * d ≤ m / period * period :=
      mul_le_mul_of_nonneg_left hdT (div_nonneg hm period_pos.le)
    _ = m := div_mul_cancel₀ m period_pos.ne'
    _ ≤ ⟪v, e⟫ := he

lemma chord_right (r : ℝ → Space) (a b θ : ℝ) :
    chord r a b θ = r b + (θ - 1) • (r b - r a) := by
  simp only [chord, sub_smul, one_smul]; abel

lemma piece_eq_last {r : ℝ → Space} {δ a b q : ℝ} (hδ : 0 < δ)
    (hw : 2 * δ ≤ b - a) (hq : q ∈ Set.Icc (b - a - δ) (b - a)) :
    piece r δ a b q = chord r (b - δ) b ((q - (b - a - δ)) / δ) := by
  by_cases h₁ : q ≤ δ
  · have hqδ : q = δ := by linarith [hq.1]
    have hwδ : b - a - δ = δ := by linarith [hq.1]
    have hab : a + δ = b - δ := by linarith
    rw [piece, ite_eq_left h₁]
    simp only [hqδ, hwδ, sub_self, zero_div, div_self hδ.ne', chord_zero, chord_one, hab]
  · by_cases h₂ : q ≤ b - a - δ
    · have hqe : q = b - a - δ := le_antisymm h₂ hq.1
      rw [piece, ite_eq_right h₁, ite_eq_left h₂]
      simp only [hqe, sub_self, zero_div, chord_zero]
      congr 1; ring
    · simp only [piece, h₁, h₂, hq.2, ite_false, ite_true]

lemma curve_seam_formula {r : ℝ → Space} {δ a b q : ℝ} (hδ : 0 < δ)
    (hw : 2 * δ ≤ b - a) (hwT : b - a ≤ period - 2 * δ)
    (hq : q ∈ Set.Icc (-δ) δ) :
    curve r δ a b q = lineCorner (r a)
      ((period - (b - a))⁻¹ • (r a - r b))
      (δ⁻¹ • (r (a + δ) - r a)) 0 q := by
  have hwT' : b - a < period := by linarith
  have hδT : δ < period := by linarith
  have hden : period - (b - a) ≠ 0 := by linarith
  by_cases hq₀ : q ≤ 0
  · rcases hq₀.eq_or_lt with heq | hlt
    · subst q
      simp only [curve, phase_self ⟨le_rfl, period_pos⟩, piece_zero hδ, lineCorner,
        le_refl, ite_true, sub_self, zero_smul, add_zero]
    · rw [← curve_periodic r δ a b q,
        curve_eq_piece hδ hw hwT' ⟨by linarith [hq.1], by linarith⟩,
        piece_eq_long hδ hw (by linarith [hq.1]), chord_right]
      simp only [lineCorner, hq₀, ite_true, sub_zero, smul_smul]
      congr 1
      congr 1
      field_simp
      ring
  · rw [curve_eq_piece hδ hw hwT' ⟨by linarith, hq.2.trans hδT.le⟩]
    simp only [piece, hq.2, ite_true, lineCorner, hq₀, ite_false, sub_zero, chord,
      div_eq_mul_inv, smul_smul]

lemma curve_last_formula {r : ℝ → Space} {δ a b q : ℝ} (hδ : 0 < δ)
    (hw : 2 * δ ≤ b - a) (hwT : b - a ≤ period - 2 * δ)
    (hq : q ∈ Set.Icc (b - a - δ) (b - a + δ)) :
    curve r δ a b q = lineCorner (r b)
      (δ⁻¹ • (r b - r (b - δ)))
      ((period - (b - a))⁻¹ • (r a - r b)) (b - a) q := by
  have hwT' : b - a < period := by linarith
  rw [curve_eq_piece hδ hw hwT' ⟨by linarith [hq.1], by linarith [hq.2]⟩]
  by_cases hq₀ : q ≤ b - a
  · rw [piece_eq_last hδ hw ⟨hq.1, hq₀⟩, chord_right]
    simp only [lineCorner, hq₀, ite_true, smul_smul]
    congr 1
    congr 1
    field_simp
    ring
  · rw [piece_eq_long hδ hw (by linarith)]
    simp only [lineCorner, hq₀, ite_false, chord, div_eq_mul_inv, smul_smul]

lemma curve_long_formula {r : ℝ → Space} {δ a b q : ℝ} (hδ : 0 < δ)
    (hw : 2 * δ ≤ b - a) (hwT : b - a < period)
    (hq : q ∈ Set.Icc (b - a) period) :
    curve r δ a b q = r b + (q - (b - a)) •
      ((period - (b - a))⁻¹ • (r a - r b)) := by
  rw [curve_eq_piece hδ hw hwT ⟨by linarith [hq.1], hq.2⟩, piece_eq_long hδ hw hq.1]
  simp only [chord, div_eq_mul_inv, smul_smul]

lemma seam_projection {r : ℝ → Space} {δ a b m x y : ℝ} {v : Space}
    (hδ : 0 < δ) (hw : 2 * δ ≤ b - a) (hwT : b - a ≤ period - 2 * δ)
    (hm : 0 ≤ m) (he : m ≤ ⟪v, r (a + δ) - r a⟫) (hf : m ≤ ⟪v, r a - r b⟫)
    (hx : x ∈ Set.Icc (-δ) δ) (hy : y ∈ Set.Icc (-δ) δ) (hxy : x ≤ y) :
    (m / period) * (y - x) ≤ ⟪v, curve r δ a b y - curve r δ a b x⟫ := by
  rw [curve_seam_formula hδ hw hwT hx, curve_seam_formula hδ hw hwT hy]
  exact lineCorner_projection
    (scaled_projection hm (by linarith) (by linarith) hf)
    (scaled_projection hm hδ (by linarith) he) hxy

lemma last_projection {r : ℝ → Space} {δ a b m x y : ℝ} {v : Space}
    (hδ : 0 < δ) (hw : 2 * δ ≤ b - a) (hwT : b - a ≤ period - 2 * δ)
    (hm : 0 ≤ m) (he : m ≤ ⟪v, r b - r (b - δ)⟫) (hf : m ≤ ⟪v, r a - r b⟫)
    (hx : x ∈ Set.Icc (b - a - δ) (b - a + δ))
    (hy : y ∈ Set.Icc (b - a - δ) (b - a + δ)) (hxy : x ≤ y) :
    (m / period) * (y - x) ≤ ⟪v, curve r δ a b y - curve r δ a b x⟫ := by
  rw [curve_last_formula hδ hw hwT hx, curve_last_formula hδ hw hwT hy]
  exact lineCorner_projection
    (scaled_projection hm hδ (by linarith) he)
    (scaled_projection hm (by linarith) (by linarith) hf) hxy

lemma long_projection {r : ℝ → Space} {δ a b m x y : ℝ} {v : Space}
    (hδ : 0 < δ) (hw : 2 * δ ≤ b - a) (hwT : b - a < period)
    (hm : 0 ≤ m) (hf : m ≤ ⟪v, r a - r b⟫)
    (hx : x ∈ Set.Icc (b - a) period) (hy : y ∈ Set.Icc (b - a) period) (hxy : x ≤ y) :
    (m / period) * (y - x) ≤ ⟪v, curve r δ a b y - curve r δ a b x⟫ := by
  rw [curve_long_formula hδ hw hwT hx, curve_long_formula hδ hw hwT hy]
  simp only [inner_sub_right, inner_add_right, inner_smul_right]
  have h := scaled_projection hm (by linarith : 0 < period - (b - a))
    (by linarith : period - (b - a) ≤ period) hf
  rw [inner_smul_right, inner_sub_right] at h
  nlinarith [mul_nonneg (sub_nonneg.mpr hxy) (sub_nonneg.mpr h)]

end Submission.Obl.qsec_clean_polygon_geometry
