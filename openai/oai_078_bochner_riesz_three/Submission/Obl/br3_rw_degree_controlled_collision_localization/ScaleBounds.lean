/- o190/x0699: the power reserves `ZoomBounds` (x0693's ScaleInterface.lean) at
every sufficiently small zoom precision `h`, from the source tolerance
`h ^ ε ≤ ρ ^ η` alone. -/
import Submission.Obl.br3_rw_degree_controlled_collision_localization.ScaleInterface

set_option autoImplicit false

namespace Submission.Obl.br3_rw_degree_controlled_collision_localization

/-- `h ^ (k ε) = (h ^ ε) ^ k`. -/
theorem rpow_natMul_eq {h ε : ℝ} (hh : 0 < h) (k : ℕ) :
    h ^ ((k : ℝ) * ε) = (h ^ ε) ^ k := by
  rw [mul_comm, Real.rpow_mul hh.le, Real.rpow_natCast]

theorem rpow_add_natMul_eq {h s ε : ℝ} (hh : 0 < h) (k : ℕ) :
    h ^ (s + (k : ℝ) * ε) = h ^ s * (h ^ ε) ^ k := by
  rw [Real.rpow_add hh, rpow_natMul_eq hh]

theorem rpow_neg_natMul_eq {h ε : ℝ} (hh : 0 < h) (k : ℕ) :
    h ^ (-((k : ℝ) * ε)) = ((h ^ ε) ^ k)⁻¹ := by
  rw [Real.rpow_neg hh.le, rpow_natMul_eq hh]

/-- The reserves follow from one small power of `h` and `h ≤ 2⁻²⁰`. -/
theorem zoomBounds_of_small {ρ η h s ε : ℝ} (hρ : 0 < ρ) (hh : 0 < h)
    (hs : 0 ≤ s) (hε : 0 < ε) (hsrc : h ^ ε ≤ ρ ^ η)
    (hsmall : 100000000 * h ^ ε ≤ 1) (hh20 : h ≤ (1 / 2) ^ 20) :
    ZoomBounds ρ η h s ε := by
  set u : ℝ := h ^ ε with hudef
  have hu : 0 < u := Real.rpow_pos_of_pos hh ε
  have hu1 : u ≤ 1 / 100000000 := by linarith
  have hu1' : u ≤ 1 := by linarith
  have hX : ρ ^ (-η) ≤ u⁻¹ := by
    rw [Real.rpow_neg hρ.le]
    exact inv_anti₀ hu hsrc
  have hX0 : 0 ≤ ρ ^ (-η) := Real.rpow_nonneg hρ.le _
  have hX2 : ρ ^ (-2 * η) ≤ (u ^ 2)⁻¹ := by
    have he : ρ ^ (-2 * η) = ρ ^ (-η) * ρ ^ (-η) := by
      rw [← Real.rpow_add hρ]
      congr 1
      ring
    rw [he, pow_two, mul_inv]
    exact mul_le_mul hX hX hX0 (inv_nonneg.mpr hu.le)
  have hv : 0 ≤ h ^ s := Real.rpow_nonneg hh.le s
  have hh1 : h ≤ 1 := hh20.trans (by norm_num)
  have hδ : 0 < h / 2 := by positivity
  -- `(h / 2) ^ (-20 ε)` dominates `h ^ (-20 ε)`
  have hδneg : (u ^ 20)⁻¹ ≤ (h / 2) ^ (-20 * ε) := by
    have h1 : h ^ (-20 * ε) ≤ (h / 2) ^ (-20 * ε) :=
      Real.rpow_le_rpow_of_nonpos hδ (by linarith) (by nlinarith)
    have h2 : h ^ (-20 * ε) = (u ^ 20)⁻¹ := by
      rw [show -20 * ε = -(((20 : ℕ) : ℝ) * ε) by push_cast; ring, rpow_neg_natMul_eq hh]
    rw [← h2]
    exact h1
  -- powers of `u`
  have hpow (k : ℕ) (hk : 1 ≤ k) : u ^ k ≤ u := by
    calc
      u ^ k ≤ u ^ 1 := pow_le_pow_of_le_one hu.le hu1' hk
      _ = u := pow_one u
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- collision
    rw [show s + 2 * ε = s + ((2 : ℕ) : ℝ) * ε by push_cast; ring,
      show s + 4 * ε = s + ((4 : ℕ) : ℝ) * ε by push_cast; ring,
      show s + ε = s + ((1 : ℕ) : ℝ) * ε by push_cast; ring,
      rpow_add_natMul_eq hh, rpow_add_natMul_eq hh, rpow_add_natMul_eq hh]
    have h8 : 8 * ρ ^ (-η) * (h ^ s * u ^ 4) ≤ 8 * u⁻¹ * (h ^ s * u ^ 4) := by
      gcongr
    have he : u⁻¹ * u ^ 4 = u ^ 3 := by
      field_simp
    have h8' : 8 * u⁻¹ * (h ^ s * u ^ 4) = 8 * h ^ s * u ^ 3 := by
      calc
        8 * u⁻¹ * (h ^ s * u ^ 4) = 8 * h ^ s * (u⁻¹ * u ^ 4) := by ring
        _ = 8 * h ^ s * u ^ 3 := by rw [he]
    have hcore : u ^ 2 + 8 * u ^ 3 ≤ u := by
      nlinarith [pow_pos hu 2, pow_pos hu 3]
    nlinarith [mul_le_mul_of_nonneg_left hcore hv]
  · -- light
    rw [show 10 * ε = ((10 : ℕ) : ℝ) * ε by push_cast; ring,
      show 4 * ε = ((4 : ℕ) : ℝ) * ε by push_cast; ring,
      rpow_natMul_eq hh, rpow_natMul_eq hh]
    have h1 : 50000 * ρ ^ (-η) * u ^ 10 ≤ 50000 * u⁻¹ * u ^ 10 := by gcongr
    have he : u⁻¹ * u ^ 10 = u ^ 4 * u ^ 5 := by
      field_simp
    have h5 : u ^ 5 ≤ u := hpow 5 (by norm_num)
    have h4 : 0 ≤ u ^ 4 := by positivity
    calc
      50000 * ρ ^ (-η) * u ^ 10 ≤ 50000 * u⁻¹ * u ^ 10 := h1
      _ = 50000 * (u ^ 4 * u ^ 5) := by rw [mul_assoc, he]
      _ ≤ 50000 * (u ^ 4 * u) := by gcongr
      _ ≤ u ^ 4 / 2 := by nlinarith
  · -- row
    rw [show 3 * ε = ((3 : ℕ) : ℝ) * ε by push_cast; ring, rpow_natMul_eq hh]
    have h1 : 288 * ρ ^ (-η) * u ^ 3 ≤ 288 * u⁻¹ * u ^ 3 := by gcongr
    have he : u⁻¹ * u ^ 3 = u ^ 2 := by
      field_simp
    have h2 : u ^ 2 ≤ u := hpow 2 (by norm_num)
    calc
      288 * ρ ^ (-η) * u ^ 3 ≤ 288 * u⁻¹ * u ^ 3 := h1
      _ = 288 * u ^ 2 := by rw [mul_assoc, he]
      _ ≤ 1 := by nlinarith
  · -- points
    linarith
  · -- point_upper
    refine le_trans ?_ hδneg
    rw [show -6 * ε = -(((6 : ℕ) : ℝ) * ε) by push_cast; ring, rpow_neg_natMul_eq hh]
    have h1 : 16 * ρ ^ (-η) * (u ^ 6)⁻¹ ≤ 16 * u⁻¹ * (u ^ 6)⁻¹ := by gcongr
    refine h1.trans ?_
    rw [show 16 * u⁻¹ * (u ^ 6)⁻¹ = 16 * u ^ 13 * (u ^ 20)⁻¹ by field_simp]
    have h13 : u ^ 13 ≤ u := hpow 13 (by norm_num)
    have hinv : 0 ≤ (u ^ 20)⁻¹ := by positivity
    nlinarith [mul_le_mul_of_nonneg_right h13 hinv]
  · -- line_upper
    refine le_trans ?_ hδneg
    rw [show -17 * ε = -(((17 : ℕ) : ℝ) * ε) by push_cast; ring, rpow_neg_natMul_eq hh]
    have h1 : 32 * ρ ^ (-η) * (u ^ 17)⁻¹ ≤ 32 * u⁻¹ * (u ^ 17)⁻¹ := by gcongr
    refine h1.trans ?_
    rw [show 32 * u⁻¹ * (u ^ 17)⁻¹ = 32 * u ^ 2 * (u ^ 20)⁻¹ by field_simp]
    have h2 : u ^ 2 ≤ u := hpow 2 (by norm_num)
    have hinv : 0 ≤ (u ^ 20)⁻¹ := by positivity
    nlinarith [mul_le_mul_of_nonneg_right h2 hinv]
  · -- point_cover
    refine le_trans ?_ hδneg
    have h1 : 100 * ρ ^ (-2 * η) ≤ 100 * (u ^ 2)⁻¹ := by gcongr
    refine h1.trans ?_
    rw [show 100 * (u ^ 2)⁻¹ = 100 * u ^ 18 * (u ^ 20)⁻¹ by field_simp]
    have h18 : u ^ 18 ≤ u := hpow 18 (by norm_num)
    have hinv : 0 ≤ (u ^ 20)⁻¹ := by positivity
    nlinarith [mul_le_mul_of_nonneg_right h18 hinv]
  · -- line_cover
    refine le_trans ?_ hδneg
    have h1 : 608400 * ρ ^ (-η) ≤ 608400 * u⁻¹ := by gcongr
    refine h1.trans ?_
    rw [show 608400 * u⁻¹ = 608400 * u ^ 19 * (u ^ 20)⁻¹ by field_simp]
    have h19 : u ^ 19 ≤ u := hpow 19 (by norm_num)
    have hinv : 0 ≤ (u ^ 20)⁻¹ := by positivity
    nlinarith [mul_le_mul_of_nonneg_right h19 hinv]
  · -- retention
    have hsplit : h ^ (21 * ε) = h ^ (20 * ε) * u := by
      rw [hudef, ← Real.rpow_add hh]
      congr 1
      ring
    have hδpow : (h / 2) ^ (20 * ε) = h ^ (20 * ε) * ((1 / 2) ^ 20) ^ ε := by
      rw [div_eq_mul_one_div h 2, Real.mul_rpow hh.le (by norm_num),
        ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      congr 2
    rw [hsplit, hδpow]
    apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hh.le _)
    exact Real.rpow_le_rpow hh.le hh20 hε.le
  · -- support
    have h1 : (h / 2) ^ (s + 100 * ε) ≤ h ^ (s + 100 * ε) :=
      Real.rpow_le_rpow hδ.le (by linarith) (by positivity)
    have e100 : h ^ (s + 100 * ε) = h ^ s * u ^ 100 := by
      rw [show s + 100 * ε = s + ((100 : ℕ) : ℝ) * ε by push_cast; ring,
        rpow_add_natMul_eq hh]
    have e2 : h ^ (s + 2 * ε) = h ^ s * u ^ 2 := by
      rw [show s + 2 * ε = s + ((2 : ℕ) : ℝ) * ε by push_cast; ring,
        rpow_add_natMul_eq hh]
    have h100 : u ^ 100 ≤ u ^ 2 * u := by
      rw [← pow_succ]
      exact pow_le_pow_of_le_one hu.le hu1' (by norm_num)
    have hu2 : 0 ≤ u ^ 2 := by positivity
    calc
      3 * (h / 2) ^ (s + 100 * ε) ≤ 3 * h ^ (s + 100 * ε) := by linarith
      _ = 3 * (h ^ s * u ^ 100) := by rw [e100]
      _ ≤ 3 * (h ^ s * (u ^ 2 * u)) := by gcongr
      _ ≤ h ^ s * u ^ 2 := by nlinarith [mul_nonneg hv hu2]
      _ = h ^ (s + 2 * ε) := e2.symm

/-- One cap `D` for all reserves, chosen after `s` and `ε` only. -/
theorem exists_zoomBounds {s ε : ℝ} (hs : 0 ≤ s) (hε : 0 < ε) :
    ∃ D : ℝ, 0 < D ∧ ∀ ρ η h : ℝ, 0 < ρ → 0 < h → h < D → h ^ ε ≤ ρ ^ η →
      ZoomBounds ρ η h s ε := by
  obtain ⟨D₀, hD₀, hsmall⟩ :=
    Submission.Lib.BR3AffineGain.SamplingCore.exists_small_power
      (t := ε) (C := 100000000) hε (by norm_num)
  refine ⟨min D₀ ((1 / 2) ^ 20), lt_min hD₀ (by norm_num), ?_⟩
  intro ρ η h hρ hh hhD hsrc
  exact zoomBounds_of_small hρ hh hs hε hsrc
    (hsmall h hh (hhD.trans_le (min_le_left _ _)))
    (hhD.trans_le (min_le_right _ _)).le

end Submission.Obl.br3_rw_degree_controlled_collision_localization
