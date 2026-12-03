-- Adapted from this tree, o005, branch x0114, commit 32fccdccc43250452e958faf49984435e4ec4412, Submission/Obl/br3_ren_wang/GeneralWindowBudget.lean.
-- Original source attributions are retained below.
import Submission.Obl.br3_rw_epsilon_gain.GeneralBushWindowCounts

namespace Submission.Obl.br3_rw_epsilon_gain.GeneralBush

open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High

/-- The actual pin moment costs only its prescribed power in the window count. -/
theorem windowCountConstant_le_power {r s ε ε₀ ℓ ν L : ℝ}
    (hr : 0 < r) (hr1 : r ≤ 1) (hs1 : s ≤ 1) (hε : 0 ≤ ε)
    (hL : L ≤ r ^ (-(2 * s) - ε₀)) :
    windowCountConstant r s ε (r ^ ℓ) (r ^ (-ν)) L ≤
      (5200 * nearTubeConst) * r ^ (-(8 * ε + 2 * s + ε₀ + ℓ * s + ν)) := by
  have hCn := nearTubeConst_pos
  have hq : quadConst r s ε (r ^ (-ε)) (r ^ ℓ) ≤
      5200 * r ^ (-3 * ε - 3 * ε - ℓ * s) :=
    tubeConst_le_power (η := ε) (k := ε) (ℓ := ℓ) hr hr1 hs1 hε
  have hq0 := quadConst_nonneg (s := s) (ε := ε) hr
    (Real.rpow_nonneg hr.le (-ε)) (Real.rpow_pos_of_pos hr ℓ)
  calc
    _ ≤ (r ^ (-ε)) ^ (2 : ℕ) *
        (quadConst r s ε (r ^ (-ε)) (r ^ ℓ) * r ^ (-(2 * s) - ε₀)) *
        (nearTubeConst * r ^ (-ν)) := by
      unfold windowCountConstant
      gcongr
    _ ≤ (r ^ (-ε)) ^ (2 : ℕ) *
        ((5200 * r ^ (-3 * ε - 3 * ε - ℓ * s)) * r ^ (-(2 * s) - ε₀)) *
        (nearTubeConst * r ^ (-ν)) := by
      gcongr
    _ = _ := by
      rw [← Real.rpow_mul_natCast hr.le]
      have he : -(8 * ε + 2 * s + ε₀ + ℓ * s + ν) =
          (-ε * (2 : ℕ)) + (-3 * ε - 3 * ε - ℓ * s) + (-(2 * s) - ε₀) + (-ν) := by
        push_cast
        ring
      rw [he, Real.rpow_add hr, Real.rpow_add hr, Real.rpow_add hr]
      ring

/-- All window constants, including the actual-moment replacements, fit an
arbitrarily small fine-scale loss before the palette is chosen. -/
theorem caseA_moment_constants_le_power {s σ : ℝ}
    (hs : 0 ≤ s) (hs1 : s ≤ 1) (hσ : 0 < σ) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ r₀ ≤ 1 ∧
      ∀ r : ℝ, 0 < r → r ≤ r₀ → ∀ ε ε₀ ℓ ν d κ L : ℝ, ∀ n : ℕ,
      0 ≤ ε → 0 ≤ ε₀ → 0 ≤ ℓ → 0 ≤ ν → 0 ≤ d → 0 ≤ κ →
      L ≤ r ^ (-(2 * s) - ε₀) → 8 / σ ≤ (n : ℝ) →
      26 * ε + ε₀ + ℓ * s + ν + 4 * d + κ ≤ σ / 2 →
      let Z := windowCountConstant r s ε (r ^ ℓ) (r ^ (-ν)) L
      max (max 27 (lineFrostmanConstant r s ε (r ^ ℓ) (r ^ (-ν)) L d (palBase r n)))
          (winK0J r s ε d Z) ≤ r ^ (-σ) ∧
        twoEndedConst r κ ε ≤ r ^ (-σ) ∧
        winC2 r s ε d Z * 2 ^ s ≤ r ^ (-σ) := by
  have hCn := nearTubeConst_pos
  have hAC : 0 < arcTubeConst := by unfold arcTubeConst; norm_num
  obtain ⟨r₁, hr₁, hr₁1, hline⟩ := lineFrostmanConstant_le_power hs1 hσ
  have hB := caseAPowerConst_bounds s
  have hB0 : 0 ≤ caseAPowerConst s := by linarith only [hB.1]
  obtain ⟨r₂, hr₂, hr₂1, hconst⟩ :=
    Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.exists_power_bound
      (caseAPowerConst s) (show 0 < σ / 2 by positivity)
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, (min_le_left _ _).trans hr₁1, ?_⟩
  intro r hr hsmall ε ε₀ ℓ ν d κ L n hε hε₀ hℓ hν hd hκ hL hn hloss
  dsimp only
  have hr1 : r ≤ 1 := (hsmall.trans (min_le_left _ _)).trans hr₁1
  have hconstant := hconst r hr (hsmall.trans (min_le_right _ _))
  have hproduct : r ^ (-(σ / 2)) * r ^ (-(σ / 2)) = r ^ (-σ) := by
    rw [← Real.rpow_add hr]
    congr 1
    ring
  have lift {C u : ℝ} (hC : 0 ≤ C) (hCB : C ≤ caseAPowerConst s) (hu : u ≤ σ / 2) :
      C * r ^ (-u) ≤ r ^ (-σ) := by
    calc
      _ ≤ caseAPowerConst s * r ^ (-(σ / 2)) :=
        mul_le_mul hCB (Real.rpow_le_rpow_of_exponent_ge hr hr1 (by linarith))
          (Real.rpow_nonneg hr.le _) hB0
      _ ≤ r ^ (-(σ / 2)) * r ^ (-(σ / 2)) :=
        mul_le_mul_of_nonneg_right hconstant (Real.rpow_nonneg hr.le _)
      _ = _ := hproduct
  let Z := windowCountConstant r s ε (r ^ ℓ) (r ^ (-ν)) L
  have hZ : Z ≤ (5200 * nearTubeConst) * r ^ (-(10 * ε + 2 * s + (ε₀ + ℓ * s + ν))) := by
    have hh := windowCountConstant_le_power (ℓ := ℓ) (ν := ν) hr hr1 hs1 hε hL
    exact hh.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hr hr1 (by linarith))
      (by positivity : 0 ≤ 5200 * nearTubeConst))
  have hquad := winK0J_le_power (d := d) hr hs1 (by positivity : 0 ≤ 5200 * nearTubeConst) hZ
  have hcode := winC2_le_power (d := d) hr hs1 (by positivity : 0 ≤ 5200 * nearTubeConst) hZ
  have hquad' : winK0J r s ε d Z ≤ r ^ (-σ) := hquad.trans
    (lift (by positivity) hB.2.2.1 (by nlinarith only [hloss, hd, hκ]))
  have hcode' : winC2 r s ε d Z * 2 ^ s ≤ r ^ (-σ) := by
    have hh := mul_le_mul_of_nonneg_right hcode (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) s)
    have hbb := lift (C := caseACodeConst * 2 ^ s) (u := 24 * ε + (ε₀ + ℓ * s + ν) + 3 * d)
      (by unfold caseACodeConst; positivity)
      hB.2.2.2.1 (by nlinarith only [hloss, hε, hd, hκ])
    exact hh.trans (by convert hbb using 1 <;> unfold caseACodeConst <;> ring)
  have htwo : twoEndedConst r κ ε = 31422600 * r ^ (-(κ + 2 * ε)) := by
    unfold twoEndedConst
    calc
      _ = 31422600 * (r ^ (-κ) * (r ^ (-ε)) ^ (2 : ℕ)) := by ring
      _ = _ := by
        rw [← Real.rpow_mul_natCast hr.le, ← Real.rpow_add hr]
        congr 1
        push_cast
        ring
  have htwo' : twoEndedConst r κ ε ≤ r ^ (-σ) := by
    rw [htwo]
    exact lift (by norm_num) hB.2.2.2.2
      (by nlinarith only [hloss, hε, hε₀, hℓ, hs, hν, hd])
  have hline' := hline r hr (hsmall.trans (min_le_left _ _)) ε ε₀ ℓ ν d L n hε hL hn
    (by linarith only [hloss, hε, hκ])
  have h27 : (27 : ℝ) ≤ r ^ (-σ) := by
    simpa only [neg_zero, Real.rpow_zero, mul_one] using
      lift (C := 27) (u := 0) (by norm_num) hB.1 (by positivity)
  exact ⟨max_le (max_le h27 hline') hquad', htwo', hcode'⟩

end Submission.Obl.br3_rw_epsilon_gain.GeneralBush
