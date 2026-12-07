import Mathlib

/-!
# The scalar inequalities closing the zero-aspect gap

`final_arith` is the last-block contradiction and `heavy_arith` the bound on the mass of
heavy velocity cells, both for the explicit constants of the proof, once
`ℓ = log (1/ε)` is large.
-/

namespace Submission.Obl.br3_isotropic_uniform_rate_gap

/-- The constant of the last-block contradiction. -/
noncomputable def finalConst (m₀ : ℝ) : ℝ :=
  4 / m₀ + Real.log (1 / m₀) + Real.log 72 + Real.log 2 + Real.log 1000 + Real.log 160 +
    Real.log 32 + 1

/-- Large-`ℓ` threshold of the last-block contradiction. -/
noncomputable def finalThreshold (β γ l m₀ : ℝ) : ℝ :=
  finalConst m₀ / ((β - γ) * l / 4)

/-- The constant of the heavy-cell bound. -/
noncomputable def heavyConst (β γ m₀ : ℝ) : ℝ :=
  Real.log (8 / (β - γ)) + 8 * (Real.log (1 / m₀) + 4 / m₀ + 4) / (β - γ) + 10 +
    Real.log (40 / (β - γ)) + 1

/-- Large-`ℓ` threshold of the heavy-cell bound. -/
noncomputable def heavyThreshold (β γ l m₀ : ℝ) : ℝ :=
  heavyConst β γ m₀ / (β * (β - γ) * l / 80)

theorem final_arith {ℓ β γ l δ κ m₀ m₁ μ₀ η d₀ q mY S' h AB Δ HB E₂ : ℝ}
    (hℓ : 0 < ℓ) (hβ2 : β ≤ 2) (hγ0 : 0 < γ) (hγβ : γ < β) (hl : 0 < l)
    (hm₀ : 0 < m₀) (hm₀1 : m₀ ≤ 1) (hm₁ : m₀ ≤ m₁)
    (hd₀ : d₀ = (β - γ) / 40) (hη : η = (β - γ) / 40) (hμ₀ : μ₀ = (β - γ) / 8)
    (hδ : δ = m₀ * β * (β - γ) ^ 2 * l / 5120) (hκ : κ = δ)
    (H1 : (h + β + κ) * ℓ - ((δ + κ) * ℓ + 4) / m₁ ≤ S')
    (H3 : AB ≤ (h + Real.log (1 / m₁) / ℓ + β * (1 - l) + κ - (1 - γ) * l) * ℓ +
      Real.log 72)
    (H4 : S' - AB ≤ Δ + HB + E₂)
    (H5 : Δ ≤ l * ℓ + Real.log 2) (H6 : HB ≤ Real.log 1000)
    (H7 : E₂ ≤ d₀ * l * ℓ + Real.log 160 + q * (l * ℓ + Real.log 32))
    (H8 : q ≤ 9 * η + mY) (H9 : mY < μ₀) (hq0 : 0 ≤ q)
    (hL : finalThreshold β γ l m₀ ≤ ℓ) : False := by
  have hβ : 0 < β := by linarith
  have hβγ : 0 < β - γ := by linarith
  have hm₁pos : 0 < m₁ := hm₀.trans_le hm₁
  have hlℓ : 0 < l * ℓ := mul_pos hl hℓ
  set A := (β - γ) * (l * ℓ) with hA
  have hApos : 0 < A := mul_pos hβγ hlℓ
  -- the cap-level shift
  have hlog1 : Real.log (1 / m₁) ≤ Real.log (1 / m₀) :=
    Real.log_le_log (by positivity) (one_div_le_one_div_of_le hm₀ hm₁)
  have hlogm₀ : 0 ≤ Real.log (1 / m₀) :=
    Real.log_nonneg (by rw [le_div_iff₀ hm₀]; linarith)
  have e1 : (h + Real.log (1 / m₁) / ℓ + β * (1 - l) + κ - (1 - γ) * l) * ℓ =
      h * ℓ + Real.log (1 / m₁) + β * ℓ + κ * ℓ - A - l * ℓ := by
    rw [hA]; field_simp; ring
  have e2 : (h + β + κ) * ℓ = h * ℓ + β * ℓ + κ * ℓ := by ring
  have e3 : d₀ * l * ℓ = A / 40 := by rw [hA, hd₀]; ring
  -- the collision probability
  have hq : q ≤ 14 * (β - γ) / 40 := by rw [hη] at H8; rw [hμ₀] at H9; linarith
  have hq1 : q ≤ 1 := by linarith
  have hlog32 : 0 ≤ Real.log 32 := Real.log_nonneg (by norm_num)
  have e4 : q * (l * ℓ + Real.log 32) ≤ 14 / 40 * A + Real.log 32 := by
    have h1 : q * (l * ℓ) ≤ 14 * (β - γ) / 40 * (l * ℓ) :=
      mul_le_mul_of_nonneg_right hq hlℓ.le
    have h2 : 14 * (β - γ) / 40 * (l * ℓ) = 14 / 40 * A := by rw [hA]; ring
    have h3 : q * Real.log 32 ≤ 1 * Real.log 32 := mul_le_mul_of_nonneg_right hq1 hlog32
    have h4 : q * (l * ℓ + Real.log 32) = q * (l * ℓ) + q * Real.log 32 := by ring
    linarith
  -- the loss term
  have hnum : 0 ≤ (δ + κ) * ℓ + 4 := by rw [hκ, hδ]; positivity
  have hloss : ((δ + κ) * ℓ + 4) / m₁ ≤ ((δ + κ) * ℓ + 4) / m₀ :=
    div_le_div_of_nonneg_left hnum hm₀ hm₁
  have e5a : ((δ + κ) * ℓ + 4) / m₀ = β * (β - γ) / 2560 * A + 4 / m₀ := by
    rw [hκ, hδ, hA]; field_simp; ring
  have hb4 : β * (β - γ) ≤ 4 := by
    have h1 : β - γ ≤ 2 := by linarith
    nlinarith [mul_le_mul_of_nonneg_left h1 hβ.le]
  have e5b : β * (β - γ) / 2560 * A ≤ A / 640 := by
    have h1 := mul_le_mul_of_nonneg_right hb4 hApos.le
    have h2 : β * (β - γ) / 2560 * A = β * (β - γ) * A / 2560 := by ring
    rw [h2]
    linarith
  rw [e1] at H3
  rw [e2] at H1
  rw [e3] at H7
  have key : A * (399 / 640) ≤ finalConst m₀ - 1 := by
    unfold finalConst
    linarith
  -- the threshold
  have hpos : 0 < (β - γ) * l / 4 := by positivity
  have hth : finalConst m₀ ≤ A / 4 := by
    have h1 := (div_le_iff₀ hpos).mp hL
    have h2 : ℓ * ((β - γ) * l / 4) = A / 4 := by rw [hA]; ring
    unfold finalThreshold at h1
    linarith
  have hK : 1 ≤ finalConst m₀ := by
    unfold finalConst
    have : 0 ≤ 4 / m₀ := by positivity
    have h72 : 0 ≤ Real.log 72 := Real.log_nonneg (by norm_num)
    have h2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have h1000 : 0 ≤ Real.log 1000 := Real.log_nonneg (by norm_num)
    have h160 : 0 ≤ Real.log 160 := Real.log_nonneg (by norm_num)
    linarith
  linarith

theorem heavy_arith {ℓ β γ l δ κ m₀ m₁ μ₀ η d₀ mY D' : ℝ}
    (hℓ : 0 < ℓ) (hβ2 : β ≤ 2) (hγ0 : 0 < γ) (hγβ : γ < β) (hl : 0 < l)
    (hm₀ : 0 < m₀) (hm₀1 : m₀ ≤ 1) (hm₁ : m₀ ≤ m₁)
    (hd₀ : d₀ = (β - γ) / 40) (hη : η = (β - γ) / 40) (hμ₀ : μ₀ = (β - γ) / 8)
    (hδ : δ = m₀ * β * (β - γ) ^ 2 * l / 5120) (hκ : κ = δ)
    (hD' : D' * ℓ ≤ Real.log (1 / m₁) - κ * ℓ + ((δ + κ) * ℓ + 4) / m₁)
    (hY : β * (d₀ * l) * ℓ ≤
      Real.log (1 / mY) + ((D' + κ) * ℓ + 4) / mY + 10 + Real.log (1 / η))
    (hge : μ₀ ≤ mY) (hL : heavyThreshold β γ l m₀ ≤ ℓ) : False := by
  have hβγ : 0 < β - γ := by linarith
  have hβ : 0 < β := by linarith
  have hm₁pos : 0 < m₁ := hm₀.trans_le hm₁
  have hμ₀pos : 0 < μ₀ := by rw [hμ₀]; positivity
  have hmY : 0 < mY := hμ₀pos.trans_le hge
  have hlℓ : 0 < l * ℓ := mul_pos hl hℓ
  set B := β * (β - γ) * (l * ℓ) with hB
  have hBpos : 0 < B := by rw [hB]; positivity
  -- bound the numerator
  have hlog1 : Real.log (1 / m₁) ≤ Real.log (1 / m₀) :=
    Real.log_le_log (by positivity) (one_div_le_one_div_of_le hm₀ hm₁)
  have hlogm₀ : 0 ≤ Real.log (1 / m₀) :=
    Real.log_nonneg (by rw [le_div_iff₀ hm₀]; linarith)
  have hnum : 0 ≤ (δ + κ) * ℓ + 4 := by rw [hκ, hδ]; positivity
  have hloss : ((δ + κ) * ℓ + 4) / m₁ ≤ ((δ + κ) * ℓ + 4) / m₀ :=
    div_le_div_of_nonneg_left hnum hm₀ hm₁
  set X₀ := Real.log (1 / m₀) + ((δ + κ) * ℓ + 4) / m₀ + 4 with hX₀
  have hX₀pos : 0 < X₀ := by
    rw [hX₀]; have := div_nonneg hnum hm₀.le; linarith
  have hnumD : (D' + κ) * ℓ + 4 ≤ X₀ := by
    have e : (D' + κ) * ℓ + 4 = D' * ℓ + κ * ℓ + 4 := by ring
    rw [e, hX₀]
    linarith
  have hfrac : ((D' + κ) * ℓ + 4) / mY ≤ X₀ / μ₀ := by
    rcases le_or_gt ((D' + κ) * ℓ + 4) 0 with hneg | hposn
    · calc ((D' + κ) * ℓ + 4) / mY ≤ 0 := div_nonpos_of_nonpos_of_nonneg hneg hmY.le
        _ ≤ X₀ / μ₀ := by positivity
    · calc ((D' + κ) * ℓ + 4) / mY ≤ X₀ / mY := div_le_div_of_nonneg_right hnumD hmY.le
        _ ≤ X₀ / μ₀ := div_le_div_of_nonneg_left hX₀pos.le hμ₀pos hge
  have hlogY : Real.log (1 / mY) ≤ Real.log (8 / (β - γ)) := by
    have : 1 / mY ≤ 8 / (β - γ) := by
      rw [div_le_div_iff₀ hmY hβγ]
      rw [hμ₀] at hge
      linarith
    exact Real.log_le_log (by positivity) this
  have hlogη : Real.log (1 / η) = Real.log (40 / (β - γ)) := by
    rw [hη]; congr 1; field_simp
  -- `X₀ / μ₀` splits into a constant and a small multiple of `B`
  have hsplit : X₀ / μ₀ = 8 * (Real.log (1 / m₀) + 4 / m₀ + 4) / (β - γ) + B / 320 := by
    rw [hX₀, hμ₀, hκ, hδ, hB]
    field_simp
    ring
  have e : β * (d₀ * l) * ℓ = B / 40 := by rw [hd₀, hB]; ring
  rw [e, hlogη] at hY
  have key : B * (7 / 320) ≤ heavyConst β γ m₀ - 1 := by
    unfold heavyConst
    linarith
  have hpos : 0 < β * (β - γ) * l / 80 := by positivity
  have hth : heavyConst β γ m₀ ≤ B / 80 := by
    have h1 := (div_le_iff₀ hpos).mp hL
    have h2 : ℓ * (β * (β - γ) * l / 80) = B / 80 := by rw [hB]; ring
    unfold heavyThreshold at h1
    linarith
  have hK : 1 ≤ heavyConst β γ m₀ := by
    unfold heavyConst
    have h8 : 0 ≤ Real.log (8 / (β - γ)) := by
      apply Real.log_nonneg
      rw [le_div_iff₀ hβγ]; linarith
    have h40 : 0 ≤ Real.log (40 / (β - γ)) := by
      apply Real.log_nonneg
      rw [le_div_iff₀ hβγ]; linarith
    have hfr : 0 ≤ 8 * (Real.log (1 / m₀) + 4 / m₀ + 4) / (β - γ) := by positivity
    linarith
  linarith

end Submission.Obl.br3_isotropic_uniform_rate_gap
