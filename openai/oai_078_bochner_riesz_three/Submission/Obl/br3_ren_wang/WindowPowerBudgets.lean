import Submission.Lib.BR3AffineGain.SamplingCore.Scales

set_option autoImplicit false

namespace Submission.Obl.br3_ren_wang.DominatedWindow

open Submission.Lib.BR3AffineGain.SamplingCore

/-- A polynomial number of dyadic levels makes both terms of the
original geometric bad-mass bound a small power of the source scale. -/
theorem exists_power_bad_mass {a : ℝ} (ha : 0 < a) :
    ∃ D : ℝ, 0 < D ∧ ∀ ρ δ : ℝ, 0 < ρ → ρ < D → ρ / 4 ≤ δ →
      ∃ J : ℕ, (J : ℝ) * ρ ^ a + 36 / δ ^ 2 * (1 / 2 : ℝ) ^ J ≤ 3 * ρ ^ (a / 2) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨D, hD, htail⟩ := exists_power_exp_small 576 (2 + a / 2) (a / 2)
    (Real.log 2) 1 (by positivity) hlog2 (by norm_num)
  refine ⟨min D 1, by positivity, ?_⟩
  intro ρ δ hρ hρD hδ
  have hρ1 : ρ < 1 := hρD.trans_le (min_le_right _ _)
  have hδ0 : 0 < δ := lt_of_lt_of_le (by positivity : 0 < ρ / 4) hδ
  let x := ρ ^ (-(a / 2))
  let J := ⌈x⌉₊
  have hx : 1 ≤ x := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hρ hρ1.le (by linarith)
  have hJlo : x ≤ (J : ℝ) := Nat.le_ceil x
  have hJhi : (J : ℝ) ≤ 2 * x := by
    have hh := (Nat.ceil_lt_add_one (by linarith : 0 ≤ x)).le
    dsimp only [J]
    linarith only [hh, hx]
  have hsmall : (J : ℝ) * ρ ^ a ≤ 2 * ρ ^ (a / 2) := by
    calc
      _ ≤ 2 * x * ρ ^ a := mul_le_mul_of_nonneg_right hJhi (by positivity)
      _ = _ := by
        dsimp only [x]
        rw [mul_assoc, ← Real.rpow_add hρ]
        congr 2
        ring
  have hhalf : (1 / 2 : ℝ) ^ J = Real.exp (-(Real.log 2) * (J : ℝ)) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num)]
    congr 1
    rw [one_div, Real.log_inv]
  have hexp : (1 / 2 : ℝ) ^ J ≤ Real.exp (-(Real.log 2) * x) := by
    rw [hhalf]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hJlo (by linarith))
  have hdelta : 36 / δ ^ 2 ≤ 576 * ρ ^ (-2 : ℝ) := by
    have hs : ρ ^ 2 ≤ 16 * δ ^ 2 := by nlinarith only [hδ, hρ.le, hδ0.le]
    rw [Real.rpow_neg hρ.le, Real.rpow_two]
    apply (div_le_iff₀ (sq_pos_of_pos hδ0)).mpr
    apply (le_of_mul_le_mul_left _ (sq_pos_of_pos hρ))
    field_simp
    nlinarith only [hs]
  have htail' : 576 * ρ ^ (-2 : ℝ) * Real.exp (-(Real.log 2) * x) ≤ ρ ^ (a / 2) := by
    have hh := (htail ρ hρ (hρD.trans_le (min_le_left _ _))).le
    have hm := mul_le_mul_of_nonneg_right hh (show 0 ≤ ρ ^ (a / 2) by positivity)
    have heq : ρ ^ (-(2 + a / 2)) * ρ ^ (a / 2) = ρ ^ (-2 : ℝ) := by
      rw [← Real.rpow_add hρ]
      congr 1
      ring
    dsimp only [x] at *
    calc
      _ = (576 * ρ ^ (-(2 + a / 2)) * Real.exp (-(Real.log 2) * ρ ^ (-(a / 2)))) *
          ρ ^ (a / 2) := by rw [← heq]; ring
      _ ≤ 1 * ρ ^ (a / 2) := hm
      _ = _ := one_mul _
  refine ⟨J, ?_⟩
  have hterm := (mul_le_mul hdelta hexp (by positivity) (by positivity)).trans htail'
  linarith only [hsmall, hterm]

/-- Choose an original tolerance and a permitted pruning exponent
before any source scale.  All geometric sampling inequalities and the
full retained information error are paid from the requested rate loss. -/
theorem exists_dominated_window_budgets {ℓ ε η B : ℝ}
    (hℓ : 0 < ℓ) (hε : 0 < ε) (hη : 0 < η) (hB : 0 ≤ B) :
    ∃ a ζ : ℝ, 0 < a ∧ 0 < ζ ∧ ∀ c : ℝ, 0 < c →
      ∃ D : ℝ, 0 < D ∧ ∀ ρ δ b A u : ℝ,
        0 < ρ → ρ < D → ρ / 4 ≤ δ → δ ≤ ρ ^ ℓ →
        ε / 2 ≤ b → b ≤ 2 → A ≤ ρ ^ (-a) → ρ ^ B ≤ u → u ≤ 1 →
        ∃ J : ℕ,
          4 / ρ ^ a * A ≤ δ ^ (-η) ∧
          4 < ρ ^ a * (c * δ ^ (-b)) * Real.exp (-((b - ε / 2) * Real.log (1 / δ))) ∧
          (b - ε) * Real.log (1 / δ) ≤
            (b - ε / 2) * Real.log (1 / δ) -
              ((b - ε / 2) * Real.log (1 / δ) - Real.log u) * ρ ^ (-ζ) *
                ((J : ℝ) * ρ ^ a + 36 / δ ^ 2 * (1 / 2 : ℝ) ^ J) - Real.log (ρ ^ (-ζ)) := by
  let a := min (ℓ * ε / 100) (ℓ * η / 100)
  let ζ := a / 8
  have ha : 0 < a := by dsimp only [a]; positivity
  have hζ : 0 < ζ := by dsimp only [ζ]; positivity
  have haε : a ≤ ℓ * ε / 100 := min_le_left _ _
  have haη : a ≤ ℓ * η / 100 := min_le_right _ _
  obtain ⟨Dtail, hDtail, htail⟩ := exists_power_bad_mass ha
  refine ⟨a, ζ, ha, hζ, ?_⟩
  intro c hc
  obtain ⟨Dgeo, hDgeo, hgeo⟩ := exists_small_power
    (t := ℓ * η - 2 * a) (C := 4) (by nlinarith only [haη, mul_pos hℓ hη]) (by norm_num)
  obtain ⟨Dcount, hDcount, hcount⟩ := exists_small_power
    (t := ℓ * ε / 2 - a) (C := 8 / c) (by nlinarith only [haε, mul_pos hℓ hε]) (by positivity)
  obtain ⟨Derr, hDerr, herr⟩ := exists_small_power
    (t := a / 4) (C := 12 * (B + 4) / (ε * ℓ)) (by positivity) (by positivity)
  refine ⟨min (1 / 4) (min Dtail (min Dgeo (min Dcount Derr))), by positivity, ?_⟩
  intro ρ δ b A u hρ hρD hδlo hδhi hb hb2 hA hu hu1
  have hρ4 : ρ ≤ 1 / 4 := (hρD.trans_le (min_le_left _ _)).le
  have hρ1 : ρ < 1 := by linarith
  have hρTail := hρD.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hρGeo := hρD.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hρCount := hρD.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _))))
  have hρErr := hρD.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_right _ _))))
  have hδ : 0 < δ := lt_of_lt_of_le (by positivity : 0 < ρ / 4) hδlo
  have hδ1 : δ ≤ 1 := hδhi.trans (Real.rpow_le_one hρ.le hρ1.le hℓ.le)
  have hu0 : 0 < u := (Real.rpow_pos_of_pos hρ B).trans_le hu
  let R := Real.log (1 / ρ)
  let W := Real.log (1 / δ)
  let L := (b - ε / 2) * W
  have hR : 0 < R := Real.log_pos ((one_lt_div hρ).mpr hρ1)
  have hW : 0 ≤ W := Real.log_nonneg ((one_le_div hδ).mpr hδ1)
  have hLW : 0 ≤ L := mul_nonneg (sub_nonneg.mpr hb) hW
  have hWlower : ℓ * R ≤ W := by
    have hh := Real.log_le_log hδ hδhi
    rw [Real.log_rpow hρ] at hh
    dsimp only [R, W]
    rw [one_div, Real.log_inv, one_div, Real.log_inv]
    linarith only [hh]
  have hWupper : W ≤ 2 * R := by
    have hinv : 1 / δ ≤ 4 / ρ := by
      apply (div_le_div_iff₀ hδ hρ).mpr
      linarith only [hδlo]
    have hh := Real.log_le_log (one_div_pos.mpr hδ) hinv
    have hR4 : Real.log 4 ≤ R := Real.log_le_log (by norm_num)
      ((le_div_iff₀ hρ).mpr (by linarith only [hρ4]))
    rw [Real.log_div (by norm_num) hρ.ne'] at hh
    dsimp only [R, W] at *
    simp only [one_div, Real.log_inv] at hh hR4 ⊢
    linarith only [hh, hR4]
  have hLupper : L ≤ 4 * R := by
    have hh := mul_le_mul_of_nonneg_right (show b - ε / 2 ≤ 2 by linarith only [hb2, hε]) hW
    dsimp only [L]
    linarith only [hh, hWupper]
  have hlogu : -B * R ≤ Real.log u := by
    have hh := Real.log_le_log (Real.rpow_pos_of_pos hρ B) hu
    rw [Real.log_rpow hρ] at hh
    dsimp only [R]
    rw [one_div, Real.log_inv]
    nlinarith only [hh]
  have hcost : 0 ≤ L - Real.log u := sub_nonneg.mpr ((Real.log_nonpos hu0.le hu1).trans hLW)
  have hcostUpper : L - Real.log u ≤ (B + 4) * R := by nlinarith only [hLupper, hlogu]
  obtain ⟨J, hbad⟩ := htail ρ δ hρ hρTail hδlo
  let β := (J : ℝ) * ρ ^ a + 36 / δ ^ 2 * (1 / 2 : ℝ) ^ J
  have hβ : 0 ≤ β := by dsimp only [β]; positivity
  have hKbad : ρ ^ (-ζ) * β ≤ 3 * ρ ^ (a / 4) := by
    calc
      _ ≤ ρ ^ (-ζ) * (3 * ρ ^ (a / 2)) := mul_le_mul_of_nonneg_left hbad (by positivity)
      _ = 3 * ρ ^ (a / 2 - ζ) := by rw [mul_left_comm, ← Real.rpow_add hρ]; congr 2; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_ge hρ hρ1.le (by dsimp only [ζ]; linarith only [ha.le]))
        (by norm_num)
  have herr' : 3 * (B + 4) * ρ ^ (a / 4) ≤ ε * ℓ / 4 := by
    have hh := (div_mul_eq_mul_div (12 * (B + 4)) (ε * ℓ) (ρ ^ (a / 4))) ▸ herr ρ hρ hρErr
    have hh' := (div_le_iff₀ (mul_pos hε hℓ)).mp hh
    nlinarith only [hh']
  have htotalError : (L - Real.log u) * ρ ^ (-ζ) * β ≤ ε / 4 * W := by
    have hh := mul_le_mul hcostUpper hKbad
      (mul_nonneg (Real.rpow_nonneg hρ.le _) hβ) (by positivity : 0 ≤ (B + 4) * R)
    have hh' := mul_le_mul_of_nonneg_right herr' hR.le
    have hw := mul_le_mul_of_nonneg_left hWlower (show 0 ≤ ε / 4 by positivity)
    nlinarith only [hh, hh', hw]
  have hζCost : Real.log (ρ ^ (-ζ)) ≤ ε / 4 * W := by
    rw [Real.log_rpow hρ]
    have hh := mul_le_mul_of_nonneg_right
      (show ζ ≤ ε * ℓ / 4 by dsimp only [ζ]; nlinarith only [haε, ha.le]) hR.le
    have hw := mul_le_mul_of_nonneg_left hWlower (show 0 ≤ ε / 4 by positivity)
    have heq : -(ζ * Real.log ρ) = ζ * R := by dsimp only [R]; rw [one_div, Real.log_inv]; ring
    nlinarith only [hh, hw, heq]
  refine ⟨J, ?_, ?_, ?_⟩
  · have hρBudget : 4 * ρ ^ (-2 * a) ≤ ρ ^ (-(ℓ * η)) := by
      have hh := mul_le_mul_of_nonneg_right (hgeo ρ hρ hρGeo)
        (show 0 ≤ ρ ^ (-(ℓ * η)) by positivity)
      have heq : ρ ^ (ℓ * η - 2 * a) * ρ ^ (-(ℓ * η)) = ρ ^ (-2 * a) := by
        rw [← Real.rpow_add hρ]; congr 1; ring
      nlinarith only [hh, heq]
    calc
      _ ≤ 4 / ρ ^ a * ρ ^ (-a) := mul_le_mul_of_nonneg_left hA (by positivity)
      _ = 4 * ρ ^ (-2 * a) := by
        rw [Real.rpow_neg hρ.le, div_eq_mul_inv, mul_assoc, ← Real.rpow_neg hρ.le,
          ← Real.rpow_add hρ]
        congr 2
        ring
      _ ≤ ρ ^ (-(ℓ * η)) := hρBudget
      _ = (ρ ^ ℓ) ^ (-η) := by rw [← Real.rpow_mul hρ.le]; congr 1; ring
      _ ≤ δ ^ (-η) := Real.rpow_le_rpow_of_nonpos hδ hδhi (by linarith only [hη])
  · have hlarge : 8 ≤ c * ρ ^ (a - ℓ * ε / 2) := by
      have hh := mul_le_mul_of_nonneg_right (hcount ρ hρ hρCount)
        (show 0 ≤ c * ρ ^ (a - ℓ * ε / 2) by positivity)
      have heq : ρ ^ (ℓ * ε / 2 - a) * ρ ^ (a - ℓ * ε / 2) = 1 := by
        rw [← Real.rpow_add hρ]; convert Real.rpow_zero ρ using 1 <;> ring
      have heq' : (8 / c * ρ ^ (ℓ * ε / 2 - a)) * (c * ρ ^ (a - ℓ * ε / 2)) = 8 := by
        calc _ = (8 / c * c) * (ρ ^ (ℓ * ε / 2 - a) * ρ ^ (a - ℓ * ε / 2)) := by ring
          _ = 8 := by rw [heq, div_mul_cancel₀ _ hc.ne', mul_one]
      simpa only [heq', one_mul] using hh
    have hexp : Real.exp (-((b - ε / 2) * Real.log (1 / δ))) = δ ^ (b - ε / 2) := by
      rw [Real.rpow_def_of_pos hδ, one_div, Real.log_inv]
      congr 1
      ring
    calc
      4 < 8 := by norm_num
      _ ≤ c * ρ ^ (a - ℓ * ε / 2) := hlarge
      _ = ρ ^ a * c * (ρ ^ ℓ) ^ (-(ε / 2)) := by
        rw [← Real.rpow_mul hρ.le]
        calc
          _ = c * ρ ^ (a + ℓ * -(ε / 2)) := by congr 2; ring
          _ = c * (ρ ^ a * ρ ^ (ℓ * -(ε / 2))) := by rw [Real.rpow_add hρ]
          _ = _ := by ring
      _ ≤ ρ ^ a * c * δ ^ (-(ε / 2)) := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos hδ hδhi (by linarith only [hε])) (by positivity)
      _ = _ := by
        rw [hexp]
        have hh : δ ^ (-b) * δ ^ (b - ε / 2) = δ ^ (-(ε / 2)) := by
          rw [← Real.rpow_add hδ]
          congr 1
          ring
        rw [← hh]
        ring
  · change (b - ε) * W ≤ L - (L - Real.log u) * ρ ^ (-ζ) * β - Real.log (ρ ^ (-ζ))
    dsimp only [L] at htotalError ⊢
    linarith only [htotalError, hζCost]

end Submission.Obl.br3_ren_wang.DominatedWindow
