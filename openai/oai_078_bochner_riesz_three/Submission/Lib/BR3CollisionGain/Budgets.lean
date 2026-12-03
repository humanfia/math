import Mathlib

/-!
# Scalar budgets of the collision-or-gain theorem

Own code of session x0514 (o141). The real-variable inequalities of
`collision_or_gain`. They are stated separately so that each proof works over a small
context.
-/

namespace Submission.Lib.BR3CollisionGain

theorem budget_x18 {ρ η s J u v : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) (hηs : η ≤ s / 4)
    (hJ : 0 < J) (hu : u = ρ ^ η) (hv : v = ρ ^ (s / 2))
    (hJc : 18 * 48 * 2 ^ s * J ≤ ρ ^ (-(s / 4))) :
    18 ≤ u / (48 * J * (2 ^ s * v)) := by
  have hu' : ρ ^ (s / 4) ≤ u := by
    rw [hu]; exact Real.rpow_le_rpow_of_exponent_ge hρ hρ1.le hηs
  have hsplit : ρ ^ (-(s / 4)) * ρ ^ (s / 2) = ρ ^ (s / 4) := by
    rw [← Real.rpow_add hρ]; congr 1; ring
  have hv0 : 0 < v := by rw [hv]; exact Real.rpow_pos_of_pos hρ _
  rw [le_div_iff₀ (by positivity)]
  calc 18 * (48 * J * (2 ^ s * v)) = (18 * 48 * 2 ^ s * J) * ρ ^ (s / 2) := by rw [hv]; ring
    _ ≤ ρ ^ (-(s / 4)) * ρ ^ (s / 2) :=
        mul_le_mul_of_nonneg_right hJc (Real.rpow_pos_of_pos hρ _).le
    _ = ρ ^ (s / 4) := hsplit
    _ ≤ u := hu'

theorem budget_n0 {s J u v x m n0 m' : ℝ} (hJ : 0 < J) (hu : 0 < u) (hv : 0 < v)
    (hm : 0 ≤ m) (hx : x = u / (48 * J * (2 ^ s * v)))
    (hn0 : n0 ≤ x) (hm' : m / 3 ≤ m') :
    n0 * (16 * J * (u⁻¹ * (2 ^ s * v) * m)) ≤ m' := by
  calc n0 * (16 * J * (u⁻¹ * (2 ^ s * v) * m)) ≤ x * (16 * J * (u⁻¹ * (2 ^ s * v) * m)) :=
        mul_le_mul_of_nonneg_right hn0 (by positivity)
    _ = m / 3 := by
        rw [hx]; field_simp; ring
    _ ≤ m' := hm'

theorem budget_constS {ρ η ηR s J u v x n9 w : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (hJ : 0 < J) (hu : u = ρ ^ η) (hv : 0 < v) (hηR : η ≤ ηR / 12)
    (hw : w = ρ ^ (-ηR / 2)) (hx : x = u / (48 * J * (2 ^ s * v))) (hn9 : x / 18 ≤ n9)
    (hJc : 864 * 18 ^ s * J ≤ ρ ^ (-(ηR / 4))) :
    u⁻¹ * 9 ^ s * u⁻¹ * v⁻¹ ≤ w * n9 := by
  have hu0 : 0 < u := by rw [hu]; exact Real.rpow_pos_of_pos hρ η
  have hw0 : 0 < w := by rw [hw]; exact Real.rpow_pos_of_pos hρ _
  have hwu : ρ ^ (-(ηR / 4)) ≤ w * u ^ 3 := by
    rw [hw, hu, ← Real.rpow_natCast, ← Real.rpow_mul hρ.le, ← Real.rpow_add hρ]
    exact Real.rpow_le_rpow_of_exponent_ge hρ hρ1.le (by push_cast; linarith)
  have h18 : (18 : ℝ) ^ s = 9 ^ s * 2 ^ s := by
    rw [← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num
  have h2s : (0 : ℝ) < 2 ^ s := by positivity
  calc u⁻¹ * 9 ^ s * u⁻¹ * v⁻¹
      = (864 * 18 ^ s * J) * (u / (864 * J * (2 ^ s * v)) / u ^ 3) := by
        rw [h18]; field_simp
    _ ≤ (w * u ^ 3) * (u / (864 * J * (2 ^ s * v)) / u ^ 3) :=
        mul_le_mul_of_nonneg_right (hJc.trans hwu) (by positivity)
    _ = w * (x / 18) := by rw [hx]; field_simp; ring
    _ ≤ w * n9 := mul_le_mul_of_nonneg_left hn9 hw0.le

theorem budget_constP {ρ η ηR d J u m m' w : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (hJ : 0 ≤ J) (hu : u = ρ ^ η) (hm : 0 ≤ m) (hηR : η ≤ ηR / 12) (hd2 : d ≤ 2)
    (hw : w = ρ ^ (-ηR / 2)) (hm' : m / 3 ≤ m')
    (hJc : (9 * 2026 * 16 * 72 * 3) * J ≤ ρ ^ (-(ηR / 3))) :
    u⁻¹ * 3 ^ d * 2026 * (16 * J * m) * 72 ≤ w * (m' * u) := by
  have hu0 : 0 < u := by rw [hu]; exact Real.rpow_pos_of_pos hρ η
  have hw0 : 0 < w := by rw [hw]; exact Real.rpow_pos_of_pos hρ _
  have h3d : (3 : ℝ) ^ d ≤ 9 := by
    calc (3 : ℝ) ^ d ≤ 3 ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hd2
      _ = 9 := by norm_num
  have hwu : ρ ^ (-(ηR / 3)) ≤ w * u ^ 2 := by
    rw [hw, hu, ← Real.rpow_natCast, ← Real.rpow_mul hρ.le, ← Real.rpow_add hρ]
    exact Real.rpow_le_rpow_of_exponent_ge hρ hρ1.le (by push_cast; linarith)
  calc u⁻¹ * 3 ^ d * 2026 * (16 * J * m) * 72
      = (u⁻¹ * 3 ^ d) * (2026 * (16 * J * m) * 72) := by ring
    _ ≤ (u⁻¹ * 9) * (2026 * (16 * J * m) * 72) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3d (by positivity))
          (by positivity)
    _ = ((9 * 2026 * 16 * 72 * 3) * J) * (u⁻¹ * (m / 3)) := by ring
    _ ≤ (w * u ^ 2) * (u⁻¹ * (m / 3)) :=
        mul_le_mul_of_nonneg_right (hJc.trans hwu) (by positivity)
    _ = w * ((m / 3) * u) := by field_simp
    _ ≤ w * (m' * u) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hm' hu0.le) hw0.le

theorem budget_loss {ρ η β σ ηR' s s' C1 R₀ Δ J : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ < 1) (hη : 0 ≤ η) (hβ : 0 < β) (hσ : 0 < σ)
    (hηβ : η + β * σ ≤ ηR' / 4) (hR₀low : ρ ^ β / 4 < R₀)
    (hss : s - s' = -σ) (hJ1 : 1 ≤ J)
    (hC1 : C1 = 6 + 32 * 2 ^ s' * (2 * 4 ^ s' + 8 ^ s * 4 ^ σ))
    (hJc : (288 * C1 * 5 ^ ηR') * J ^ 3 ≤ ρ ^ (-(ηR' / 4)))
    (hΔ : 0 < Δ) (hΔpow : ∀ y : ℝ, Δ ^ y = ρ ^ (y / 2)) :
    288 * (J * J) * (ρ ^ (-η) * 4 * J + 8 * J * (4 * max (2 * 1 * 4 ^ s')
      (8 ^ s * ρ ^ (-η) * R₀ ^ (s - s'))) * 2 ^ s' + 2) ≤ (5 * Δ) ^ (-ηR') := by
  set E := ρ ^ (-(η + β * σ)) with hEdef
  have hβσ : 0 ≤ β * σ := mul_nonneg hβ.le hσ.le
  have hE : E ≤ ρ ^ (-(ηR' / 4)) :=
    Real.rpow_le_rpow_of_exponent_ge hρ hρ1.le (by linarith)
  have hE1 : 1 ≤ E := by
    rw [hEdef, show (1 : ℝ) = ρ ^ (0 : ℝ) by simp]
    exact Real.rpow_le_rpow_of_exponent_ge hρ hρ1.le (by linarith)
  have hRpow : R₀ ^ (s - s') ≤ 4 ^ σ * ρ ^ (-(β * σ)) := by
    rw [hss]
    calc R₀ ^ (-σ) ≤ (ρ ^ β / 4) ^ (-σ) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hR₀low.le (by linarith)
      _ = 4 ^ σ * ρ ^ (-(β * σ)) := by
          rw [Real.div_rpow (by positivity) (by norm_num), ← Real.rpow_mul hρ.le,
            Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4) σ, mul_neg]
          field_simp
  have hρη' : ρ ^ (-η) ≤ E := Real.rpow_le_rpow_of_exponent_ge hρ hρ1.le (by linarith)
  have hsplitE : ρ ^ (-η) * ρ ^ (-(β * σ)) = E := by
    rw [hEdef, ← Real.rpow_add hρ]; ring_nf
  have hK1 : (0 : ℝ) ≤ 2 * 4 ^ s' + 8 ^ s * 4 ^ σ := by positivity
  have hA'le : max (2 * 1 * 4 ^ s') (8 ^ s * ρ ^ (-η) * R₀ ^ (s - s')) ≤
      (2 * 4 ^ s' + 8 ^ s * 4 ^ σ) * E := by
    apply max_le
    · have h1 : (2 * 1 * 4 ^ s' : ℝ) ≤ (2 * 4 ^ s') * E := by
        rw [mul_one]; exact le_mul_of_one_le_right (by positivity) hE1
      have h2 : (0 : ℝ) ≤ 8 ^ s * 4 ^ σ * E := by positivity
      linarith [show (2 * 4 ^ s' + 8 ^ s * 4 ^ σ) * E = 2 * 4 ^ s' * E + 8 ^ s * 4 ^ σ * E by
        ring]
    · calc 8 ^ s * ρ ^ (-η) * R₀ ^ (s - s') ≤ 8 ^ s * ρ ^ (-η) * (4 ^ σ * ρ ^ (-(β * σ))) :=
          mul_le_mul_of_nonneg_left hRpow (by positivity)
        _ = 8 ^ s * 4 ^ σ * (ρ ^ (-η) * ρ ^ (-(β * σ))) := by ring
        _ = 8 ^ s * 4 ^ σ * E := by rw [hsplitE]
        _ ≤ (2 * 4 ^ s' + 8 ^ s * 4 ^ σ) * E := by
            have : (0 : ℝ) ≤ 2 * 4 ^ s' * E := by positivity
            linarith [show (2 * 4 ^ s' + 8 ^ s * 4 ^ σ) * E = 2 * 4 ^ s' * E + 8 ^ s * 4 ^ σ * E
              by ring]
  have hAcle : ρ ^ (-η) * 4 * J + 8 * J * (4 * max (2 * 1 * 4 ^ s')
      (8 ^ s * ρ ^ (-η) * R₀ ^ (s - s'))) * 2 ^ s' + 2 ≤ C1 * J * E := by
    have hJ0 : 0 ≤ J := by linarith
    have h1 : ρ ^ (-η) * 4 * J ≤ 4 * J * E := by
      have := mul_le_mul_of_nonneg_left hρη' (by positivity : (0 : ℝ) ≤ 4 * J)
      linarith
    have h2 : 8 * J * (4 * max (2 * 1 * 4 ^ s') (8 ^ s * ρ ^ (-η) * R₀ ^ (s - s'))) * 2 ^ s' ≤
        32 * 2 ^ s' * (2 * 4 ^ s' + 8 ^ s * 4 ^ σ) * J * E := by
      have := mul_le_mul_of_nonneg_left hA'le (by positivity : (0 : ℝ) ≤ 32 * J * 2 ^ s')
      linarith
    have h3 : (2 : ℝ) ≤ 2 * J * E := by
      have : 1 ≤ J * E := one_le_mul_of_one_le_of_one_le hJ1 hE1
      linarith
    rw [hC1]
    linarith
  have hC10 : 0 ≤ C1 := by rw [hC1]; positivity
  have h5 : (5 * Δ) ^ (-ηR') = 5 ^ (-ηR') * (ρ ^ (-(ηR' / 4)) * ρ ^ (-(ηR' / 4))) := by
    rw [Real.mul_rpow (by norm_num) hΔ.le, hΔpow, ← Real.rpow_add hρ]
    ring_nf
  have h55 : (5 : ℝ) ^ (-ηR') * 5 ^ ηR' = 1 := by
    rw [← Real.rpow_add (by norm_num)]; simp
  have hJ0 : 0 ≤ J := by linarith
  calc 288 * (J * J) * (ρ ^ (-η) * 4 * J + 8 * J * (4 * max (2 * 1 * 4 ^ s')
        (8 ^ s * ρ ^ (-η) * R₀ ^ (s - s'))) * 2 ^ s' + 2)
      ≤ 288 * (J * J) * (C1 * J * E) := mul_le_mul_of_nonneg_left hAcle (by positivity)
    _ ≤ 288 * (J * J) * (C1 * J * ρ ^ (-(ηR' / 4))) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul_of_nonneg_left hE (by positivity)
    _ = 5 ^ (-ηR') * ((288 * C1 * 5 ^ ηR') * J ^ 3) * ρ ^ (-(ηR' / 4)) := by
        rw [show 5 ^ (-ηR') * ((288 * C1 * 5 ^ ηR') * J ^ 3) * ρ ^ (-(ηR' / 4)) =
          (5 ^ (-ηR') * 5 ^ ηR') * (288 * C1 * J ^ 3) * ρ ^ (-(ηR' / 4)) by ring, h55]
        ring
    _ ≤ 5 ^ (-ηR') * ρ ^ (-(ηR' / 4)) * ρ ^ (-(ηR' / 4)) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact mul_le_mul_of_nonneg_left hJc (by positivity)
    _ = (5 * Δ) ^ (-ηR') := by rw [h5]; ring

theorem budget_final {ρ η Δ s t t' G cR cR' C3 J x m n9 : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (hΔ : 0 < Δ) (hΔpow : ∀ y : ℝ, Δ ^ y = ρ ^ (y / 2)) (hG : G = t' - t)
    (hηG : η ≤ G / 32) (hcR : 0 < cR) (hcR' : 0 < cR') (hJ : 0 < J) (hm : 0 ≤ m)
    (hC3 : C3 = cR * cR' * 5 ^ (-t' + G / 16) / (2592 * 864 * 2 ^ s))
    (hx : x = ρ ^ η / (48 * J * (2 ^ s * Δ ^ s))) (hn9 : x / 18 ≤ n9)
    (hJc : 1 / C3 * J ≤ ρ ^ (-(G / 8))) :
    ρ ^ (-(t + G / 4)) * m ≤ ρ ^ η * Δ ^ s * m * (cR * Δ ^ (-t + G / 16)) *
      (cR' * (5 * Δ) ^ (-t' + G / 16)) * n9 / 2592 := by
  have hC3pos : 0 < C3 := by rw [hC3]; positivity
  have hu : 0 < ρ ^ η := Real.rpow_pos_of_pos hρ η
  have hv : 0 < Δ ^ s := Real.rpow_pos_of_pos hΔ s
  have h2s : (0 : ℝ) < 2 ^ s := by positivity
  have hP : 0 ≤ ρ ^ η * Δ ^ s * m * (cR * Δ ^ (-t + G / 16)) * (cR' * (5 * Δ) ^ (-t' + G / 16)) :=
    by positivity
  -- the lower bound at `x / 18`
  have hstep : ρ ^ η * Δ ^ s * m * (cR * Δ ^ (-t + G / 16)) *
      (cR' * (5 * Δ) ^ (-t' + G / 16)) * (x / 18) / 2592 ≤
      ρ ^ η * Δ ^ s * m * (cR * Δ ^ (-t + G / 16)) *
      (cR' * (5 * Δ) ^ (-t' + G / 16)) * n9 / 2592 := by
    apply div_le_div_of_nonneg_right _ (by norm_num)
    exact mul_le_mul_of_nonneg_left hn9 hP
  refine le_trans ?_ hstep
  -- explicit form
  have hform : ρ ^ η * Δ ^ s * m * (cR * Δ ^ (-t + G / 16)) *
      (cR' * (5 * Δ) ^ (-t' + G / 16)) * (x / 18) / 2592 =
      m * C3 * ρ ^ (2 * η + (-t + G / 16 + (-t' + G / 16)) / 2) / J := by
    rw [hx, hC3, Real.mul_rpow (by norm_num) hΔ.le, hΔpow (-t + G / 16),
      hΔpow (-t' + G / 16)]
    have e1 : ρ ^ (2 * η + (-t + G / 16 + (-t' + G / 16)) / 2) =
        ρ ^ η * ρ ^ η * (ρ ^ ((-t + G / 16) / 2) * ρ ^ ((-t' + G / 16) / 2)) := by
      rw [← Real.rpow_add hρ, ← Real.rpow_add hρ, ← Real.rpow_add hρ]
      congr 1; ring
    rw [e1]
    field_simp
    ring
  rw [hform]
  -- compare exponents
  have hexp : 2 * η + (-t + G / 16 + (-t' + G / 16)) / 2 + (t + G / 4) ≤ -(G / 8) := by
    rw [hG] at hηG ⊢; linarith
  have hJC : J ≤ C3 * ρ ^ (2 * η + (-t + G / 16 + (-t' + G / 16)) / 2 + (t + G / 4)) := by
    have h1 : J ≤ C3 * ρ ^ (-(G / 8)) := by
      rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hC3pos] at hJc
      linarith
    exact h1.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hρ hρ1.le hexp) hC3pos.le)
  rw [le_div_iff₀ hJ]
  have hsplit : ρ ^ (2 * η + (-t + G / 16 + (-t' + G / 16)) / 2) =
      ρ ^ (2 * η + (-t + G / 16 + (-t' + G / 16)) / 2 + (t + G / 4)) * ρ ^ (-(t + G / 4)) := by
    rw [← Real.rpow_add hρ]; congr 1; ring
  rw [hsplit]
  have hr : 0 ≤ ρ ^ (-(t + G / 4)) := (Real.rpow_pos_of_pos hρ _).le
  calc ρ ^ (-(t + G / 4)) * m * J = (J * ρ ^ (-(t + G / 4))) * m := by ring
    _ ≤ (C3 * ρ ^ (2 * η + (-t + G / 16 + (-t' + G / 16)) / 2 + (t + G / 4)) *
          ρ ^ (-(t + G / 4))) * m :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hJC hr) hm
    _ = _ := by ring

end Submission.Lib.BR3CollisionGain
