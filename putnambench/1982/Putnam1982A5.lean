import Mathlib

/--
Let $a, b, c, d$ be positive integers satisfying $a + c \leq 1982$ and $\frac{a}{b} + \frac{c}{d} < 1$. Prove that $1 - \frac{a}{b} - \frac{c}{d} > \frac{1}{1983^3}$.
-/
theorem putnam_1982_a5
(a b c d : ℤ)
(hpos : a > 0 ∧ b > 0 ∧ c > 0 ∧ d > 0)
(hac : a + c ≤ 1982)
(hfrac : (a : ℝ) / b + (c : ℝ) / d < 1)
: (1 - (a : ℝ) / b - (c : ℝ) / d > 1 / 1983 ^ 3) :=
by
  have ha_pos : 0 < a := hpos.1
  have hb_pos : 0 < b := hpos.2.1
  have hc_pos : 0 < c := hpos.2.2.1
  have hd_pos : 0 < d := hpos.2.2.2
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb_pos
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd_pos
  have hbdR_pos_factor : (0 : ℝ) < b * d := mul_pos hbR hdR
  have hnum_lt : (a : ℝ) * d + (c : ℝ) * b < (b : ℝ) * d := by
    have h := mul_lt_mul_of_pos_right hfrac hbdR_pos_factor
    field_simp [ne_of_gt hbR, ne_of_gt hdR] at h
    nlinarith
  let N : ℤ := b * d - a * d - c * b
  have hN_pos : 0 < N := by
    have hNposR : (0 : ℝ) < (N : ℝ) := by
      dsimp [N]
      norm_num
      nlinarith
    exact_mod_cast hNposR
  let p : ℤ := b - a
  let q : ℤ := d - c
  have hp_pos : 0 < p := by
    by_contra hnp
    have hp_nonpos : p ≤ 0 := le_of_not_gt hnp
    have hpd_nonpos : p * d ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hp_nonpos (le_of_lt hd_pos)
    have hcb_pos : 0 < c * b := mul_pos hc_pos hb_pos
    have hNle : N ≤ 0 := by
      dsimp [N, p] at hpd_nonpos ⊢
      nlinarith
    exact not_lt_of_ge hNle hN_pos
  have hq_pos : 0 < q := by
    by_contra hnq
    have hq_nonpos : q ≤ 0 := le_of_not_gt hnq
    have hbq_nonpos : b * q ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (le_of_lt hb_pos) hq_nonpos
    have had_pos : 0 < a * d := mul_pos ha_pos hd_pos
    have hNle : N ≤ 0 := by
      dsimp [N, q] at hbq_nonpos ⊢
      nlinarith
    exact not_lt_of_ge hNle hN_pos
  have hbd_bound : b * d < 1983 ^ 3 * N := by
    have hp_ge : 1 ≤ p := by omega
    have hq_ge : 1 ≤ q := by omega
    have hN_ge : 1 ≤ N := by omega
    have hNdef : N = p * q - a * c := by
      dsimp [N, p, q]
      ring
    have hbexpr : b = a + p := by
      dsimp [p]
      ring
    have hdexpr : d = c + q := by
      dsimp [q]
      ring
    rw [hbexpr, hdexpr]
    dsimp [N]
    nlinarith
  have hbdR_pos : (0 : ℝ) < (b * d : ℤ) := by
    exact_mod_cast (mul_pos hb_pos hd_pos)
  have hKpos : (0 : ℝ) < 1983 ^ 3 := by norm_num
  have hboundR : ((b * d : ℤ) : ℝ) < (1983 ^ 3 : ℝ) * (N : ℝ) := by
    exact_mod_cast hbd_bound
  have hsmall : (1 : ℝ) / (1983 ^ 3) < (N : ℝ) / (b * d : ℤ) := by
    rw [div_lt_div_iff₀ hKpos hbdR_pos]
    nlinarith
  have hdiff_eq :
      1 - (a : ℝ) / b - (c : ℝ) / d = (N : ℝ) / (b * d : ℤ) := by
    have hNcast : (N : ℝ) = (b : ℝ) * d - (a : ℝ) * d - (c : ℝ) * b := by
      dsimp [N]
      norm_num
    rw [hNcast]
    field_simp [ne_of_gt hbR, ne_of_gt hdR]
    norm_num
    ring_nf
  rw [hdiff_eq]
  exact hsmall
