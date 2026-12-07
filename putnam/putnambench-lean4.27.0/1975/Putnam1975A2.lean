import Mathlib

open Polynomial

private lemma putnam_1975_a2_root_plus (b c : ℝ) (hd : 0 ≤ b ^ 2 - 4 * c) :
    (X ^ 2 + (C (b : ℂ)) * X + (C (c : ℂ)) : Polynomial ℂ).eval
      (((-b + Real.sqrt (b ^ 2 - 4 * c)) / 2 : ℝ) : ℂ) = 0 := by
  have hsq : (Real.sqrt (b ^ 2 - 4 * c)) ^ 2 = b ^ 2 - 4 * c := by
    rw [Real.sq_sqrt hd]
  ring_nf at hsq
  apply Complex.ext
  · simp [pow_two]
    ring_nf
    nlinarith [hsq]
  · simp [pow_two]

private lemma putnam_1975_a2_root_minus (b c : ℝ) (hd : 0 ≤ b ^ 2 - 4 * c) :
    (X ^ 2 + (C (b : ℂ)) * X + (C (c : ℂ)) : Polynomial ℂ).eval
      (((-b - Real.sqrt (b ^ 2 - 4 * c)) / 2 : ℝ) : ℂ) = 0 := by
  have hsq : (Real.sqrt (b ^ 2 - 4 * c)) ^ 2 = b ^ 2 - 4 * c := by
    rw [Real.sq_sqrt hd]
  ring_nf at hsq
  apply Complex.ext
  · simp [pow_two]
    ring_nf
    nlinarith [hsq]
  · simp [pow_two]

private lemma putnam_1975_a2_root_nonreal (b c : ℝ) (hd : b ^ 2 - 4 * c < 0) :
    (X ^ 2 + (C (b : ℂ)) * X + (C (c : ℂ)) : Polynomial ℂ).eval
      (((-b / 2 : ℝ) : ℂ) + ((Real.sqrt (-b ^ 2 + c * 4) / 2 : ℝ) : ℂ) * Complex.I) = 0 := by
  have hnonneg : 0 ≤ -b ^ 2 + c * 4 := by nlinarith
  have hsq : (Real.sqrt (-b ^ 2 + c * 4)) ^ 2 = -b ^ 2 + c * 4 := by
    rw [Real.sq_sqrt hnonneg]
  apply Complex.ext
  · simp [pow_two]
    ring_nf
    nlinarith [hsq]
  · simp [pow_two]
    ring

private lemma putnam_1975_a2_nonreal_normSq (b c : ℝ) (hd : b ^ 2 - 4 * c < 0) :
    Complex.normSq
      (((-b / 2 : ℝ) : ℂ) + ((Real.sqrt (-b ^ 2 + c * 4) / 2 : ℝ) : ℂ) * Complex.I) = c := by
  have hnonneg : 0 ≤ -b ^ 2 + c * 4 := by nlinarith
  have hsq : (Real.sqrt (-b ^ 2 + c * 4)) ^ 2 = -b ^ 2 + c * 4 := by
    rw [Real.sq_sqrt hnonneg]
  rw [Complex.normSq_add_mul_I]
  ring_nf
  nlinarith [hsq]

private lemma putnam_1975_a2_real_root_abs_lt_one {b c x : ℝ}
    (hc : c < 1) (hm : c - b > -1) (hp : c + b > -1)
    (hxroot : x ^ 2 + b * x + c = 0) : |x| < 1 := by
  have hm' : 0 < 1 - b + c := by linarith
  have hp' : 0 < 1 + b + c := by linarith
  by_contra hlt
  have hge : 1 ≤ |x| := by linarith [le_of_not_gt hlt]
  rcases (le_abs.mp hge) with hxpos | hxneg
  · let y : ℝ := -b - x
    have hyprod : x * y = c := by
      dsimp [y]
      nlinarith [hxroot]
    have hfactor : (1 - x) * (1 - y) = 1 + b + c := by
      dsimp [y]
      nlinarith [hyprod]
    have hygt : 1 < y := by
      by_contra hy
      have hy_le : y ≤ 1 := le_of_not_gt hy
      have hx_nonpos : 1 - x ≤ 0 := by linarith
      have hy_nonneg : 0 ≤ 1 - y := by linarith
      have hprod_nonpos : (1 - x) * (1 - y) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hx_nonpos hy_nonneg
      nlinarith [hfactor, hp', hprod_nonpos]
    have hxy_ge : 1 ≤ x * y := by
      have hmul : 1 * 1 ≤ x * y :=
        mul_le_mul hxpos hygt.le (by norm_num) (by nlinarith)
      nlinarith
    nlinarith [hyprod, hc, hxy_ge]
  · have hxle : x ≤ -1 := by linarith
    let y : ℝ := -b - x
    have hyprod : x * y = c := by
      dsimp [y]
      nlinarith [hxroot]
    have hfactor : (1 + x) * (1 + y) = 1 - b + c := by
      dsimp [y]
      nlinarith [hyprod]
    have hylt : y < -1 := by
      by_contra hy
      have hy_ge : -1 ≤ y := by linarith [le_of_not_gt hy]
      have hx_nonpos : 1 + x ≤ 0 := by linarith
      have hy_nonneg : 0 ≤ 1 + y := by linarith
      have hprod_nonpos : (1 + x) * (1 + y) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hx_nonpos hy_nonneg
      nlinarith [hfactor, hm', hprod_nonpos]
    have hxy_ge : 1 ≤ x * y := by
      have hxnegpos : 1 ≤ -x := by linarith
      have hynegpos : 1 ≤ -y := by linarith
      have hmul : 1 * 1 ≤ (-x) * (-y) :=
        mul_le_mul hxnegpos hynegpos (by norm_num) (by nlinarith)
      nlinarith
    nlinarith [hyprod, hc, hxy_ge]

abbrev putnam_1975_a2_solution : (ℝ × ℝ) → Prop :=
  fun (b, c) => c < 1 ∧ c - b > -1 ∧ c + b > -1
/--
For which ordered pairs $(b, c)$ of real numbers do both roots of $z^2 + bz + c$ lie strictly inside the unit disk (i.e., $\{|z| < 1\}$) in the complex plane?
-/
theorem putnam_1975_a2
: ∀ b c : ℝ, (∀ z : ℂ, (X^2 + (C (b : ℂ))*X + (C (c : ℂ)) : Polynomial ℂ).eval z = 0 → ‖z‖ < 1) ↔ putnam_1975_a2_solution (b, c) :=
by
  intro b c
  constructor
  · intro h
    by_cases hd : 0 ≤ b ^ 2 - 4 * c
    · set x : ℝ := (-b + Real.sqrt (b ^ 2 - 4 * c)) / 2 with hx
      set y : ℝ := (-b - Real.sqrt (b ^ 2 - 4 * c)) / 2 with hy
      have hxroot :
          (X ^ 2 + (C (b : ℂ)) * X + (C (c : ℂ)) : Polynomial ℂ).eval (x : ℂ) = 0 := by
        rw [hx]
        exact putnam_1975_a2_root_plus b c hd
      have hyroot :
          (X ^ 2 + (C (b : ℂ)) * X + (C (c : ℂ)) : Polynomial ℂ).eval (y : ℂ) = 0 := by
        rw [hy]
        exact putnam_1975_a2_root_minus b c hd
      have hxabs : |x| < 1 := by
        simpa using h (x : ℂ) hxroot
      have hyabs : |y| < 1 := by
        simpa using h (y : ℂ) hyroot
      rcases abs_lt.mp hxabs with ⟨hxneg, hxlt⟩
      rcases abs_lt.mp hyabs with ⟨hyneg, hylt⟩
      have hsq : (Real.sqrt (b ^ 2 - 4 * c)) ^ 2 = b ^ 2 - 4 * c := by
        rw [Real.sq_sqrt hd]
      have hsum : x + y = -b := by
        rw [hx, hy]
        ring
      have hprod : x * y = c := by
        rw [hx, hy]
        ring_nf
        ring_nf at hsq
        nlinarith [hsq]
      have hc : c < 1 := by
        nlinarith [hprod, sq_nonneg (x - y), sq_nonneg (x + y)]
      have hp' : 0 < (1 - x) * (1 - y) := by
        have hx1 : 0 < 1 - x := by nlinarith
        have hy1 : 0 < 1 - y := by nlinarith
        exact mul_pos hx1 hy1
      have hm' : 0 < (1 + x) * (1 + y) := by
        have hx1 : 0 < 1 + x := by nlinarith
        have hy1 : 0 < 1 + y := by nlinarith
        exact mul_pos hx1 hy1
      exact ⟨hc, by nlinarith, by nlinarith⟩
    · have hdlt : b ^ 2 - 4 * c < 0 := lt_of_not_ge hd
      set z : ℂ :=
        ((-b / 2 : ℝ) : ℂ) + ((Real.sqrt (-b ^ 2 + c * 4) / 2 : ℝ) : ℂ) * Complex.I with hz
      have hzroot :
          (X ^ 2 + (C (b : ℂ)) * X + (C (c : ℂ)) : Polynomial ℂ).eval z = 0 := by
        rw [hz]
        exact putnam_1975_a2_root_nonreal b c hdlt
      have hznorm : ‖z‖ < 1 := h z hzroot
      have hnormsq : Complex.normSq z = c := by
        rw [hz]
        exact putnam_1975_a2_nonreal_normSq b c hdlt
      have hc : c < 1 := by
        have hsqnorm : Complex.normSq z < 1 := by
          rw [Complex.normSq_eq_norm_sq]
          nlinarith [norm_nonneg z]
        nlinarith
      have hgap : 0 < c - b ^ 2 / 4 := by nlinarith
      exact ⟨hc,
        by
          have hs : 0 ≤ (1 - b / 2) ^ 2 := sq_nonneg (1 - b / 2)
          nlinarith,
        by
          have hs : 0 ≤ (1 + b / 2) ^ 2 := sq_nonneg (1 + b / 2)
          nlinarith⟩
  · rintro ⟨hc, hm, hp⟩ z hz
    have hre : z.re ^ 2 - z.im ^ 2 + b * z.re + c = 0 := by
      have h0 := congrArg Complex.re hz
      simpa [pow_two] using h0
    have him : z.im * (2 * z.re + b) = 0 := by
      have h0 := congrArg Complex.im hz
      simp [pow_two] at h0
      ring_nf at h0 ⊢
      exact h0
    by_cases hzi : z.im = 0
    · have hxroot : z.re ^ 2 + b * z.re + c = 0 := by nlinarith
      have hxabs : |z.re| < 1 := putnam_1975_a2_real_root_abs_lt_one hc hm hp hxroot
      have hzreal : z = (z.re : ℂ) := by
        apply Complex.ext <;> simp [hzi]
      rw [hzreal]
      simpa using hxabs
    · have hx : 2 * z.re + b = 0 := (mul_eq_zero.mp him).resolve_left hzi
      have hnormsq : Complex.normSq z = c := by
        have hb : b = -2 * z.re := by linarith
        subst b
        rw [Complex.normSq_apply]
        nlinarith
      rw [← sq_lt_one_iff₀ (norm_nonneg z)]
      rw [← Complex.normSq_eq_norm_sq, hnormsq]
      exact hc
