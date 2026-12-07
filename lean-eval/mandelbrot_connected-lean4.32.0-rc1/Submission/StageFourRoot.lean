import Submission.StageFourQuartic

namespace Submission.StageFourRoot

open Helpers OrbitPolynomial Transversality

/-- The fourth orbit derivative on the negative real axis. -/
def stageFourDerivativeAtNegative (t : ℝ) : ℝ :=
  1 - 2 * t + 6 * t ^ 2 - 20 * t ^ 3 + 30 * t ^ 4 -
    36 * t ^ 5 + 28 * t ^ 6 - 8 * t ^ 7

theorem continuous_stageFourDerivativeAtNegative :
    Continuous stageFourDerivativeAtNegative := by
  unfold stageFourDerivativeAtNegative
  fun_prop

theorem exists_zero_between_of_sign
    {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : Continuous f) (ha : 0 ≤ f a) (hb : f b ≤ 0) :
    ∃ x ∈ Set.Icc a b, f x = 0 := by
  have hzero : (0 : ℝ) ∈ Set.Icc (f b) (f a) := ⟨hb, ha⟩
  rcases intermediate_value_Icc' hab hf.continuousOn hzero with
    ⟨x, hx, hvalue⟩
  exact ⟨x, hx, hvalue⟩

theorem exists_zero_between_of_reversed_sign
    {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : Continuous f) (ha : f a ≤ 0) (hb : 0 ≤ f b) :
    ∃ x ∈ Set.Icc a b, f x = 0 := by
  have hzero : (0 : ℝ) ∈ Set.Icc (f a) (f b) := ⟨ha, hb⟩
  rcases intermediate_value_Icc hab hf.continuousOn hzero with
    ⟨x, hx, hvalue⟩
  exact ⟨x, hx, hvalue⟩

/-- Three disjoint rational intervals isolate the three real roots of the
degree-seven fourth orbit derivative.  Existence, rather than uniqueness, is
all that the subsequent exact factorization needs. -/
theorem exists_three_real_roots :
    ∃ t₁ t₂ t₃ : ℝ,
      (1769 / 1000 : ℝ) ≤ t₁ ∧ t₁ ≤ 177 / 100 ∧
      (47 / 40 : ℝ) ≤ t₂ ∧ t₂ ≤ 147 / 125 ∧
      (541 / 1000 : ℝ) ≤ t₃ ∧ t₃ ≤ 271 / 500 ∧
      stageFourDerivativeAtNegative t₁ = 0 ∧
      stageFourDerivativeAtNegative t₂ = 0 ∧
      stageFourDerivativeAtNegative t₃ = 0 := by
  have h₁ := exists_zero_between_of_sign
    (f := stageFourDerivativeAtNegative)
    (a := (1769 / 1000 : ℝ)) (b := 177 / 100)
    (by norm_num) continuous_stageFourDerivativeAtNegative
    (by norm_num [stageFourDerivativeAtNegative])
    (by norm_num [stageFourDerivativeAtNegative])
  have h₂ := exists_zero_between_of_reversed_sign
    (f := stageFourDerivativeAtNegative)
    (a := (47 / 40 : ℝ)) (b := 147 / 125)
    (by norm_num) continuous_stageFourDerivativeAtNegative
    (by norm_num [stageFourDerivativeAtNegative])
    (by norm_num [stageFourDerivativeAtNegative])
  have h₃ := exists_zero_between_of_sign
    (f := stageFourDerivativeAtNegative)
    (a := (541 / 1000 : ℝ)) (b := 271 / 500)
    (by norm_num) continuous_stageFourDerivativeAtNegative
    (by norm_num [stageFourDerivativeAtNegative])
    (by norm_num [stageFourDerivativeAtNegative])
  rcases h₁ with ⟨t₁, ht₁, hz₁⟩
  rcases h₂ with ⟨t₂, ht₂, hz₂⟩
  rcases h₃ with ⟨t₃, ht₃, hz₃⟩
  exact
    ⟨t₁, t₂, t₃, ht₁.1, ht₁.2, ht₂.1, ht₂.2, ht₃.1,
      ht₃.2, hz₁, hz₂, hz₃⟩

/-- The real part of the fourth orbit derivative, expanded as a polynomial in
the real and imaginary parts of the parameter. -/
def stageFourRealPart (c : ℂ) : ℝ :=
  1 + 2 * c.re + 6 * c.re ^ 2 - 6 * c.im ^ 2 +
    20 * c.re ^ 3 - 60 * c.re * c.im ^ 2 +
    30 * c.re ^ 4 - 180 * c.re ^ 2 * c.im ^ 2 +
    30 * c.im ^ 4 + 36 * c.re ^ 5 -
    360 * c.re ^ 3 * c.im ^ 2 +
    180 * c.re * c.im ^ 4 + 28 * c.re ^ 6 -
    420 * c.re ^ 4 * c.im ^ 2 +
    420 * c.re ^ 2 * c.im ^ 4 - 28 * c.im ^ 6 +
    8 * c.re ^ 7 - 168 * c.re ^ 5 * c.im ^ 2 +
    280 * c.re ^ 3 * c.im ^ 4 -
    56 * c.re * c.im ^ 6

theorem orbitDerivative_four_re (c : ℂ) :
    (orbitDerivative c 4).re = stageFourRealPart c := by
  norm_num [orbitDerivative_succ, orbit_succ, stageFourRealPart,
    Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, pow_succ]
  ring

/-- The real polynomial left after dividing the imaginary part of the
fourth orbit derivative by the imaginary part of the parameter. -/
def stageFourImaginaryFactor (c : ℂ) : ℝ :=
  2 + 12 * c.re + 60 * c.re ^ 2 - 20 * c.im ^ 2 +
    120 * c.re ^ 3 - 120 * c.re * c.im ^ 2 +
    180 * c.re ^ 4 - 360 * c.re ^ 2 * c.im ^ 2 +
    36 * c.im ^ 4 + 168 * c.re ^ 5 -
    560 * c.re ^ 3 * c.im ^ 2 +
    168 * c.re * c.im ^ 4 + 56 * c.re ^ 6 -
    280 * c.re ^ 4 * c.im ^ 2 +
    168 * c.re ^ 2 * c.im ^ 4 - 8 * c.im ^ 6

theorem orbitDerivative_four_im (c : ℂ) :
    (orbitDerivative c 4).im =
      c.im * stageFourImaginaryFactor c := by
  norm_num [orbitDerivative_succ, orbit_succ, stageFourImaginaryFactor,
    Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, pow_succ]
  ring

/-- At a nonreal fourth-stage critical parameter, the explicit degree-six
imaginary factor vanishes. -/
theorem stageFourImaginaryFactor_eq_zero_of_nonreal
    (c : ℂ) (him : c.im ≠ 0)
    (hzero : orbitDerivative c 4 = 0) :
    stageFourImaginaryFactor c = 0 := by
  have h :
      c.im * stageFourImaginaryFactor c = 0 := by
    simpa only [orbitDerivative_four_im, Complex.zero_im] using
      congrArg Complex.im hzero
  exact (mul_eq_zero.mp h).resolve_left him

/-- The expanded real-part polynomial vanishes at every fourth-stage critical
parameter. -/
theorem stageFourRealPart_eq_zero
    (c : ℂ) (hzero : orbitDerivative c 4 = 0) :
    stageFourRealPart c = 0 := by
  simpa only [orbitDerivative_four_re, Complex.zero_re] using
    congrArg Complex.re hzero

/-- The fourth orbit derivative as a normalized monic degree-seven
polynomial. -/
theorem orbitDerivative_four_eq_polynomial (c : ℂ) :
    orbitDerivative c 4 =
      8 * (c ^ 7 + (7 / 2 : ℂ) * c ^ 6 +
        (9 / 2 : ℂ) * c ^ 5 + (15 / 4 : ℂ) * c ^ 4 +
        (5 / 2 : ℂ) * c ^ 3 + (3 / 4 : ℂ) * c ^ 2 +
        (1 / 4 : ℂ) * c + (1 / 8 : ℂ)) := by
  norm_num [orbitDerivative_succ, orbit_succ]
  ring

set_option maxHeartbeats 2000000 in
/-- Every nonreal root of the fourth orbit derivative lies strictly inside
the unit disk.  The proof isolates the three real roots, divides them out
exactly, and applies the coefficient-box estimate to the remaining quartic. -/
theorem norm_lt_one_of_orbitDerivative_four_eq_zero
    (c : ℂ) (him : c.im ≠ 0)
    (hzero : orbitDerivative c 4 = 0) :
    ‖c‖ < 1 := by
  obtain ⟨t₁, t₂, t₃, ht₁l, ht₁u, ht₂l, ht₂u, ht₃l, ht₃u,
    hroot₁, hroot₂, hroot₃⟩ := exists_three_real_roots
  let A : ℝ := t₁ + t₂ + t₃
  let B : ℝ := t₁ * t₂ + t₁ * t₃ + t₂ * t₃
  let C : ℝ := t₁ * t₂ * t₃
  let a : ℝ := 7 / 2 - A
  let b : ℝ := 9 / 2 - B - A * a
  let d : ℝ := 15 / 4 - C - B * a - A * b
  let e : ℝ := 5 / 2 - C * a - B * b - A * d
  let q₂ : ℝ := 3 / 4 - (C * b + B * d + A * e)
  let q₁ : ℝ := 1 / 4 - (C * d + B * e)
  let q₀ : ℝ := 1 / 8 - C * e
  have hqeval₁ : q₂ * t₁ ^ 2 - q₁ * t₁ + q₀ = 0 := by
    dsimp [q₂, q₁, q₀, A, B, C, a, b, d, e,
      stageFourDerivativeAtNegative] at hroot₁ ⊢
    linear_combination (1 / 8 : ℝ) * hroot₁
  have hqeval₂ : q₂ * t₂ ^ 2 - q₁ * t₂ + q₀ = 0 := by
    dsimp [q₂, q₁, q₀, A, B, C, a, b, d, e,
      stageFourDerivativeAtNegative] at hroot₂ ⊢
    linear_combination (1 / 8 : ℝ) * hroot₂
  have hqeval₃ : q₂ * t₃ ^ 2 - q₁ * t₃ + q₀ = 0 := by
    dsimp [q₂, q₁, q₀, A, B, C, a, b, d, e,
      stageFourDerivativeAtNegative] at hroot₃ ⊢
    linear_combination (1 / 8 : ℝ) * hroot₃
  have ht₁₂ : t₁ ≠ t₂ := by
    intro heq
    rw [heq] at ht₁l
    linarith
  have ht₂₃ : t₂ ≠ t₃ := by
    intro heq
    rw [heq] at ht₂l
    linarith
  have ht₁₃ : t₁ ≠ t₃ := by
    intro heq
    rw [heq] at ht₁l
    linarith
  have hqdiff₁₂ :
      (t₁ - t₂) * (q₂ * (t₁ + t₂) - q₁) = 0 := by
    calc
      (t₁ - t₂) * (q₂ * (t₁ + t₂) - q₁) =
          (q₂ * t₁ ^ 2 - q₁ * t₁ + q₀) -
            (q₂ * t₂ ^ 2 - q₁ * t₂ + q₀) := by ring
      _ = 0 := by rw [hqeval₁, hqeval₂]; ring
  have hqdiff₂₃ :
      (t₂ - t₃) * (q₂ * (t₂ + t₃) - q₁) = 0 := by
    calc
      (t₂ - t₃) * (q₂ * (t₂ + t₃) - q₁) =
          (q₂ * t₂ ^ 2 - q₁ * t₂ + q₀) -
            (q₂ * t₃ ^ 2 - q₁ * t₃ + q₀) := by ring
      _ = 0 := by rw [hqeval₂, hqeval₃]; ring
  have hqlinear₁₂ : q₂ * (t₁ + t₂) - q₁ = 0 :=
    (mul_eq_zero.mp hqdiff₁₂).resolve_left (sub_ne_zero.mpr ht₁₂)
  have hqlinear₂₃ : q₂ * (t₂ + t₃) - q₁ = 0 :=
    (mul_eq_zero.mp hqdiff₂₃).resolve_left (sub_ne_zero.mpr ht₂₃)
  have hq₂product : q₂ * (t₁ - t₃) = 0 := by
    linear_combination hqlinear₁₂ - hqlinear₂₃
  have hq₂zero : q₂ = 0 :=
    (mul_eq_zero.mp hq₂product).resolve_right (sub_ne_zero.mpr ht₁₃)
  have hq₁zero : q₁ = 0 := by
    rw [hq₂zero] at hqlinear₁₂
    linarith
  have hq₀zero : q₀ = 0 := by
    rw [hq₂zero, hq₁zero] at hqeval₁
    simpa using hqeval₁
  have hcoef₆ : A + a = 7 / 2 := by
    dsimp [a]
    ring
  have hcoef₅ : B + A * a + b = 9 / 2 := by
    dsimp [b]
    ring
  have hcoef₄ : C + B * a + A * b + d = 15 / 4 := by
    dsimp [d]
    ring
  have hcoef₃ : C * a + B * b + A * d + e = 5 / 2 := by
    dsimp [e]
    ring
  have hcoef₂ : C * b + B * d + A * e = 3 / 4 := by
    dsimp [q₂] at hq₂zero
    linarith
  have hcoef₁ : C * d + B * e = 1 / 4 := by
    dsimp [q₁] at hq₁zero
    linarith
  have hcoef₀ : C * e = 1 / 8 := by
    dsimp [q₀] at hq₀zero
    linarith
  clear hroot₁ hroot₂ hroot₃ hqeval₁ hqeval₂ hqeval₃
    hqdiff₁₂ hqdiff₂₃ hqlinear₁₂ hqlinear₂₃ hq₂product
    hq₂zero hq₁zero hq₀zero ht₁₂ ht₂₃ ht₁₃ q₂ q₁ q₀
  have hA_lower : (697 / 200 : ℝ) ≤ A := by
    dsimp [A]
    linarith
  have hA_upper : A ≤ (436 / 125 : ℝ) := by
    dsimp [A]
    linarith
  have ht₁0 : 0 ≤ t₁ := by linarith
  have ht₂0 : 0 ≤ t₂ := by linarith
  have ht₃0 : 0 ≤ t₃ := by linarith
  have ht₁₂lower :
      (1769 / 1000 : ℝ) * (47 / 40) ≤ t₁ * t₂ :=
    mul_le_mul ht₁l ht₂l (by norm_num) ht₁0
  have ht₁₃lower :
      (1769 / 1000 : ℝ) * (541 / 1000) ≤ t₁ * t₃ :=
    mul_le_mul ht₁l ht₃l (by norm_num) ht₁0
  have ht₂₃lower :
      (47 / 40 : ℝ) * (541 / 1000) ≤ t₂ * t₃ :=
    mul_le_mul ht₂l ht₃l (by norm_num) ht₂0
  have ht₁₂upper :
      t₁ * t₂ ≤ (177 / 100 : ℝ) * (147 / 125) :=
    mul_le_mul ht₁u ht₂u ht₂0 (by norm_num)
  have ht₁₃upper :
      t₁ * t₃ ≤ (177 / 100 : ℝ) * (271 / 500) :=
    mul_le_mul ht₁u ht₃u ht₃0 (by norm_num)
  have ht₂₃upper :
      t₂ * t₃ ≤ (147 / 125 : ℝ) * (271 / 500) :=
    mul_le_mul ht₂u ht₃u ht₃0 (by norm_num)
  have hB_lower : (367 / 100 : ℝ) < B := by
    dsimp [B]
    norm_num at ht₁₂lower ht₁₃lower ht₂₃lower ⊢
    linarith
  have hB_upper : B < (92 / 25 : ℝ) := by
    dsimp [B]
    norm_num at ht₁₂upper ht₁₃upper ht₂₃upper ⊢
    linarith
  have ht₁₂₃lower :
      (1769 / 1000 : ℝ) * (47 / 40) * (541 / 1000) ≤
        t₁ * t₂ * t₃ :=
    mul_le_mul ht₁₂lower ht₃l (by norm_num)
      (mul_nonneg ht₁0 ht₂0)
  have ht₁₂₃upper :
      t₁ * t₂ * t₃ ≤
        (177 / 100 : ℝ) * (147 / 125) * (271 / 500) :=
    mul_le_mul ht₁₂upper ht₃u ht₃0 (by positivity)
  have hC_lower : (28 / 25 : ℝ) < C := by
    dsimp [C]
    norm_num at ht₁₂₃lower ⊢
    linarith
  have hC_upper : C < (113 / 100 : ℝ) := by
    dsimp [C]
    norm_num at ht₁₂₃upper ⊢
    linarith
  have hA0 : 0 < A := by linarith
  have hC0 : 0 < C := by linarith
  have ha0 : 0 < a := by
    dsimp [a]
    linarith
  have ha : a < 1 / 50 := by
    dsimp [a]
    linarith
  have ha_cent : (1 / 100 : ℝ) < a := by
    dsimp [a]
    linarith
  have hAthree : (3 : ℝ) < A := by linarith
  have hAa :
      (3 / 100 : ℝ) < A * a := by
    calc
      (3 / 100 : ℝ) = 3 * (1 / 100 : ℝ) := by ring
      _ < A * (1 / 100 : ℝ) :=
        mul_lt_mul_of_pos_right hAthree (by norm_num)
      _ < A * a := mul_lt_mul_of_pos_left ha_cent hA0
  have hb : b < 4 / 5 := by
    dsimp [b]
    linarith
  have he0 : 0 < e := by
    by_contra he
    have he' : e ≤ 0 := le_of_not_gt he
    have hCe : C * e ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hC0.le he'
    rw [hcoef₀] at hCe
    norm_num at hCe
  have he : e < 1 / 8 := by
    have heCe : e < C * e := by
      have hCone : (1 : ℝ) < C := by linarith
      simpa only [one_mul] using mul_lt_mul_of_pos_right hCone he0
    rw [hcoef₀] at heCe
    exact heCe
  have he_tenth : (1 / 10 : ℝ) < e := by
    by_contra he'
    have he' : e ≤ 1 / 10 := le_of_not_gt he'
    have hCe :
        C * e < (113 / 100 : ℝ) * (1 / 10) := by
      calc
        C * e < (113 / 100 : ℝ) * e :=
          mul_lt_mul_of_pos_right hC_upper he0
        _ ≤ (113 / 100 : ℝ) * (1 / 10) :=
          mul_le_mul_of_nonneg_left he' (by norm_num)
    rw [hcoef₀] at hCe
    norm_num at hCe
  have hBe : (1 / 4 : ℝ) < B * e := by
    calc
      (1 / 4 : ℝ) < (367 / 100 : ℝ) * (1 / 10) := by norm_num
      _ < B * (1 / 10 : ℝ) :=
        mul_lt_mul_of_pos_right hB_lower (by norm_num)
      _ < B * e := by
        apply mul_lt_mul_of_pos_left he_tenth
        linarith
  have hd0 : d < 0 := by
    by_contra hd'
    have hd' : 0 ≤ d := le_of_not_gt hd'
    have hCd : 0 ≤ C * d := mul_nonneg hC0.le hd'
    linarith [hcoef₁]
  have he_nine : e < (9 / 80 : ℝ) := by
    by_contra he'
    have he' : 9 / 80 ≤ e := le_of_not_gt he'
    have hCe :
        (28 / 25 : ℝ) * (9 / 80) < C * e := by
      calc
        (28 / 25 : ℝ) * (9 / 80) <
            C * (9 / 80 : ℝ) :=
          mul_lt_mul_of_pos_right hC_lower (by norm_num)
        _ ≤ C * e := mul_le_mul_of_nonneg_left he' hC0.le
    rw [hcoef₀] at hCe
    norm_num at hCe
  have hd : -3 / 20 < d := by
    by_contra hd'
    have hd' : d ≤ -3 / 20 := le_of_not_gt hd'
    have hCd :
        C * d < (28 / 25 : ℝ) * (-3 / 20) := by
      calc
        C * d ≤ C * (-3 / 20 : ℝ) :=
          mul_le_mul_of_nonneg_left hd' hC0.le
        _ < (28 / 25 : ℝ) * (-3 / 20) :=
          mul_lt_mul_of_neg_right hC_lower (by norm_num)
    have hBe_upper :
        B * e < (92 / 25 : ℝ) * (9 / 80) := by
      calc
        B * e < (92 / 25 : ℝ) * e :=
          mul_lt_mul_of_pos_right hB_upper he0
        _ < (92 / 25 : ℝ) * (9 / 80) :=
          mul_lt_mul_of_pos_left he_nine (by norm_num)
    linarith [hcoef₁]
  have hfactor :
      c ^ 7 + (7 / 2 : ℂ) * c ^ 6 +
          (9 / 2 : ℂ) * c ^ 5 + (15 / 4 : ℂ) * c ^ 4 +
          (5 / 2 : ℂ) * c ^ 3 + (3 / 4 : ℂ) * c ^ 2 +
          (1 / 4 : ℂ) * c + (1 / 8 : ℂ) =
        (c + (t₁ : ℂ)) * (c + (t₂ : ℂ)) * (c + (t₃ : ℂ)) *
          (c ^ 4 + (a : ℂ) * c ^ 3 + (b : ℂ) * c ^ 2 +
            (d : ℂ) * c + (e : ℂ)) := by
    calc
      c ^ 7 + (7 / 2 : ℂ) * c ^ 6 +
            (9 / 2 : ℂ) * c ^ 5 + (15 / 4 : ℂ) * c ^ 4 +
            (5 / 2 : ℂ) * c ^ 3 + (3 / 4 : ℂ) * c ^ 2 +
            (1 / 4 : ℂ) * c + (1 / 8 : ℂ) =
          c ^ 7 + ((A + a : ℝ) : ℂ) * c ^ 6 +
            ((B + A * a + b : ℝ) : ℂ) * c ^ 5 +
            ((C + B * a + A * b + d : ℝ) : ℂ) * c ^ 4 +
            ((C * a + B * b + A * d + e : ℝ) : ℂ) * c ^ 3 +
            ((C * b + B * d + A * e : ℝ) : ℂ) * c ^ 2 +
            ((C * d + B * e : ℝ) : ℂ) * c +
            ((C * e : ℝ) : ℂ) := by
              rw [hcoef₆, hcoef₅, hcoef₄, hcoef₃, hcoef₂,
                hcoef₁, hcoef₀]
              norm_num
      _ = (c + (t₁ : ℂ)) * (c + (t₂ : ℂ)) * (c + (t₃ : ℂ)) *
            (c ^ 4 + (a : ℂ) * c ^ 3 + (b : ℂ) * c ^ 2 +
              (d : ℂ) * c + (e : ℂ)) := by
              dsimp [A, B, C]
              push_cast
              ring
  have hnormalized :
      c ^ 7 + (7 / 2 : ℂ) * c ^ 6 +
          (9 / 2 : ℂ) * c ^ 5 + (15 / 4 : ℂ) * c ^ 4 +
          (5 / 2 : ℂ) * c ^ 3 + (3 / 4 : ℂ) * c ^ 2 +
          (1 / 4 : ℂ) * c + (1 / 8 : ℂ) = 0 := by
    rw [orbitDerivative_four_eq_polynomial] at hzero
    exact (mul_eq_zero.mp hzero).resolve_left (by norm_num)
  rw [hfactor] at hnormalized
  have ht₁_ne : c + (t₁ : ℂ) ≠ 0 := by
    intro hc
    have hcim := congrArg Complex.im hc
    norm_num at hcim
    exact him hcim
  have ht₂_ne : c + (t₂ : ℂ) ≠ 0 := by
    intro hc
    have hcim := congrArg Complex.im hc
    norm_num at hcim
    exact him hcim
  have ht₃_ne : c + (t₃ : ℂ) ≠ 0 := by
    intro hc
    have hcim := congrArg Complex.im hc
    norm_num at hcim
    exact him hcim
  have hquartic :
      c ^ 4 + (a : ℂ) * c ^ 3 + (b : ℂ) * c ^ 2 +
          (d : ℂ) * c + (e : ℂ) = 0 := by
    exact
      (mul_eq_zero.mp hnormalized).resolve_left
        (mul_ne_zero (mul_ne_zero ht₁_ne ht₂_ne) ht₃_ne)
  exact Submission.StageFourQuartic.norm_lt_one_of_quartic_eq_zero
    ha0 ha hb hd hd0 he0 he him hquartic

/-- The fourth orbit polynomial has all critical values in the radius-two
disk, with the real and nonreal branches now both discharged. -/
theorem criticalValue_four_le_two
    (c : ℂ)
    (hcritical :
      (orbitPolynomial 4).derivative.eval c = 0) :
    ‖(orbitPolynomial 4).eval c‖ ≤ 2 := by
  by_cases him : c.im = 0
  · exact Transversality.criticalValue_four_le_two_of_real_or_norm_le_one
      c hcritical (Or.inl him)
  · have hzero : orbitDerivative c 4 = 0 := by
      simpa only [← Transversality.eval_derivative_orbitPolynomial] using
        hcritical
    exact Transversality.criticalValue_four_le_two_of_real_or_norm_le_one
      c hcritical
      (Or.inr (norm_lt_one_of_orbitDerivative_four_eq_zero c him hzero).le)

end Submission.StageFourRoot
