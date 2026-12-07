import Mathlib

open Set Filter Topology

private lemma putnam_1988_a5_pos_iterate {g : ℝ → ℝ}
    (hg : ∀ x > 0, g (g x) = 6 * x - g x ∧ g x > 0)
    {x : ℝ} (hx : 0 < x) : ∀ n : ℕ, 0 < (g^[n]) x := by
  intro n
  induction n with
  | zero =>
      simpa using hx
  | succ n ih =>
      simpa [Function.iterate_succ_apply'] using (hg ((g^[n]) x) ih).2

private lemma putnam_1988_a5_iterate_rec {g : ℝ → ℝ}
    (hg : ∀ x > 0, g (g x) = 6 * x - g x ∧ g x > 0)
    {x : ℝ} (hx : 0 < x) (n : ℕ) :
    (g^[n + 2]) x = 6 * (g^[n]) x - (g^[n + 1]) x := by
  have hp : 0 < (g^[n]) x := putnam_1988_a5_pos_iterate hg hx n
  have h := (hg ((g^[n]) x) hp).1
  simpa [Function.iterate_succ_apply', Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h

private lemma putnam_1988_a5_iterate_formula {g : ℝ → ℝ}
    (hg : ∀ x > 0, g (g x) = 6 * x - g x ∧ g x > 0)
    {x : ℝ} (hx : 0 < x) : ∀ n : ℕ,
    (g^[n]) x = ((g x + 3 * x) * (2 : ℝ) ^ n + (2 * x - g x) * (-3 : ℝ) ^ n) / 5 := by
  intro n
  induction n using Nat.twoStepInduction with
  | zero =>
      norm_num [Function.iterate_zero_apply]
      ring
  | one =>
      norm_num [Function.iterate_succ_apply', Function.iterate_zero_apply]
      ring
  | more n ih0 ih1 =>
      rw [putnam_1988_a5_iterate_rec hg hx n, ih0, ih1]
      ring

private lemma putnam_1988_a5_coeff_nonneg_of_even_pos {A B : ℝ} (hA : 0 < A)
    (hpos : ∀ n : ℕ, 0 < (A * (4 : ℝ) ^ n + B * (9 : ℝ) ^ n) / 5) :
    0 ≤ B := by
  by_contra hBnot
  have hB : B < 0 := lt_of_not_ge hBnot
  have htarget_pos : 0 < -B / A := div_pos (neg_pos.mpr hB) hA
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one htarget_pos (by norm_num : (4 : ℝ) / 9 < 1)
  have hAne : A ≠ 0 := ne_of_gt hA
  have h9pos : 0 < (9 : ℝ) ^ n := pow_pos (by norm_num) n
  have hmul₁ := mul_lt_mul_of_pos_left hn hA
  have hA_mul : A * (((4 : ℝ) / 9) ^ n) < -B := by
    field_simp [hAne] at hmul₁
    linarith
  have hnum_neg : A * (4 : ℝ) ^ n + B * (9 : ℝ) ^ n < 0 := by
    have hmul₂ := mul_lt_mul_of_pos_right hA_mul h9pos
    rw [div_pow] at hmul₂
    field_simp [ne_of_gt h9pos] at hmul₂
    linarith
  have hnum_pos : 0 < A * (4 : ℝ) ^ n + B * (9 : ℝ) ^ n := by
    have := hpos n
    nlinarith
  linarith

private lemma putnam_1988_a5_coeff_nonpos_of_odd_pos {A B : ℝ} (hA : 0 < A)
    (hpos : ∀ n : ℕ, 0 < (2 * A * (4 : ℝ) ^ n - 3 * B * (9 : ℝ) ^ n) / 5) :
    B ≤ 0 := by
  by_contra hBnot
  have hB : 0 < B := lt_of_not_ge hBnot
  have htarget_pos : 0 < (3 * B) / (2 * A) := by positivity
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one htarget_pos (by norm_num : (4 : ℝ) / 9 < 1)
  have h2Apos : 0 < 2 * A := by positivity
  have h2Ane : 2 * A ≠ 0 := ne_of_gt h2Apos
  have h9pos : 0 < (9 : ℝ) ^ n := pow_pos (by norm_num) n
  have hmul₁ := mul_lt_mul_of_pos_left hn h2Apos
  have hA_mul : 2 * A * (((4 : ℝ) / 9) ^ n) < 3 * B := by
    field_simp [h2Ane] at hmul₁
    linarith
  have hnum_neg : 2 * A * (4 : ℝ) ^ n - 3 * B * (9 : ℝ) ^ n < 0 := by
    have hmul₂ := mul_lt_mul_of_pos_right hA_mul h9pos
    rw [div_pow] at hmul₂
    field_simp [ne_of_gt h9pos] at hmul₂
    linarith
  have hnum_pos : 0 < 2 * A * (4 : ℝ) ^ n - 3 * B * (9 : ℝ) ^ n := by
    have := hpos n
    nlinarith
  linarith

private lemma putnam_1988_a5_unique_value (g : ℝ → ℝ)
    (hg : ∀ x > 0, g (g x) = 6 * x - g x ∧ g x > 0)
    {x : ℝ} (hx : 0 < x) : g x = 2 * x := by
  let A : ℝ := g x + 3 * x
  let B : ℝ := 2 * x - g x
  have hA : 0 < A := by
    have hgx : 0 < g x := (hg x hx).2
    dsimp [A]
    nlinarith
  have heven : ∀ n : ℕ, 0 < (A * (4 : ℝ) ^ n + B * (9 : ℝ) ^ n) / 5 := by
    intro n
    have hp : 0 < (g^[2 * n]) x := putnam_1988_a5_pos_iterate hg hx (2 * n)
    rw [putnam_1988_a5_iterate_formula hg hx (2 * n)] at hp
    have hpow2 : (2 : ℝ) ^ (2 * n) = (4 : ℝ) ^ n := by
      rw [pow_mul]
      norm_num
    have hpow3 : (-3 : ℝ) ^ (2 * n) = (9 : ℝ) ^ n := by
      rw [pow_mul]
      norm_num
    rw [hpow2, hpow3] at hp
    simpa [A, B] using hp
  have hodd : ∀ n : ℕ, 0 < (2 * A * (4 : ℝ) ^ n - 3 * B * (9 : ℝ) ^ n) / 5 := by
    intro n
    have hp : 0 < (g^[2 * n + 1]) x := putnam_1988_a5_pos_iterate hg hx (2 * n + 1)
    rw [putnam_1988_a5_iterate_formula hg hx (2 * n + 1)] at hp
    have hpow2 : (2 : ℝ) ^ (2 * n + 1) = 2 * (4 : ℝ) ^ n := by
      rw [pow_add, pow_mul]
      norm_num
      ring
    have hpow3 : (-3 : ℝ) ^ (2 * n + 1) = -3 * (9 : ℝ) ^ n := by
      rw [pow_add, pow_mul]
      norm_num
      ring
    rw [hpow2, hpow3] at hp
    dsimp [A, B]
    nlinarith
  have hB_nonneg : 0 ≤ B := putnam_1988_a5_coeff_nonneg_of_even_pos hA heven
  have hB_nonpos : B ≤ 0 := putnam_1988_a5_coeff_nonpos_of_odd_pos hA hodd
  have hB : B = 0 := le_antisymm hB_nonpos hB_nonneg
  dsimp [B] at hB
  linarith

/--
Prove that there exists a \emph{unique} function $f$ from the set $\mathrm{R}^+$ of positive real numbers to $\mathrm{R}^+$ such that
\[
f(f(x)) = 6x-f(x)
\]
and
\[
f(x)>0
\]
for all $x>0$.
-/
theorem putnam_1988_a5
: (∃ f : ℝ → ℝ, (∀ x > 0, f (f x) = 6 * x - f x ∧ f x > 0) ∧ (∀ g : ℝ → ℝ, (∀ x > 0, g (g x) = 6 * x - g x ∧ g x > 0) → (∀ x > 0, f x = g x))) :=
by
  refine ⟨fun x => 2 * x, ?_, ?_⟩
  · intro x hx
    constructor
    · ring
    · positivity
  · intro g hg x hx
    symm
    exact putnam_1988_a5_unique_value g hg hx
