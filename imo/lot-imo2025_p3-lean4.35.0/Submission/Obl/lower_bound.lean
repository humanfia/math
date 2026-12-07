import Mathlib
import ChallengeDeps
set_option linter.unusedVariables false

/-!
# `Submission.lower_bound`

A bonza function `F` with `F 4 = 16 = 4 * 4`: take
`F n = 1` for odd `n`, `F n = 4` for `n ≡ 2 (mod 4)` and `F n = 16` for `4 ∣ n`.

For this function, the divisibility required by `Bonza` reduces to the following
elementary facts:
* for odd `b`, `8 ∣ b ^ 2 - 1` and `16 ∣ b ^ 4 - 1`;
* hence for odd `b` and even `a`, `4 ∣ b ^ a - 1`, and if `4 ∣ a` then `16 ∣ b ^ a - 1`;
* for even `b`, `4 ∣ b ^ a` when `2 ≤ a`, and `16 ∣ b ^ a` when `4 ≤ a`.
-/

namespace Submission.Obl.lower_bound

/-- The candidate function, valued in `ℕ`. -/
def f (n : ℕ+) : ℕ := if 4 ∣ (n : ℕ) then 16 else if 2 ∣ (n : ℕ) then 4 else 1

lemma f_pos (n : ℕ+) : 0 < f n := by
  unfold f
  split_ifs <;> norm_num

/-- The candidate bonza function. -/
def F (n : ℕ+) : ℕ+ := ⟨f n, f_pos n⟩

@[simp] lemma F_coe (n : ℕ+) : ((F n : ℕ+) : ℕ) = f n := rfl

lemma f_eq_one {n : ℕ+} (h : ¬ 2 ∣ (n : ℕ)) : f n = 1 := by
  unfold f
  have h4 : ¬ 4 ∣ (n : ℕ) := fun h4 => h (dvd_trans (by norm_num : 2 ∣ 4) h4)
  rw [if_neg h4, if_neg h]

lemma f_eq_four {n : ℕ+} (h2 : 2 ∣ (n : ℕ)) (h4 : ¬ 4 ∣ (n : ℕ)) : f n = 4 := by
  unfold f
  rw [if_neg h4, if_pos h2]

lemma f_eq_sixteen {n : ℕ+} (h4 : 4 ∣ (n : ℕ)) : f n = 16 := by
  unfold f
  rw [if_pos h4]

/-- For even `n`, `f n` is divisible by `4` (it is `4` or `16`). -/
lemma four_dvd_f_of_even {n : ℕ+} (h2 : 2 ∣ (n : ℕ)) : (4 : ℤ) ∣ (f n : ℤ) := by
  by_cases h4 : 4 ∣ (n : ℕ)
  · rw [f_eq_sixteen h4]; norm_num
  · rw [f_eq_four h2 h4]; norm_num

/-! ### Elementary power congruences -/

lemma eight_dvd_sq_sub_one {b : ℕ} (hb : Odd b) : (8 : ℤ) ∣ (b : ℤ) ^ 2 - 1 :=
  Int.eight_dvd_sq_sub_one_of_odd hb.natCast

lemma sixteen_dvd_four_pow_sub_one {b : ℕ} (hb : Odd b) : (16 : ℤ) ∣ (b : ℤ) ^ 4 - 1 := by
  have h8 : (8 : ℤ) ∣ (b : ℤ) ^ 2 - 1 := eight_dvd_sq_sub_one hb
  have h2 : (2 : ℤ) ∣ (b : ℤ) ^ 2 + 1 := by
    have ho : Odd ((b : ℤ) ^ 2) := hb.natCast.pow
    exact even_iff_two_dvd.mp ho.add_one
  have hprod : (16 : ℤ) ∣ ((b : ℤ) ^ 2 - 1) * ((b : ℤ) ^ 2 + 1) := by
    obtain ⟨x, hx⟩ := h8
    obtain ⟨y, hy⟩ := h2
    exact ⟨x * y, by rw [hx, hy]; ring⟩
  have hfac : (b : ℤ) ^ 4 - 1 = ((b : ℤ) ^ 2 - 1) * ((b : ℤ) ^ 2 + 1) := by ring
  rw [hfac]
  exact hprod

/-- For odd `b` and even `a`, `4 ∣ b ^ a - 1`. -/
lemma four_dvd_pow_sub_one {b a : ℕ} (hb : Odd b) (ha : Even a) :
    (4 : ℤ) ∣ (b : ℤ) ^ a - 1 := by
  obtain ⟨m, rfl⟩ := even_iff_exists_two_mul.mp ha
  have h4 : (4 : ℤ) ∣ (b : ℤ) ^ 2 - 1 :=
    dvd_trans (by norm_num : (4 : ℤ) ∣ 8) (eight_dvd_sq_sub_one hb)
  have hdvd : ((b : ℤ) ^ 2 - 1) ∣ ((b : ℤ) ^ 2) ^ m - 1 := by
    simpa using sub_dvd_pow_sub_pow ((b : ℤ) ^ 2) (1 : ℤ) m
  rw [pow_mul]
  exact dvd_trans h4 hdvd

/-- For odd `b` and `4 ∣ a`, `16 ∣ b ^ a - 1`. -/
lemma sixteen_dvd_pow_sub_one {b a : ℕ} (hb : Odd b) (ha : 4 ∣ a) :
    (16 : ℤ) ∣ (b : ℤ) ^ a - 1 := by
  obtain ⟨m, rfl⟩ := ha
  have h16 : (16 : ℤ) ∣ (b : ℤ) ^ 4 - 1 := sixteen_dvd_four_pow_sub_one hb
  have hdvd : ((b : ℤ) ^ 4 - 1) ∣ ((b : ℤ) ^ 4) ^ m - 1 := by
    simpa using sub_dvd_pow_sub_pow ((b : ℤ) ^ 4) (1 : ℤ) m
  rw [pow_mul]
  exact dvd_trans h16 hdvd

lemma four_dvd_two_pow {a : ℕ} (ha : 2 ≤ a) : (4 : ℤ) ∣ (2 : ℤ) ^ a := by
  obtain ⟨k, rfl⟩ : ∃ k, a = 2 + k := ⟨a - 2, by omega⟩
  rw [pow_add]
  norm_num

lemma sixteen_dvd_two_pow {a : ℕ} (ha : 4 ≤ a) : (16 : ℤ) ∣ (2 : ℤ) ^ a := by
  obtain ⟨k, rfl⟩ : ∃ k, a = 4 + k := ⟨a - 4, by omega⟩
  rw [pow_add]
  norm_num

lemma four_dvd_pow_of_even {b a : ℕ} (hb : 2 ∣ b) (ha : 2 ≤ a) :
    (4 : ℤ) ∣ (b : ℤ) ^ a := by
  obtain ⟨c, rfl⟩ := hb
  have h2a : (4 : ℤ) ∣ (2 : ℤ) ^ a := four_dvd_two_pow ha
  have hpow : ((2 * c : ℕ) : ℤ) ^ a = (2 : ℤ) ^ a * (c : ℤ) ^ a := by
    push_cast
    rw [mul_pow]
  rw [hpow]
  exact dvd_mul_of_dvd_left h2a _

lemma sixteen_dvd_pow_of_even {b a : ℕ} (hb : 2 ∣ b) (ha : 4 ≤ a) :
    (16 : ℤ) ∣ (b : ℤ) ^ a := by
  obtain ⟨c, rfl⟩ := hb
  have h2a : (16 : ℤ) ∣ (2 : ℤ) ^ a := sixteen_dvd_two_pow ha
  have hpow : ((2 * c : ℕ) : ℤ) ^ a = (2 : ℤ) ^ a * (c : ℤ) ^ a := by
    push_cast
    rw [mul_pow]
  rw [hpow]
  exact dvd_mul_of_dvd_left h2a _

lemma four_dvd_pow_four_of_four_dvd {x : ℤ} (h : (4 : ℤ) ∣ x) : (4 : ℤ) ∣ x ^ 4 := by
  obtain ⟨c, rfl⟩ := h
  exact ⟨4 ^ 3 * c ^ 4, by ring⟩

lemma sixteen_dvd_pow_sixteen_of_four_dvd {x : ℤ} (h : (4 : ℤ) ∣ x) : (16 : ℤ) ∣ x ^ 16 := by
  obtain ⟨c, rfl⟩ := h
  exact ⟨4 ^ 14 * c ^ 16, by ring⟩

/-! ### `F` is bonza -/

lemma bonza_f : ∀ a b : ℕ+, (f a : ℤ) ∣ (b : ℤ) ^ (a : ℕ) - (f b : ℤ) ^ f a := by
  intro a b
  by_cases ha2 : 2 ∣ (a : ℕ)
  · have haeven : Even (a : ℕ) := even_iff_two_dvd.mpr ha2
    by_cases ha4 : 4 ∣ (a : ℕ)
    · -- `f a = 16`
      have hfa : f a = 16 := f_eq_sixteen ha4
      rw [hfa]
      by_cases hb2 : 2 ∣ (b : ℕ)
      · -- `b` even: both terms are divisible by `16`
        have h1 : (16 : ℤ) ∣ (b : ℤ) ^ (a : ℕ) :=
          sixteen_dvd_pow_of_even hb2 (Nat.le_of_dvd a.pos ha4)
        have h2 : (16 : ℤ) ∣ (f b : ℤ) ^ 16 :=
          sixteen_dvd_pow_sixteen_of_four_dvd (four_dvd_f_of_even hb2)
        exact dvd_sub h1 h2
      · -- `b` odd: `f b = 1` and `16 ∣ b ^ a - 1`
        have hbodd : Odd (b : ℕ) := by
          rw [← Nat.not_even_iff_odd]
          rwa [even_iff_two_dvd]
        rw [f_eq_one hb2]
        simpa using sixteen_dvd_pow_sub_one hbodd ha4
    · -- `f a = 4`
      have hfa : f a = 4 := f_eq_four ha2 ha4
      rw [hfa]
      by_cases hb2 : 2 ∣ (b : ℕ)
      · -- `b` even: both terms are divisible by `4`
        have h1 : (4 : ℤ) ∣ (b : ℤ) ^ (a : ℕ) :=
          four_dvd_pow_of_even hb2 (Nat.le_of_dvd a.pos ha2)
        have h2 : (4 : ℤ) ∣ (f b : ℤ) ^ 4 :=
          four_dvd_pow_four_of_four_dvd (four_dvd_f_of_even hb2)
        exact dvd_sub h1 h2
      · -- `b` odd: `f b = 1` and `4 ∣ b ^ a - 1`
        have hbodd : Odd (b : ℕ) := by
          rw [← Nat.not_even_iff_odd]
          rwa [even_iff_two_dvd]
        rw [f_eq_one hb2]
        simpa using four_dvd_pow_sub_one hbodd haeven
  · -- `a` odd: `f a = 1`
    rw [f_eq_one ha2]
    exact one_dvd _

lemma bonza_F : Bonza F := by
  intro a b
  simpa using bonza_f a b

end Submission.Obl.lower_bound

theorem Submission.lower_bound : ∃ f : ℕ+ → ℕ+, Bonza f ∧ ∃ n : ℕ+, (f n : ℝ) = 4 * (n : ℝ) := by
  refine ⟨Submission.Obl.lower_bound.F, Submission.Obl.lower_bound.bonza_F, 4, ?_⟩
  norm_num [Submission.Obl.lower_bound.F, Submission.Obl.lower_bound.f]
