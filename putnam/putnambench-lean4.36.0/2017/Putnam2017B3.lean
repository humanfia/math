import Mathlib

open Topology Filter
open scoped BigOperators

namespace Putnam2017B3Corrected

noncomputable section

lemma coeff_nonneg {c : ℕ → ℝ} (hc : ∀ n, c n = 0 ∨ c n = 1) (n : ℕ) :
    0 ≤ c n := by
  rcases hc n with h | h <;> simp [h]

lemma coeff_le_one {c : ℕ → ℝ} (hc : ∀ n, c n = 0 ∨ c n = 1) (n : ℕ) :
    c n ≤ 1 := by
  rcases hc n with h | h <;> simp [h]

lemma abs_coeff_le_one {c : ℕ → ℝ} (hc : ∀ n, c n = 0 ∨ c n = 1) (n : ℕ) :
    |c n| ≤ 1 := by
  rw [abs_of_nonneg (coeff_nonneg hc n)]
  exact coeff_le_one hc n

lemma summable_coeff_mul_pow {c : ℕ → ℝ} (hc : ∀ n, c n = 0 ∨ c n = 1)
    {x : ℝ} (hx : |x| < 1) : Summable (fun n : ℕ ↦ c n * x ^ n) := by
  apply Summable.of_norm_bounded
    (f := fun n : ℕ ↦ c n * x ^ n)
    (g := fun n : ℕ ↦ |x| ^ n)
    (summable_geometric_of_norm_lt_one (by simpa using hx))
  intro n
  rw [Real.norm_eq_abs, abs_mul, abs_pow]
  exact mul_le_of_le_one_left (pow_nonneg (abs_nonneg x) n) (abs_coeff_le_one hc n)

/-- The binary tail beginning at coefficient `n`, rescaled so its first
coefficient has weight one. -/
def binaryTail (c : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑' k : ℕ, c (n + k) * (1 / 2 : ℝ) ^ k

lemma summable_binaryTail {c : ℕ → ℝ} (hc : ∀ n, c n = 0 ∨ c n = 1) (n : ℕ) :
    Summable (fun k : ℕ ↦ c (n + k) * (1 / 2 : ℝ) ^ k) := by
  apply summable_coeff_mul_pow (c := fun k ↦ c (n + k))
  · intro k
    exact hc (n + k)
  · norm_num

lemma binaryTail_nonneg {c : ℕ → ℝ} (hc : ∀ n, c n = 0 ∨ c n = 1) (n : ℕ) :
    0 ≤ binaryTail c n := by
  exact tsum_nonneg fun k ↦ mul_nonneg (coeff_nonneg hc (n + k)) (by positivity)

lemma binaryTail_le_two {c : ℕ → ℝ} (hc : ∀ n, c n = 0 ∨ c n = 1) (n : ℕ) :
    binaryTail c n ≤ 2 := by
  rw [binaryTail]
  calc
    (∑' k : ℕ, c (n + k) * (1 / 2 : ℝ) ^ k) ≤
        ∑' k : ℕ, (1 / 2 : ℝ) ^ k := by
      exact (summable_binaryTail hc n).tsum_le_tsum
        (fun k ↦ mul_le_of_le_one_left (by positivity) (coeff_le_one hc (n + k)))
        (summable_geometric_of_norm_lt_one (by norm_num))
    _ = 2 := tsum_geometric_two

lemma binaryTail_recurrence {c : ℕ → ℝ} (hc : ∀ n, c n = 0 ∨ c n = 1) (n : ℕ) :
    binaryTail c n = c n + (1 / 2 : ℝ) * binaryTail c (n + 1) := by
  rw [binaryTail, ← (summable_binaryTail hc n).sum_add_tsum_nat_add 1]
  simp only [Finset.sum_range_one, Nat.add_zero, pow_zero, mul_one]
  apply congrArg (fun z : ℝ ↦ c n + z)
  calc
    (∑' i : ℕ, c (n + (i + 1)) * (1 / 2 : ℝ) ^ (i + 1)) =
        ∑' k : ℕ, (1 / 2 : ℝ) * (c (n + 1 + k) * (1 / 2 : ℝ) ^ k) := by
      apply tsum_congr
      intro k
      have hidx : n + (k + 1) = n + 1 + k := by omega
      rw [hidx, pow_succ]
      ring
    _ = (1 / 2 : ℝ) * binaryTail c (n + 1) := by
      rw [tsum_mul_left, binaryTail]

lemma binaryTail_zero_forces_coeff_zero {c : ℕ → ℝ}
    (hc : ∀ n, c n = 0 ∨ c n = 1) {n : ℕ} (hzero : binaryTail c n = 0) :
    c n = 0 := by
  have hrec := binaryTail_recurrence hc n
  have htail := binaryTail_nonneg hc (n + 1)
  rcases hc n with h | h
  · exact h
  · rw [hzero, h] at hrec
    linarith

lemma binaryTail_two_forces_coeff_one {c : ℕ → ℝ}
    (hc : ∀ n, c n = 0 ∨ c n = 1) {n : ℕ} (htwo : binaryTail c n = 2) :
    c n = 1 := by
  have hrec := binaryTail_recurrence hc n
  have htail := binaryTail_le_two hc (n + 1)
  rcases hc n with h | h
  · rw [htwo, h] at hrec
    linarith
  · exact h

lemma binaryTail_next_eq_zero {c : ℕ → ℝ}
    (hc : ∀ n, c n = 0 ∨ c n = 1) {n : ℕ} (hzero : binaryTail c n = 0) :
    binaryTail c (n + 1) = 0 := by
  have hrec := binaryTail_recurrence hc n
  rw [hzero, binaryTail_zero_forces_coeff_zero hc hzero] at hrec
  linarith

lemma binaryTail_next_eq_two {c : ℕ → ℝ}
    (hc : ∀ n, c n = 0 ∨ c n = 1) {n : ℕ} (htwo : binaryTail c n = 2) :
    binaryTail c (n + 1) = 2 := by
  have hrec := binaryTail_recurrence hc n
  rw [htwo, binaryTail_two_forces_coeff_one hc htwo] at hrec
  linarith

lemma binaryTail_eq_zero_propagates {c : ℕ → ℝ}
    (hc : ∀ n, c n = 0 ∨ c n = 1) {n : ℕ} (hzero : binaryTail c n = 0) :
    ∀ k, binaryTail c (n + k) = 0 := by
  intro k
  induction k with
  | zero => simpa using hzero
  | succ k ih =>
      rw [Nat.add_succ]
      exact binaryTail_next_eq_zero hc ih

lemma binaryTail_eq_two_propagates {c : ℕ → ℝ}
    (hc : ∀ n, c n = 0 ∨ c n = 1) {n : ℕ} (htwo : binaryTail c n = 2) :
    ∀ k, binaryTail c (n + k) = 2 := by
  intro k
  induction k with
  | zero => simpa using htwo
  | succ k ih =>
      rw [Nat.add_succ]
      exact binaryTail_next_eq_two hc ih

lemma binaryTail_eq_one_eventually_constant {c : ℕ → ℝ}
    (hc : ∀ n, c n = 0 ∨ c n = 1) {n : ℕ} (hone : binaryTail c n = 1) :
    (∀ k, c (n + 1 + k) = 0) ∨ (∀ k, c (n + 1 + k) = 1) := by
  have hrec := binaryTail_recurrence hc n
  rcases hc n with hcn | hcn
  · right
    have htwo : binaryTail c (n + 1) = 2 := by
      rw [hone, hcn] at hrec
      linarith
    intro k
    exact binaryTail_two_forces_coeff_one hc (binaryTail_eq_two_propagates hc htwo k)
  · left
    have hzero : binaryTail c (n + 1) = 0 := by
      rw [hone, hcn] at hrec
      linarith
    intro k
    exact binaryTail_zero_forces_coeff_zero hc (binaryTail_eq_zero_propagates hc hzero k)

lemma binaryTail_zero_eq_full_series {c : ℕ → ℝ} :
    binaryTail c 0 = ∑' n : ℕ, c n * (1 / 2 : ℝ) ^ n := by
  simp [binaryTail]

/-- The integer represented by a binary coefficient. -/
def coeffInt (c : ℕ → ℝ) (n : ℕ) : ℤ :=
  if c n = 0 then 0 else 1

lemma coeffInt_cast {c : ℕ → ℝ} (hc : ∀ n, c n = 0 ∨ c n = 1) (n : ℕ) :
    (coeffInt c n : ℝ) = c n := by
  rcases hc n with h | h <;> simp [coeffInt, h]

/-- If `binaryTail c 0 = a / b`, multiplying every binary tail by `b`
produces this integer-valued recurrence. -/
def binaryState (c : ℕ → ℝ) (a b : ℤ) : ℕ → ℤ
  | 0 => a
  | n + 1 => 2 * (binaryState c a b n - b * coeffInt c n)

lemma binaryState_cast_eq_binaryTail {c : ℕ → ℝ}
    (hc : ∀ n, c n = 0 ∨ c n = 1) {a b : ℤ} (hb : b ≠ 0)
    (hzero : binaryTail c 0 = (a : ℝ) / (b : ℝ)) :
    ∀ n, (binaryState c a b n : ℝ) = (b : ℝ) * binaryTail c n := by
  intro n
  induction n with
  | zero =>
      change (a : ℝ) = (b : ℝ) * binaryTail c 0
      rw [hzero]
      field_simp
  | succ n ih =>
      have hrec := binaryTail_recurrence hc n
      simp only [binaryState, Int.cast_mul, Int.cast_ofNat, Int.cast_sub,
        coeffInt_cast hc, ih]
      calc
        (2 : ℝ) * ((b : ℝ) * binaryTail c n - (b : ℝ) * c n) =
            (b : ℝ) * (2 * (binaryTail c n - c n)) := by ring
        _ = (b : ℝ) * binaryTail c (n + 1) := by
          congr 1
          linarith

lemma binaryTail_eq_forces_step {c : ℕ → ℝ}
    (hc : ∀ n, c n = 0 ∨ c n = 1) {n m : ℕ}
    (hne : binaryTail c n ≠ 1)
    (heq : binaryTail c n = binaryTail c m) :
    c n = c m ∧ binaryTail c (n + 1) = binaryTail c (m + 1) := by
  have hnrec := binaryTail_recurrence hc n
  have hmrec := binaryTail_recurrence hc m
  have hcoeff : c n = c m := by
    rcases hc n with hn | hn <;> rcases hc m with hm | hm
    · exact hn.trans hm.symm
    · exfalso
      apply hne
      rw [hn] at hnrec
      rw [hm] at hmrec
      have hnle := binaryTail_le_two hc (n + 1)
      have hmnonneg := binaryTail_nonneg hc (m + 1)
      linarith
    · exfalso
      apply hne
      rw [hn] at hnrec
      rw [hm] at hmrec
      have hnnonneg := binaryTail_nonneg hc (n + 1)
      have hmle := binaryTail_le_two hc (m + 1)
      linarith
    · exact hn.trans hm.symm
  refine ⟨hcoeff, ?_⟩
  linarith

lemma binary_eventually_periodic_of_rational {c : ℕ → ℝ}
    (hc : ∀ n, c n = 0 ∨ c n = 1) {a b : ℤ} (hb : b ≠ 0)
    (hzero : binaryTail c 0 = (a : ℝ) / (b : ℝ)) :
    ∃ N p : ℕ, 0 < p ∧ ∀ k, c (N + k) = c (N + p + k) := by
  classical
  by_cases hone : ∃ n, binaryTail c n = 1
  · obtain ⟨n, hn⟩ := hone
    rcases binaryTail_eq_one_eventually_constant hc hn with hconst | hconst
    · refine ⟨n + 1, 1, by omega, ?_⟩
      intro k
      rw [hconst k]
      have hk := hconst (k + 1)
      simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hk.symm
    · refine ⟨n + 1, 1, by omega, ?_⟩
      intro k
      rw [hconst k]
      have hk := hconst (k + 1)
      simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hk.symm
  · have hne : ∀ n, binaryTail c n ≠ 1 := by
      intro n hn
      exact hone ⟨n, hn⟩
    have hstate := binaryState_cast_eq_binaryTail hc hb hzero
    have hzmem : ∀ n, binaryState c a b n ∈
        Set.Icc (min 0 (2 * b)) (max 0 (2 * b)) := by
      intro n
      rw [Set.mem_Icc]
      by_cases hbnonneg : 0 ≤ b
      · have hbnonnegR : (0 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hbnonneg
        have hznonnegR : (0 : ℝ) ≤ (binaryState c a b n : ℝ) := by
          rw [hstate n]
          exact mul_nonneg hbnonnegR (binaryTail_nonneg hc n)
        have hzleR : (binaryState c a b n : ℝ) ≤ ((2 * b : ℤ) : ℝ) := by
          rw [hstate n]
          push_cast
          nlinarith [mul_le_mul_of_nonneg_left (binaryTail_le_two hc n) hbnonnegR]
        have hznonneg : (0 : ℤ) ≤ binaryState c a b n := by exact_mod_cast hznonnegR
        have hzle : binaryState c a b n ≤ 2 * b := by exact_mod_cast hzleR
        have hb2 : (0 : ℤ) ≤ 2 * b := by omega
        simpa [min_eq_left hb2, max_eq_right hb2] using And.intro hznonneg hzle
      · have hbnonpos : b ≤ 0 := le_of_not_ge hbnonneg
        have hbnonposR : (b : ℝ) ≤ 0 := by exact_mod_cast hbnonpos
        have hzleR : (binaryState c a b n : ℝ) ≤ 0 := by
          rw [hstate n]
          exact mul_nonpos_of_nonpos_of_nonneg hbnonposR (binaryTail_nonneg hc n)
        have hzlowerR : ((2 * b : ℤ) : ℝ) ≤ (binaryState c a b n : ℝ) := by
          rw [hstate n]
          push_cast
          nlinarith [mul_le_mul_of_nonpos_left (binaryTail_le_two hc n) hbnonposR]
        have hzle : binaryState c a b n ≤ 0 := by exact_mod_cast hzleR
        have hzlower : 2 * b ≤ binaryState c a b n := by exact_mod_cast hzlowerR
        have hb2 : 2 * b ≤ (0 : ℤ) := by omega
        simpa [min_eq_right hb2, max_eq_left hb2] using And.intro hzlower hzle
    obtain ⟨i, j, hij, hstateeq⟩ :=
      Set.Finite.exists_lt_map_eq_of_forall_mem
        (f := binaryState c a b) hzmem (Set.finite_Icc _ _)
    have hbR : (b : ℝ) ≠ 0 := by exact_mod_cast hb
    have htailij : binaryTail c i = binaryTail c j := by
      apply mul_left_cancel₀ hbR
      calc
        (b : ℝ) * binaryTail c i = (binaryState c a b i : ℝ) := (hstate i).symm
        _ = (binaryState c a b j : ℝ) := by exact_mod_cast hstateeq
        _ = (b : ℝ) * binaryTail c j := hstate j
    have htails : ∀ k, binaryTail c (i + k) = binaryTail c (j + k) := by
      intro k
      induction k with
      | zero => simpa using htailij
      | succ k ih =>
          have hstep := binaryTail_eq_forces_step hc (hne (i + k)) ih
          simpa [Nat.add_assoc] using hstep.2
    refine ⟨i, j - i, by omega, ?_⟩
    intro k
    have hcoeff := (binaryTail_eq_forces_step hc (hne (i + k)) (htails k)).1
    have hidx : i + (j - i) + k = j + k := by omega
    rw [hidx]
    exact hcoeff

/-- The tail at `2/3`, normalized to start with weight one. -/
def twoThirdsTail (c : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑' k : ℕ, c (n + k) * (2 / 3 : ℝ) ^ k

lemma summable_twoThirdsTail {c : ℕ → ℝ}
    (hc : ∀ n, c n = 0 ∨ c n = 1) (n : ℕ) :
    Summable (fun k : ℕ ↦ c (n + k) * (2 / 3 : ℝ) ^ k) := by
  apply summable_coeff_mul_pow (c := fun k ↦ c (n + k))
  · intro k
    exact hc (n + k)
  · norm_num

lemma twoThirdsTail_recurrence {c : ℕ → ℝ}
    (hc : ∀ n, c n = 0 ∨ c n = 1) (n : ℕ) :
    twoThirdsTail c n = c n + (2 / 3 : ℝ) * twoThirdsTail c (n + 1) := by
  rw [twoThirdsTail, ← (summable_twoThirdsTail hc n).sum_add_tsum_nat_add 1]
  simp only [Finset.sum_range_one, Nat.add_zero, pow_zero, mul_one]
  apply congrArg (fun z : ℝ ↦ c n + z)
  calc
    (∑' i : ℕ, c (n + (i + 1)) * (2 / 3 : ℝ) ^ (i + 1)) =
        ∑' k : ℕ, (2 / 3 : ℝ) * (c (n + 1 + k) * (2 / 3 : ℝ) ^ k) := by
      apply tsum_congr
      intro k
      have hidx : n + (k + 1) = n + 1 + k := by omega
      rw [hidx, pow_succ]
      ring
    _ = (2 / 3 : ℝ) * twoThirdsTail c (n + 1) := by
      rw [tsum_mul_left, twoThirdsTail]

lemma twoThirdsTail_zero_eq_full_series {c : ℕ → ℝ} :
    twoThirdsTail c 0 = ∑' n : ℕ, c n * (2 / 3 : ℝ) ^ n := by
  simp [twoThirdsTail]

lemma twoThirdsTail_eq_of_periodic {c : ℕ → ℝ} {N p : ℕ}
    (hperiod : ∀ k, c (N + k) = c (N + p + k)) :
    twoThirdsTail c N = twoThirdsTail c (N + p) := by
  apply tsum_congr
  intro k
  rw [hperiod k]

/-- The numerator forced on the `n`th `2/3`-tail by the initial value `3/2`.
It remains odd at every step. -/
def ternaryNumerator (c : ℕ → ℝ) : ℕ → ℤ
  | 0 => 3
  | n + 1 => 3 * (ternaryNumerator c n - coeffInt c n * (2 : ℤ) ^ (n + 1))

lemma ternaryNumerator_odd (c : ℕ → ℝ) : ∀ n, Odd (ternaryNumerator c n) := by
  intro n
  induction n with
  | zero => norm_num [ternaryNumerator]
  | succ n ih =>
      have hpow : Even ((2 : ℤ) ^ (n + 1)) :=
        even_two.pow_of_ne_zero (by omega)
      have hterm : Even (coeffInt c n * (2 : ℤ) ^ (n + 1)) :=
        hpow.mul_left _
      simpa [ternaryNumerator] using
        (show Odd (3 : ℤ) from by norm_num).mul (ih.sub_even hterm)

lemma twoThirdsTail_eq_ternaryNumerator {c : ℕ → ℝ}
    (hc : ∀ n, c n = 0 ∨ c n = 1)
    (hzero : twoThirdsTail c 0 = (3 / 2 : ℝ)) :
    ∀ n, twoThirdsTail c n =
      (ternaryNumerator c n : ℝ) / (2 : ℝ) ^ (n + 1) := by
  intro n
  induction n with
  | zero => simpa [ternaryNumerator] using hzero
  | succ n ih =>
      have hrec := twoThirdsTail_recurrence hc n
      have hsolve : twoThirdsTail c (n + 1) =
          (3 / 2 : ℝ) * (twoThirdsTail c n - c n) := by
        norm_num at hrec ⊢
        linarith
      rw [hsolve, ih]
      simp only [ternaryNumerator, Int.cast_mul, Int.cast_sub, Int.cast_pow,
        Int.cast_ofNat, coeffInt_cast hc]
      field_simp
      ring

/-- The integer correction in the `p`-step recurrence for a `2/3`-tail. -/
def ternaryCorrection (c : ℕ → ℝ) (n : ℕ) : ℕ → ℤ
  | 0 => 0
  | p + 1 => 3 * ternaryCorrection c n p +
      3 * coeffInt c (n + p) * (2 : ℤ) ^ p

lemma twoThirdsTail_iterate {c : ℕ → ℝ}
    (hc : ∀ n, c n = 0 ∨ c n = 1) (n : ℕ) :
    ∀ p, (2 : ℝ) ^ p * twoThirdsTail c (n + p) =
      (3 : ℝ) ^ p * twoThirdsTail c n - (ternaryCorrection c n p : ℝ) := by
  intro p
  induction p with
  | zero => simp [ternaryCorrection]
  | succ p ih =>
      have hrec := twoThirdsTail_recurrence hc (n + p)
      have hstep : (2 : ℝ) * twoThirdsTail c (n + p + 1) =
          3 * twoThirdsTail c (n + p) - 3 * c (n + p) := by
        norm_num at hrec ⊢
        linarith
      rw [Nat.add_succ]
      calc
        (2 : ℝ) ^ (p + 1) * twoThirdsTail c (n + p + 1) =
            (2 : ℝ) ^ p * (2 * twoThirdsTail c (n + p + 1)) := by
          rw [pow_succ]
          ring
        _ = (2 : ℝ) ^ p *
            (3 * twoThirdsTail c (n + p) - 3 * c (n + p)) := by rw [hstep]
        _ = 3 * ((2 : ℝ) ^ p * twoThirdsTail c (n + p)) -
            3 * (2 : ℝ) ^ p * c (n + p) := by ring
        _ = 3 * ((3 : ℝ) ^ p * twoThirdsTail c n -
              (ternaryCorrection c n p : ℝ)) -
            3 * (2 : ℝ) ^ p * c (n + p) := by rw [ih]
        _ = (3 : ℝ) ^ (p + 1) * twoThirdsTail c n -
            (ternaryCorrection c n (p + 1) : ℝ) := by
          simp only [ternaryCorrection, Int.cast_add, Int.cast_mul, Int.cast_pow,
            Int.cast_ofNat, coeffInt_cast hc, pow_succ]
          ring

end

end Putnam2017B3Corrected

open Putnam2017B3Corrected

/--
Suppose that $f(x) = \sum_{i=0}^\infty c_i x^i$ is a power series for which each coefficient $c_i$ is $0$ or $1$. Show that if $f(2/3) = 3/2$, then $f(1/2)$ must be irrational.
-/
theorem putnam_2017_b3
(f : ℝ → ℝ)
(c : ℕ → ℝ)
(hc : ∀ n, c n = 0 ∨ c n = 1)
(hf : ∀ x, f x = ∑' n : ℕ, (c n) * x^n)
: f (2/3) = 3/2 → Irrational (f (1/2)) := by
  intro htwo_thirds
  rw [irrational_iff_ne_rational]
  intro a b hb hrat
  have hbinaryZero : binaryTail c 0 = (a : ℝ) / (b : ℝ) := by
    calc
      binaryTail c 0 = ∑' n : ℕ, c n * (1 / 2 : ℝ) ^ n :=
        binaryTail_zero_eq_full_series
      _ = f (1 / 2) := (hf (1 / 2)).symm
      _ = (a : ℝ) / (b : ℝ) := hrat
  obtain ⟨N, p, hp, hperiod⟩ :=
    binary_eventually_periodic_of_rational hc hb hbinaryZero
  have htwoThirdsZero : twoThirdsTail c 0 = (3 / 2 : ℝ) := by
    calc
      twoThirdsTail c 0 = ∑' n : ℕ, c n * (2 / 3 : ℝ) ^ n :=
        twoThirdsTail_zero_eq_full_series
      _ = f (2 / 3) := (hf (2 / 3)).symm
      _ = (3 / 2 : ℝ) := htwo_thirds
  have htailNumerator := twoThirdsTail_eq_ternaryNumerator hc htwoThirdsZero N
  have hperiodTail : twoThirdsTail c N = twoThirdsTail c (N + p) :=
    twoThirdsTail_eq_of_periodic hperiod
  have hiterate := twoThirdsTail_iterate hc N p
  rw [← hperiodTail] at hiterate
  have hfixed : ((3 : ℝ) ^ p - (2 : ℝ) ^ p) * twoThirdsTail c N =
      (ternaryCorrection c N p : ℝ) := by
    nlinarith
  rw [htailNumerator] at hfixed
  have hcrossReal :
      ((3 : ℝ) ^ p - (2 : ℝ) ^ p) * (ternaryNumerator c N : ℝ) =
        (ternaryCorrection c N p : ℝ) * (2 : ℝ) ^ (N + 1) := by
    calc
      ((3 : ℝ) ^ p - (2 : ℝ) ^ p) * (ternaryNumerator c N : ℝ) =
          (((3 : ℝ) ^ p - (2 : ℝ) ^ p) *
            ((ternaryNumerator c N : ℝ) / (2 : ℝ) ^ (N + 1))) *
              (2 : ℝ) ^ (N + 1) := by field_simp
      _ = (ternaryCorrection c N p : ℝ) * (2 : ℝ) ^ (N + 1) := by rw [hfixed]
  have hcross :
      ((3 : ℤ) ^ p - (2 : ℤ) ^ p) * ternaryNumerator c N =
        ternaryCorrection c N p * (2 : ℤ) ^ (N + 1) := by
    exact_mod_cast hcrossReal
  have hthreeOdd : Odd ((3 : ℤ) ^ p) :=
    (show Odd (3 : ℤ) from by norm_num).pow
  have htwoEven : Even ((2 : ℤ) ^ p) :=
    even_two.pow_of_ne_zero (by omega)
  have hfactorOdd : Odd ((3 : ℤ) ^ p - (2 : ℤ) ^ p) :=
    hthreeOdd.sub_even htwoEven
  have hleftOdd : Odd
      (((3 : ℤ) ^ p - (2 : ℤ) ^ p) * ternaryNumerator c N) :=
    hfactorOdd.mul (ternaryNumerator_odd c N)
  have hrightOdd : Odd (ternaryCorrection c N p * (2 : ℤ) ^ (N + 1)) :=
    hcross ▸ hleftOdd
  have hrightEven : Even (ternaryCorrection c N p * (2 : ℤ) ^ (N + 1)) :=
    (even_two.pow_of_ne_zero (by omega)).mul_left _
  rcases hrightOdd with ⟨u, hu⟩
  rcases hrightEven with ⟨v, hv⟩
  omega
