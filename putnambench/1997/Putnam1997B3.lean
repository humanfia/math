import Mathlib

open Filter Topology Bornology Set
open WithZero

abbrev putnam_1997_b3_solution : Set ℕ :=
  {n | (1 ≤ n ∧ n ≤ 4) ∨ (20 ≤ n ∧ n ≤ 24) ∨
    (100 ≤ n ∧ n ≤ 104) ∨ (120 ≤ n ∧ n ≤ 124)}
-- {n | (1 ≤ n ∧ n ≤ 4) ∨ (20 ≤ n ∧ n ≤ 24) ∨ (100 ≤ n ∧ n ≤ 104) ∨ (120 ≤ n ∧ n ≤ 124)}

private def putnam_1997_b3_unitSum : ℕ → ℚ
  | 0 => 0
  | n + 1 =>
      putnam_1997_b3_unitSum n +
        if 5 ∣ n + 1 then 0 else (((n + 1 : ℕ) : ℚ)⁻¹)

private lemma putnam_1997_b3_harmonic_decomp :
    ∀ n : ℕ,
      harmonic n =
        putnam_1997_b3_unitSum n + (1 / 5 : ℚ) * harmonic (n / 5)
  | 0 => by simp [putnam_1997_b3_unitSum]
  | n + 1 => by
      rw [harmonic_succ, putnam_1997_b3_harmonic_decomp n]
      by_cases h : 5 ∣ n + 1
      · have hdiv : (n + 1) / 5 = n / 5 + 1 := by omega
        have hterm :
            (((n + 1 : ℕ) : ℚ)⁻¹) =
              (1 / 5 : ℚ) * ((((n + 1) / 5 : ℕ) : ℚ)⁻¹) := by
          have hmul_nat : n + 1 = 5 * ((n + 1) / 5) := by omega
          have hqne : (((n + 1) / 5 : ℕ) : ℚ) ≠ 0 := by
            norm_num
            omega
          have h5 : (5 : ℚ) ≠ 0 := by norm_num
          rw [hmul_nat]
          norm_num
          field_simp [h5, hqne]
        rw [putnam_1997_b3_unitSum, if_pos h, hdiv, harmonic_succ]
        rw [hterm, hdiv]
        ring
      · have hdiv : (n + 1) / 5 = n / 5 := by omega
        rw [putnam_1997_b3_unitSum, if_neg h, hdiv]
        ring

private lemma putnam_1997_b3_den_iff (q : ℚ) :
    (¬5 ∣ q.den) ↔ 0 ≤ padicValRat 5 q := by
  haveI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  rw [← Rat.padicValuation_le_one_iff (p := 5) (x := q)]
  by_cases hq : q = 0
  · simp [hq]
  · simpa [Rat.padicValuation, hq, ← WithZero.exp_zero, WithZero.exp_le_exp] using
      (show exp (-(padicValRat 5 q)) ≤ (1 : ℤᵐ⁰) ↔ 0 ≤ padicValRat 5 q by
        rw [← WithZero.exp_zero, WithZero.exp_le_exp]
        omega)

private lemma putnam_1997_b3_unit_den_not_dvd :
    ∀ n : ℕ, ¬5 ∣ (putnam_1997_b3_unitSum n).den
  | 0 => by norm_num [putnam_1997_b3_unitSum]
  | n + 1 => by
      by_cases h : 5 ∣ n + 1
      · simpa [putnam_1997_b3_unitSum, h] using
          putnam_1997_b3_unit_den_not_dvd n
      · have hterm :
            ¬5 ∣ (((((n + 1 : ℕ) : ℚ)⁻¹).den)) := by
          rw [Rat.inv_natCast_den_of_pos (Nat.succ_pos n)]
          exact h
        have hprod :
            ¬5 ∣ (putnam_1997_b3_unitSum n).den *
              (((n + 1 : ℕ) : ℚ)⁻¹).den := by
          intro hp
          rcases (show Nat.Prime 5 by norm_num).dvd_mul.mp hp with hp1 | hp2
          · exact putnam_1997_b3_unit_den_not_dvd n hp1
          · exact hterm hp2
        intro hsum
        have hsum' :
            5 ∣ (putnam_1997_b3_unitSum n +
              (((n + 1 : ℕ) : ℚ)⁻¹)).den := by
          simpa [putnam_1997_b3_unitSum, h] using hsum
        have hdvd :=
          Rat.add_den_dvd (putnam_1997_b3_unitSum n)
            ((((n + 1 : ℕ) : ℚ)⁻¹))
        exact hprod (dvd_trans hsum' hdvd)

private lemma putnam_1997_b3_unit_val_nonneg (n : ℕ) :
    0 ≤ padicValRat 5 (putnam_1997_b3_unitSum n) :=
  (putnam_1997_b3_den_iff (putnam_1997_b3_unitSum n)).mp
    (putnam_1997_b3_unit_den_not_dvd n)

private lemma putnam_1997_b3_unit_nonneg :
    ∀ n : ℕ, 0 ≤ putnam_1997_b3_unitSum n
  | 0 => by simp [putnam_1997_b3_unitSum]
  | n + 1 => by
      by_cases h : 5 ∣ n + 1
      · simpa [putnam_1997_b3_unitSum, h] using
          putnam_1997_b3_unit_nonneg n
      · have hterm : 0 ≤ (((n + 1 : ℕ) : ℚ)⁻¹) := by positivity
        simpa [putnam_1997_b3_unitSum, h] using
          add_nonneg (putnam_1997_b3_unit_nonneg n) hterm

private lemma putnam_1997_b3_unit_pos :
    ∀ {n : ℕ}, 0 < n → 0 < putnam_1997_b3_unitSum n
  | 0, h => by omega
  | n + 1, h => by
      by_cases hdiv : 5 ∣ n + 1
      · have hnpos : 0 < n := by
          by_contra hn
          have hn0 : n = 0 := by omega
          subst hn0
          norm_num at hdiv
        simpa [putnam_1997_b3_unitSum, hdiv] using
          putnam_1997_b3_unit_pos hnpos
      · have hterm : 0 < (((n + 1 : ℕ) : ℚ)⁻¹) := by positivity
        have this_eq :
            putnam_1997_b3_unitSum (n + 1) =
              putnam_1997_b3_unitSum n + (((n + 1 : ℕ) : ℚ)⁻¹) := by
          simp [putnam_1997_b3_unitSum, hdiv]
        rw [this_eq]
        exact add_pos_of_nonneg_of_pos
          (putnam_1997_b3_unit_nonneg n) hterm

private lemma putnam_1997_b3_harmonic_val_shift
    (n : ℕ) (hq_ne : n / 5 ≠ 0)
    (hq_val : padicValRat 5 (harmonic (n / 5)) < 1) :
    padicValRat 5 (harmonic n) =
      -1 + padicValRat 5 (harmonic (n / 5)) := by
  haveI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have hnpos : 0 < n := by omega
  have hHq_pos : 0 < harmonic (n / 5) := harmonic_pos hq_ne
  have hHq_ne : harmonic (n / 5) ≠ 0 := hHq_pos.ne'
  let B : ℚ := (1 / 5 : ℚ) * harmonic (n / 5)
  let A : ℚ := putnam_1997_b3_unitSum n
  have hB_ne : B ≠ 0 := by
    dsimp [B]
    exact mul_ne_zero (by norm_num) hHq_ne
  have hA_ne : A ≠ 0 := by
    dsimp [A]
    exact (putnam_1997_b3_unit_pos hnpos).ne'
  have hsum_ne : B + A ≠ 0 := by
    have hB_pos : 0 < B := by
      dsimp [B]
      exact mul_pos (by norm_num) hHq_pos
    have hA_pos : 0 < A := by
      dsimp [A]
      exact putnam_1997_b3_unit_pos hnpos
    exact (add_pos hB_pos hA_pos).ne'
  have hBval :
      padicValRat 5 B = -1 + padicValRat 5 (harmonic (n / 5)) := by
    dsimp [B]
    rw [padicValRat.mul]
    · norm_num [padicValRat_def, padicValInt]
    · norm_num
    · exact hHq_ne
  have hBlt0 : padicValRat 5 B < 0 := by
    rw [hBval]
    omega
  have hBltA : padicValRat 5 B < padicValRat 5 A := by
    exact lt_of_lt_of_le hBlt0
      (by dsimp [A]; exact putnam_1997_b3_unit_val_nonneg n)
  have hvalsum : padicValRat 5 (B + A) = padicValRat 5 B :=
    padicValRat.add_eq_of_lt (p := 5) hsum_ne hB_ne hA_ne hBltA
  have hdec : harmonic n = B + A := by
    dsimp [A, B]
    rw [putnam_1997_b3_harmonic_decomp n]
    ring
  calc
    padicValRat 5 (harmonic n) = padicValRat 5 (B + A) := by rw [hdec]
    _ = padicValRat 5 B := hvalsum
    _ = -1 + padicValRat 5 (harmonic (n / 5)) := hBval

private lemma putnam_1997_b3_harmonic_val_lt_one_of_ge_25
    (n : ℕ) (hn : 25 ≤ n) :
    padicValRat 5 (harmonic n) < 1 := by
  haveI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  induction n using Nat.strong_induction_on with
  | h n ih =>
      by_cases hlt : n < 125
      · interval_cases n <;> rw [padicValRat_def] <;>
          norm_num [harmonic, padicValInt] <;> native_decide
      · have hq25 : 25 ≤ n / 5 := by omega
        have hq_lt : n / 5 < n := by omega
        have ihq : padicValRat 5 (harmonic (n / 5)) < 1 :=
          ih (n / 5) hq_lt hq25
        have hq_ne : n / 5 ≠ 0 := by omega
        rw [putnam_1997_b3_harmonic_val_shift n hq_ne ihq]
        omega

private lemma putnam_1997_b3_harmonic_val_lt_zero_of_ge_125
    (n : ℕ) (hn : 125 ≤ n) :
    padicValRat 5 (harmonic n) < 0 := by
  have hq25 : 25 ≤ n / 5 := by omega
  have ihq : padicValRat 5 (harmonic (n / 5)) < 1 :=
    putnam_1997_b3_harmonic_val_lt_one_of_ge_25 (n / 5) hq25
  have hq_ne : n / 5 ≠ 0 := by omega
  rw [putnam_1997_b3_harmonic_val_shift n hq_ne ihq]
  omega

private lemma putnam_1997_b3_solution_lt_125 {n : ℕ}
    (h : n ∈ putnam_1997_b3_solution) : n < 125 := by
  rcases h with h | h | h | h <;> omega

set_option maxHeartbeats 800000 in
private lemma putnam_1997_b3_classify_lt_125 {n : ℕ}
    (hnpos : 0 < n) (hnlt : n < 125) :
    n ∈ putnam_1997_b3_solution ↔ 0 ≤ padicValRat 5 (harmonic n) := by
  interval_cases n <;>
    norm_num [putnam_1997_b3_solution, harmonic, padicValRat_def, padicValInt] <;>
    native_decide

/--
For each positive integer $n$, write the sum $\sum_{m=1}^n 1/m$ in the form $p_n/q_n$, where $p_n$ and $q_n$ are relatively prime positive integers.  Determine all $n$ such that 5 does not divide $q_n$.
-/
theorem putnam_1997_b3
(n : ℕ)
(hn : n > 0)
: n ∈ putnam_1997_b3_solution ↔ ¬5 ∣ (∑ m ∈ Finset.Icc 1 n, 1/m : ℚ).den :=
by
  have hsum : (∑ m ∈ Finset.Icc 1 n, 1 / m : ℚ) = harmonic n := by
    rw [harmonic_eq_sum_Icc]
    simp [one_div]
  rw [hsum, putnam_1997_b3_den_iff]
  constructor
  · intro hmem
    exact (putnam_1997_b3_classify_lt_125 hn
      (putnam_1997_b3_solution_lt_125 hmem)).mp hmem
  · intro hval
    have hnlt : n < 125 := by
      by_contra hnot
      have hlarge : 125 ≤ n := by omega
      have hlt0 := putnam_1997_b3_harmonic_val_lt_zero_of_ge_125 n hlarge
      omega
    exact (putnam_1997_b3_classify_lt_125 hn hnlt).mpr hval
