import Mathlib

open Set Real Filter Topology Polynomial

private lemma putnam_1978_b6_weighted_sum_sq
    (c : ℕ → ℝ)
    (h0 : ∀ i, 1 ≤ i → 0 ≤ c i)
    (h1 : ∀ i, 1 ≤ i → c i ≤ 1) :
    ∀ n : ℕ,
      (∑ i ∈ Finset.Icc 1 n, c i) ^ 2 ≤
        2 * ∑ i ∈ Finset.Icc 1 n, (i : ℝ) * c i := by
  intro n
  induction n with
  | zero =>
      simp
  | succ n ih =>
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1) c,
        Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1) (fun i => (i : ℝ) * c i)]
      set S : ℝ := ∑ i ∈ Finset.Icc 1 n, c i
      set T : ℝ := ∑ i ∈ Finset.Icc 1 n, (i : ℝ) * c i
      have hS_le : S ≤ (n : ℝ) := by
        dsimp [S]
        calc
          (∑ i ∈ Finset.Icc 1 n, c i) ≤ ∑ i ∈ Finset.Icc 1 n, (1 : ℝ) := by
            exact Finset.sum_le_sum (fun i hi => h1 i (Finset.mem_Icc.mp hi).1)
          _ = ((Finset.Icc 1 n).card : ℝ) := by simp
          _ = (n : ℝ) := by simp
      have hc0 : 0 ≤ c (n + 1) := h0 (n + 1) (by omega)
      have hc1 : c (n + 1) ≤ 1 := h1 (n + 1) (by omega)
      have hc_sq : c (n + 1) ^ 2 ≤ c (n + 1) := by
        have hmul := mul_le_mul_of_nonneg_left hc1 hc0
        simpa [pow_two] using hmul
      have hSc : S * c (n + 1) ≤ (n : ℝ) * c (n + 1) :=
        mul_le_mul_of_nonneg_right hS_le hc0
      have hcross :
          2 * S * c (n + 1) + c (n + 1) ^ 2 ≤
            2 * ((n + 1 : ℕ) : ℝ) * c (n + 1) := by
        have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by norm_num
        nlinarith [hSc, hc_sq, hc0, hcast]
      calc
        (S + c (n + 1)) ^ 2
            = S ^ 2 + (2 * S * c (n + 1) + c (n + 1) ^ 2) := by ring
        _ ≤ 2 * T + 2 * ((n + 1 : ℕ) : ℝ) * c (n + 1) := by
          nlinarith [ih, hcross]
        _ = 2 * (T + ((n + 1 : ℕ) : ℝ) * c (n + 1)) := by ring

/--
Let $a_{ij}$ be real numbers in $[0, 1]$. Show that
\[
\left( \sum_{i=1}^n  \sum_{j=1}^{mi} \frac{a_{ij}}{i} \right) ^2 \leq 2m \sum_{i=1}^n \sum_{j=1}^{mi} a_{ij}.
\]
-/
theorem putnam_1978_b6
(a : ℕ → ℕ → ℝ)
(ha : ∀ i j, a i j ∈ Icc 0 1)
(m n : ℕ)
(mnpos : m > 0 ∧ n > 0)
: ((∑ i ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc 1 (m * i), a i j / i) ^ 2 ≤ 2 * m * ∑ i ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc 1 (m * i), a i j) :=
by
  let b : ℕ → ℝ := fun i => ∑ j ∈ Finset.Icc 1 (m * i), a i j
  let c : ℕ → ℝ := fun i => b i / ((m : ℝ) * (i : ℝ))
  have hm_pos : 0 < (m : ℝ) := by exact_mod_cast mnpos.1
  have hm_ne : (m : ℝ) ≠ 0 := ne_of_gt hm_pos
  have hden_pos : ∀ i : ℕ, 1 ≤ i → 0 < (m : ℝ) * (i : ℝ) := by
    intro i hi
    have hi_pos_nat : 0 < i := by omega
    have hi_pos : 0 < (i : ℝ) := by exact_mod_cast hi_pos_nat
    exact mul_pos hm_pos hi_pos
  have hi_ne_of_mem : ∀ {i}, i ∈ Finset.Icc 1 n → (i : ℝ) ≠ 0 := by
    intro i hi
    have hi_pos_nat : 0 < i := by
      exact Nat.lt_of_lt_of_le (by norm_num) (Finset.mem_Icc.mp hi).1
    exact_mod_cast (ne_of_gt hi_pos_nat)
  have hb_nonneg : ∀ i, 0 ≤ b i := by
    intro i
    dsimp [b]
    exact Finset.sum_nonneg (fun j _ => (ha i j).1)
  have hb_le : ∀ i, b i ≤ (m : ℝ) * (i : ℝ) := by
    intro i
    dsimp [b]
    calc
      (∑ j ∈ Finset.Icc 1 (m * i), a i j) ≤
          ∑ j ∈ Finset.Icc 1 (m * i), (1 : ℝ) := by
        exact Finset.sum_le_sum (fun j _ => (ha i j).2)
      _ = ((Finset.Icc 1 (m * i)).card : ℝ) := by simp
      _ = (m : ℝ) * (i : ℝ) := by simp [Nat.cast_mul]
  have hc_nonneg : ∀ i, 1 ≤ i → 0 ≤ c i := by
    intro i hi
    dsimp [c]
    exact div_nonneg (hb_nonneg i) (le_of_lt (hden_pos i hi))
  have hc_le_one : ∀ i, 1 ≤ i → c i ≤ 1 := by
    intro i hi
    dsimp [c]
    exact (div_le_one (hden_pos i hi)).2 (hb_le i)
  have haux := putnam_1978_b6_weighted_sum_sq c hc_nonneg hc_le_one n
  have hleft :
      (∑ i ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc 1 (m * i), a i j / i)
        = (m : ℝ) * ∑ i ∈ Finset.Icc 1 n, c i := by
    calc
      (∑ i ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc 1 (m * i), a i j / i)
          = ∑ i ∈ Finset.Icc 1 n, (m : ℝ) * c i := by
        apply Finset.sum_congr rfl
        intro i hi
        have hi_ne : (i : ℝ) ≠ 0 := hi_ne_of_mem hi
        calc
          (∑ j ∈ Finset.Icc 1 (m * i), a i j / i)
              = (∑ j ∈ Finset.Icc 1 (m * i), a i j) / (i : ℝ) := by
            rw [Finset.sum_div]
          _ = (m : ℝ) * c i := by
            dsimp [c, b]
            field_simp [hm_ne, hi_ne]
      _ = (m : ℝ) * ∑ i ∈ Finset.Icc 1 n, c i := by
        rw [Finset.mul_sum]
  have hright :
      (∑ i ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc 1 (m * i), a i j)
        = (m : ℝ) * ∑ i ∈ Finset.Icc 1 n, (i : ℝ) * c i := by
    calc
      (∑ i ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc 1 (m * i), a i j)
          = ∑ i ∈ Finset.Icc 1 n, (m : ℝ) * ((i : ℝ) * c i) := by
        apply Finset.sum_congr rfl
        intro i hi
        have hi_ne : (i : ℝ) ≠ 0 := hi_ne_of_mem hi
        dsimp [c, b]
        field_simp [hm_ne, hi_ne]
      _ = (m : ℝ) * ∑ i ∈ Finset.Icc 1 n, (i : ℝ) * c i := by
        rw [Finset.mul_sum]
  have hscaled :
      ((m : ℝ) * (∑ i ∈ Finset.Icc 1 n, c i)) ^ 2 ≤
        2 * (m : ℝ) * ((m : ℝ) * ∑ i ∈ Finset.Icc 1 n, (i : ℝ) * c i) := by
    have hm_sq_nonneg : 0 ≤ (m : ℝ) ^ 2 := sq_nonneg _
    have hmul := mul_le_mul_of_nonneg_left haux hm_sq_nonneg
    nlinarith
  rw [hleft, hright]
  exact hscaled
