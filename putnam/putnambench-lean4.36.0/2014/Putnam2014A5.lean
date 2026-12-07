import Mathlib

open Topology Filter Nat

open BigOperators

private lemma putnam_2014_a5_mono_no_root_telescoping (c : ℕ → ℝ) (z : ℂ) : ∀ n : ℕ,
    z * (∑ k ∈ Finset.range (n + 1), (c k : ℂ) * z ^ k) -
      (∑ k ∈ Finset.range (n + 1), (c k : ℂ) * z ^ k)
    = (c n : ℂ) * z ^ (n + 1) - (c 0 : ℂ) -
      ∑ k ∈ Finset.range n, ((c (k + 1) - c k : ℝ) : ℂ) * z ^ (k + 1) := by
  intro n
  induction n with
  | zero =>
      simp
      ring
  | succ n ih =>
      rw [Finset.sum_range_succ]
      calc
        z * (∑ k ∈ Finset.range (n + 1), ↑(c k) * z ^ k +
              ↑(c (n + 1)) * z ^ (n + 1)) -
            (∑ k ∈ Finset.range (n + 1), ↑(c k) * z ^ k +
              ↑(c (n + 1)) * z ^ (n + 1))
            = (z * (∑ k ∈ Finset.range (n + 1), ↑(c k) * z ^ k) -
                (∑ k ∈ Finset.range (n + 1), ↑(c k) * z ^ k)) +
                (↑(c (n + 1)) * z ^ (n + 2) -
                  ↑(c (n + 1)) * z ^ (n + 1)) := by
              ring_nf
        _ = (↑(c n) * z ^ (n + 1) - ↑(c 0) -
              ∑ k ∈ Finset.range n, ↑(c (k + 1) - c k) * z ^ (k + 1)) +
                (↑(c (n + 1)) * z ^ (n + 2) -
                  ↑(c (n + 1)) * z ^ (n + 1)) := by
              rw [ih]
        _ = ↑(c (n + 1)) * z ^ (n + 1 + 1) - ↑(c 0) -
              ∑ k ∈ Finset.range (n + 1), ↑(c (k + 1) - c k) * z ^ (k + 1) := by
              rw [Finset.sum_range_succ]
              norm_num [show n + 1 + 1 = n + 2 by omega]
              ring

private lemma putnam_2014_a5_real_telescoping (c : ℕ → ℝ) : ∀ n : ℕ,
    c n = c 0 + ∑ k ∈ Finset.range n, (c (k + 1) - c k) := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, ← add_assoc, ← ih]
      ring

private lemma putnam_2014_a5_no_root_of_mono_coeffs
    (c : ℕ → ℝ) (n : ℕ) (hc0 : 0 < c 0)
    (hmono : ∀ k, k < n → c k ≤ c (k + 1)) {z : ℂ} (hz : 1 < ‖z‖) :
    (∑ k ∈ Finset.range (n + 1), (c k : ℂ) * z ^ k) ≠ 0 := by
  intro hsum
  have hnonneg : ∀ k, k ≤ n → 0 ≤ c k := by
    intro k hk
    induction k with
    | zero => exact hc0.le
    | succ k ih =>
        exact (ih (Nat.le_of_succ_le hk)).trans (hmono k (Nat.lt_of_succ_le hk))
  have hdiff_nonneg : ∀ k, k < n → 0 ≤ c (k + 1) - c k := by
    intro k hk
    exact sub_nonneg.mpr (hmono k hk)
  have hzero : z * (∑ k ∈ Finset.range (n + 1), (c k : ℂ) * z ^ k) -
      (∑ k ∈ Finset.range (n + 1), (c k : ℂ) * z ^ k) = 0 := by
    rw [hsum]
    simp
  rw [putnam_2014_a5_mono_no_root_telescoping c z n] at hzero
  have heq : (c n : ℂ) * z ^ (n + 1) = (c 0 : ℂ) +
      ∑ k ∈ Finset.range n, ((c (k + 1) - c k : ℝ) : ℂ) * z ^ (k + 1) := by
    rw [← sub_eq_zero]
    convert hzero using 1
    ring
  have hright_norm_le :
      ‖(c 0 : ℂ) +
        ∑ k ∈ Finset.range n, ((c (k + 1) - c k : ℝ) : ℂ) * z ^ (k + 1)‖ ≤
        c 0 + ∑ k ∈ Finset.range n, (c (k + 1) - c k) * ‖z‖ ^ (k + 1) := by
    calc
      ‖(c 0 : ℂ) +
          ∑ k ∈ Finset.range n, ((c (k + 1) - c k : ℝ) : ℂ) * z ^ (k + 1)‖
          ≤ ‖(c 0 : ℂ)‖ +
              ‖∑ k ∈ Finset.range n, ((c (k + 1) - c k : ℝ) : ℂ) * z ^ (k + 1)‖ :=
            norm_add_le _ _
      _ ≤ ‖(c 0 : ℂ)‖ +
              ∑ k ∈ Finset.range n, ‖((c (k + 1) - c k : ℝ) : ℂ) * z ^ (k + 1)‖ := by
            gcongr
            exact norm_sum_le _ _
      _ = c 0 + ∑ k ∈ Finset.range n, (c (k + 1) - c k) * ‖z‖ ^ (k + 1) := by
            congr 1
            · exact Complex.norm_of_nonneg hc0.le
            · apply Finset.sum_congr rfl
              intro k hk
              rw [norm_mul, norm_pow,
                Complex.norm_of_nonneg (hdiff_nonneg k (Finset.mem_range.mp hk))]
  have hright_lt_left :
      c 0 + ∑ k ∈ Finset.range n, (c (k + 1) - c k) * ‖z‖ ^ (k + 1) <
        c n * ‖z‖ ^ (n + 1) := by
    have hpow_gt : 1 < ‖z‖ ^ (n + 1) := one_lt_pow₀ hz (Nat.succ_ne_zero n)
    have hsum_le :
        (∑ k ∈ Finset.range n, (c (k + 1) - c k) * ‖z‖ ^ (k + 1)) ≤
          ∑ k ∈ Finset.range n, (c (k + 1) - c k) * ‖z‖ ^ (n + 1) := by
      refine Finset.sum_le_sum ?_
      intro k hk
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ hz.le
          (Nat.succ_le_succ (Nat.le_of_lt (Finset.mem_range.mp hk))))
        (hdiff_nonneg k (Finset.mem_range.mp hk))
    calc
      c 0 + ∑ k ∈ Finset.range n, (c (k + 1) - c k) * ‖z‖ ^ (k + 1)
          < c 0 * ‖z‖ ^ (n + 1) +
              ∑ k ∈ Finset.range n, (c (k + 1) - c k) * ‖z‖ ^ (k + 1) := by
            nlinarith [mul_lt_mul_of_pos_left hpow_gt hc0]
      _ ≤ c 0 * ‖z‖ ^ (n + 1) +
              ∑ k ∈ Finset.range n, (c (k + 1) - c k) * ‖z‖ ^ (n + 1) :=
            add_le_add le_rfl hsum_le
      _ = (c 0 + ∑ k ∈ Finset.range n, (c (k + 1) - c k)) * ‖z‖ ^ (n + 1) := by
            rw [add_mul, Finset.sum_mul]
      _ = c n * ‖z‖ ^ (n + 1) := by
            rw [← putnam_2014_a5_real_telescoping c n]
  have hleft_norm : ‖(c n : ℂ) * z ^ (n + 1)‖ = c n * ‖z‖ ^ (n + 1) := by
    rw [norm_mul, norm_pow, Complex.norm_of_nonneg (hnonneg n le_rfl)]
  have hlt :
      ‖(c 0 : ℂ) +
        ∑ k ∈ Finset.range n, ((c (k + 1) - c k : ℝ) : ℂ) * z ^ (k + 1)‖ <
        ‖(c n : ℂ) * z ^ (n + 1)‖ := by
    calc
      ‖(c 0 : ℂ) +
          ∑ k ∈ Finset.range n, ((c (k + 1) - c k : ℝ) : ℂ) * z ^ (k + 1)‖
          ≤ c 0 + ∑ k ∈ Finset.range n, (c (k + 1) - c k) * ‖z‖ ^ (k + 1) :=
            hright_norm_le
      _ < c n * ‖z‖ ^ (n + 1) := hright_lt_left
      _ = ‖(c n : ℂ) * z ^ (n + 1)‖ := hleft_norm.symm
  rw [← heq] at hlt
  exact (lt_irrefl _ hlt)

private lemma putnam_2014_a5_arithmetic_sum_root_norm_le {n : ℕ} (hn : 0 < n) {z : ℂ}
    (hroot : (∑ k ∈ Finset.range n, ((k + 1 : ℕ) : ℂ) * z ^ k) = 0) :
    ‖z‖ ≤ ((n - 1 : ℕ) : ℝ) / (n : ℝ) := by
  by_cases hn1 : n = 1
  · subst n
    norm_num at hroot
  · have hn2 : 2 ≤ n := by omega
    set R : ℝ := ((n - 1 : ℕ) : ℝ) / (n : ℝ) with hRdef
    have hRpos : 0 < R := by
      rw [hRdef]
      have hnposR : (0 : ℝ) < n := by exact_mod_cast hn
      have hnsubpos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by
        exact_mod_cast (Nat.sub_pos_of_lt hn2)
      exact div_pos hnsubpos hnposR
    by_contra hle
    have hleR : ¬ ‖z‖ ≤ R := by rwa [hRdef]
    have hgt : R < ‖z‖ := lt_of_not_ge hleR
    set y : ℂ := z / (R : ℂ) with hydef
    let c : ℕ → ℝ := fun k => ((k + 1 : ℕ) : ℝ) * R ^ k
    have hy : 1 < ‖y‖ := by
      have hRnorm : ‖(R : ℂ)‖ = R := Complex.norm_of_nonneg hRpos.le
      rw [hydef, norm_div, hRnorm]
      exact (one_lt_div hRpos).2 hgt
    have hmono : ∀ k, k < n - 1 → c k ≤ c (k + 1) := by
      intro k hk
      have hk2 : k + 2 ≤ n := by omega
      have hbase : ((k + 1 : ℕ) : ℝ) ≤ ((k + 2 : ℕ) : ℝ) * R := by
        rw [hRdef]
        have hnposR : (0 : ℝ) < n := by exact_mod_cast hn
        have hn1le : 1 ≤ n := Nat.succ_le_of_lt hn
        rw [Nat.cast_sub hn1le]
        field_simp [ne_of_gt hnposR]
        norm_num
        have hk2R : (k : ℝ) + 2 ≤ (n : ℝ) := by exact_mod_cast hk2
        nlinarith
      calc
        c k = ((k + 1 : ℕ) : ℝ) * R ^ k := rfl
        _ ≤ (((k + 2 : ℕ) : ℝ) * R) * R ^ k := by gcongr
        _ = ((k + 2 : ℕ) : ℝ) * R ^ (k + 1) := by ring_nf
        _ = c (k + 1) := by
            change ((k + 2 : ℕ) : ℝ) * R ^ (k + 1) =
              (((k + 1) + 1 : ℕ) : ℝ) * R ^ (k + 1)
            congr 1
    have hc0 : 0 < c 0 := by simp [c]
    have hscaled : (∑ k ∈ Finset.range ((n - 1) + 1), (c k : ℂ) * y ^ k) = 0 := by
      have hsame : (∑ k ∈ Finset.range ((n - 1) + 1), (c k : ℂ) * y ^ k) =
          ∑ k ∈ Finset.range n, ((k + 1 : ℕ) : ℂ) * z ^ k := by
        rw [Nat.sub_add_cancel hn]
        apply Finset.sum_congr rfl
        intro k hk
        have hRne : (R : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hRpos)
        rw [hydef]
        dsimp only [c]
        have hRpow_real : (((n - 1 : ℕ) : ℝ) ^ k / (n : ℝ) ^ k) = R ^ k := by
          rw [← div_pow, ← hRdef]
        rw [div_pow]
        rw [show (((((k + 1 : ℕ) : ℝ) *
              ((((n - 1 : ℕ) : ℝ) ^ k / (n : ℝ) ^ k) : ℝ) : ℝ) : ℂ)) =
            ((k + 1 : ℕ) : ℂ) * (R : ℂ) ^ k by
              rw [hRpow_real]
              norm_num]
        rw [div_pow]
        calc
          ((k + 1 : ℕ) : ℂ) * (R : ℂ) ^ k * (z ^ k / (R : ℂ) ^ k)
              = ((k + 1 : ℕ) : ℂ) * z ^ k * ((R : ℂ) ^ k / (R : ℂ) ^ k) := by
                ring
          _ = ((k + 1 : ℕ) : ℂ) * z ^ k := by
                rw [div_self (pow_ne_zero k hRne)]
                ring
      rw [hsame, hroot]
    exact putnam_2014_a5_no_root_of_mono_coeffs c (n - 1) hc0 hmono hy hscaled

private lemma putnam_2014_a5_eval_zero
    (n : ℕ) (hn : 0 < n) :
    Polynomial.eval (0 : ℂ)
      (∑ i ∈ Finset.Icc 1 n, (i : Polynomial ℂ) * Polynomial.X ^ (i - 1)) = 1 := by
  rw [Polynomial.eval_finsetSum]
  classical
  rw [Finset.sum_eq_single_of_mem (s := Finset.Icc 1 n)
      (f := fun i => Polynomial.eval (0 : ℂ) ((i : Polynomial ℂ) * Polynomial.X ^ (i - 1))) 1]
  · simp
  · exact Finset.mem_Icc.mpr ⟨le_rfl, hn⟩
  · intro b hb hb1
    have hbge : 1 ≤ b := (Finset.mem_Icc.mp hb).1
    have hbgt : 1 < b := lt_of_le_of_ne hbge (Ne.symm hb1)
    have hbne : b - 1 ≠ 0 := by omega
    simp [Polynomial.eval_mul, Polynomial.eval_pow, hbne]

private lemma putnam_2014_a5_Icc_sum_eq_range (n : ℕ) (z : ℂ) :
    (∑ i ∈ Finset.Icc 1 n, (i : ℂ) * z ^ (i - 1)) =
      ∑ k ∈ Finset.range n, ((k + 1 : ℕ) : ℂ) * z ^ k := by
  rw [← Finset.Ico_add_one_right_eq_Icc]
  rw [Finset.sum_Ico_eq_sum_range]
  simp only [Nat.add_sub_cancel_left]
  apply Finset.sum_congr rfl
  intro x hx
  ring_nf

/--
Let \[ P_n(x) = 1 + 2 x  + 3 x^2 + \cdots + n x^{n-1}.\] Prove that the polynomials $P_j(x)$ and $P_k(x)$ are relatively prime for all positive integers $j$ and $k$ with $j \neq k$.
-/
theorem putnam_2014_a5
(P : ℕ → Polynomial ℂ)
(hP : ∀ n, P n = ∑ i ∈ Finset.Icc 1 n, (i : Polynomial ℂ) * Polynomial.X ^ (i - 1))
: ∀ (j k : ℕ), (j > 0 ∧ k > 0) → j ≠ k → IsCoprime (P j) (P k) :=
by
  classical
  intro j k hpos hjk
  have hP_eval_range :
      ∀ n z, (P n).eval z =
        ∑ r ∈ Finset.range n, ((r + 1 : ℕ) : ℂ) * z ^ r := by
    intro n z
    rw [hP n, Polynomial.eval_finsetSum]
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_natCast]
    exact putnam_2014_a5_Icc_sum_eq_range n z
  have hP_eval_zero : ∀ n, 0 < n → (P n).eval (0 : ℂ) = 1 := by
    intro n hn
    rw [hP n]
    exact putnam_2014_a5_eval_zero n hn
  have hP_ne_zero : ∀ n, 0 < n → P n ≠ 0 := by
    intro n hn hzero
    have h := hP_eval_zero n hn
    rw [hzero] at h
    norm_num at h
  have hordered :
      ∀ {a b : ℕ}, 0 < a → a < b → ∀ {z : ℂ},
        (P a).IsRoot z → (P b).IsRoot z → False := by
    intro a b ha hab z hza hzb
    have hb : 0 < b := ha.trans hab
    have hza_range :
        (∑ r ∈ Finset.range a, ((r + 1 : ℕ) : ℂ) * z ^ r) = 0 := by
      simpa [Polynomial.IsRoot.def, hP_eval_range a z] using hza
    have hzb_range :
        (∑ r ∈ Finset.range b, ((r + 1 : ℕ) : ℂ) * z ^ r) = 0 := by
      simpa [Polynomial.IsRoot.def, hP_eval_range b z] using hzb
    have hz_ne_zero : z ≠ 0 := by
      intro hz
      have hroot0 : (P a).eval (0 : ℂ) = 0 := by
        simpa [Polynomial.IsRoot.def, hz] using hza
      have h := hP_eval_zero a ha
      rw [hroot0] at h
      norm_num at h
    have hupper : ‖z‖ ≤ ((a - 1 : ℕ) : ℝ) / (a : ℝ) :=
      putnam_2014_a5_arithmetic_sum_root_norm_le ha hza_range
    have htail_range :
        (∑ r ∈ Finset.range (b - a),
          ((a + 1 + r : ℕ) : ℂ) * z ^ r) = 0 := by
      let f : ℕ → ℂ := fun r => ((r + 1 : ℕ) : ℂ) * z ^ r
      have hsplit := Finset.sum_range_add_sum_Ico f (le_of_lt hab)
      have hIco_zero : (∑ r ∈ Finset.Ico a b, f r) = 0 := by
        have hsum : (∑ r ∈ Finset.range a, f r) +
            (∑ r ∈ Finset.Ico a b, f r) = 0 := by
          rw [hsplit, hzb_range]
        rw [hza_range, zero_add] at hsum
        exact hsum
      rw [Finset.sum_Ico_eq_sum_range] at hIco_zero
      have hfactor :
          (∑ r ∈ Finset.range (b - a), f (a + r)) =
            z ^ a * (∑ r ∈ Finset.range (b - a),
              ((a + 1 + r : ℕ) : ℂ) * z ^ r) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro r hr
        have hpow : z ^ (a + r) = z ^ a * z ^ r := by rw [pow_add]
        simp [f, hpow]
        ring
      rw [hfactor] at hIco_zero
      exact mul_eq_zero.mp hIco_zero |>.resolve_left (pow_ne_zero a hz_ne_zero)
    by_cases hsucc : b = a + 1
    · subst b
      have htail_one :
          (∑ r ∈ Finset.range ((a + 1) - a),
            ((a + 1 + r : ℕ) : ℂ) * z ^ r) = ((a + 1 : ℕ) : ℂ) := by
        simp
      rw [htail_one] at htail_range
      have hconst_ne : ((a + 1 : ℕ) : ℂ) ≠ 0 := by
        exact_mod_cast Nat.succ_ne_zero a
      exact hconst_ne htail_range
    · have hgap : a + 2 ≤ b := by omega
      -- Enestrom lower bound for the tail polynomial, specialized inline.
      have htail_lower :
          ((a + 1 : ℕ) : ℝ) / ((a + 2 : ℕ) : ℝ) ≤ ‖z‖ := by
        -- This is the lower Enestrom bound for coefficients `a+1, ..., b`.
        by_contra hnot
        have hlt : ‖z‖ < ((a + 1 : ℕ) : ℝ) / ((a + 2 : ℕ) : ℝ) := lt_of_not_ge hnot
        set R : ℝ := ((a + 1 : ℕ) : ℝ) / ((a + 2 : ℕ) : ℝ) with hRdef
        have hRpos : 0 < R := by
          rw [hRdef]
          positivity
        have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr hz_ne_zero
        set y : ℂ := (R : ℂ) / z with hydef
        set N : ℕ := b - a - 1 with hNdef
        let c : ℕ → ℝ := fun t => ((a + 1 + (N - t) : ℕ) : ℝ) * R ^ (N - t)
        have hN_succ : N + 1 = b - a := by
          rw [hNdef]
          omega
        have hy : 1 < ‖y‖ := by
          have hRnorm : ‖(R : ℂ)‖ = R := Complex.norm_of_nonneg hRpos.le
          rw [hydef, norm_div, hRnorm]
          exact (one_lt_div hzpos).2 (by rwa [hRdef] at hlt)
        have hc0 : 0 < c 0 := by
          dsimp [c]
          positivity
        have hmono : ∀ t, t < N → c t ≤ c (t + 1) := by
          intro t ht
          have htle : t ≤ N := le_of_lt ht
          have hpred : N - (t + 1) + 1 = N - t := by omega
          have hbase :
              (((a + 1 + (N - t) : ℕ) : ℝ) * R) ≤
                ((a + 1 + (N - (t + 1)) : ℕ) : ℝ) := by
            have hA :
                ((a + 1 + (N - t) : ℕ) : ℝ) =
                  ((a + 1 + (N - (t + 1)) : ℕ) : ℝ) + 1 := by
              have hn : a + 1 + (N - t) = a + 1 + (N - (t + 1)) + 1 := by omega
              rw [hn]
              norm_num
            rw [hA, hRdef]
            have hden : (0 : ℝ) < ((a + 2 : ℕ) : ℝ) := by positivity
            field_simp [ne_of_gt hden]
            have hBge : ((a + 1 : ℕ) : ℝ) ≤
                ((a + 1 + (N - (t + 1)) : ℕ) : ℝ) := by
              exact_mod_cast Nat.le_add_right (a + 1) (N - (t + 1))
            have hdiff :
                ((a + 1 + (N - (t + 1)) : ℕ) : ℝ) * ((a + 2 : ℕ) : ℝ) -
                  (((a + 1 + (N - (t + 1)) : ℕ) : ℝ) + 1) * ((a + 1 : ℕ) : ℝ)
                    =
                  ((a + 1 + (N - (t + 1)) : ℕ) : ℝ) - ((a + 1 : ℕ) : ℝ) := by
              norm_num
              ring
            have hnonneg :
                0 ≤ ((a + 1 + (N - (t + 1)) : ℕ) : ℝ) - ((a + 1 : ℕ) : ℝ) :=
              sub_nonneg.mpr hBge
            nlinarith
          calc
            c t = ((a + 1 + (N - t) : ℕ) : ℝ) * R ^ (N - t) := rfl
            _ = (((a + 1 + (N - t) : ℕ) : ℝ) * R) * R ^ (N - (t + 1)) := by
              rw [← hpred, pow_succ]
              ring
            _ ≤ ((a + 1 + (N - (t + 1)) : ℕ) : ℝ) * R ^ (N - (t + 1)) := by
              gcongr
            _ = c (t + 1) := rfl
        have hscaled : (∑ t ∈ Finset.range (N + 1), (c t : ℂ) * y ^ t) = 0 := by
          have hfactor :
              (∑ t ∈ Finset.range (N + 1), (c t : ℂ) * y ^ t) =
                ((R : ℂ) ^ N / z ^ N) *
                  (∑ t ∈ Finset.range (N + 1),
                    ((a + 1 + (N - t) : ℕ) : ℂ) * z ^ (N - t)) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro t ht
            have htle : t ≤ N := by
              exact Nat.le_of_lt_succ (Finset.mem_range.mp ht)
            rw [hydef]
            dsimp only [c]
            have hRpow_real :
                (((a + 1 : ℕ) : ℝ) ^ (N - t) /
                    ((a + 2 : ℕ) : ℝ) ^ (N - t)) = R ^ (N - t) := by
              rw [← div_pow, ← hRdef]
            exact (by
              have hst : (N - t) + t = N := Nat.sub_add_cancel htle
              rw [div_pow]
              rw [show (((((a + 1 + (N - t) : ℕ) : ℝ) *
                    ((((a + 1 : ℕ) : ℝ) ^ (N - t) /
                      ((a + 2 : ℕ) : ℝ) ^ (N - t)) : ℝ) : ℝ) : ℂ)) =
                  ((a + 1 + (N - t) : ℕ) : ℂ) * (R : ℂ) ^ (N - t) by
                    rw [hRpow_real]
                    norm_num]
              rw [div_pow]
              calc
                ((a + 1 + (N - t) : ℕ) : ℂ) * (R : ℂ) ^ (N - t) *
                    ((R : ℂ) ^ t / z ^ t)
                    = ((R : ℂ) ^ ((N - t) + t) / z ^ t) *
                        (((a + 1 + (N - t) : ℕ) : ℂ)) := by ring_nf
                _ = (((R : ℂ) ^ N / z ^ N) *
                    ((((a + 1 + (N - t) : ℕ) : ℂ)) * z ^ (N - t))) := by
                    rw [hst]
                    field_simp [pow_ne_zero N hz_ne_zero, pow_ne_zero t hz_ne_zero]
                    rw [← hst, pow_add]
                    have hsub : N - t + t - t = N - t := by omega
                    rw [hsub]
                    ring)
          have hreflect :
              (∑ t ∈ Finset.range (N + 1),
                ((a + 1 + (N - t) : ℕ) : ℂ) * z ^ (N - t)) =
                ∑ r ∈ Finset.range (b - a), ((a + 1 + r : ℕ) : ℂ) * z ^ r := by
            rw [hN_succ]
            simpa [N] using
              (Finset.sum_range_reflect
                (fun r => ((a + 1 + r : ℕ) : ℂ) * z ^ r) (b - a))
          rw [hfactor, hreflect, htail_range, mul_zero]
        exact putnam_2014_a5_no_root_of_mono_coeffs c N hc0 hmono hy hscaled
      have hstrict : ((a - 1 : ℕ) : ℝ) / (a : ℝ) <
          ((a + 1 : ℕ) : ℝ) / ((a + 2 : ℕ) : ℝ) := by
        have hapos : (0 : ℝ) < a := by exact_mod_cast ha
        have ha2pos : (0 : ℝ) < ((a + 2 : ℕ) : ℝ) := by positivity
        have ha1 : 1 ≤ a := Nat.succ_le_of_lt ha
        rw [Nat.cast_sub ha1]
        rw [div_lt_div_iff₀ hapos ha2pos]
        norm_num
        nlinarith
      exact not_lt_of_ge (htail_lower.trans hupper) hstrict
  have hgcd_unit : IsUnit (EuclideanDomain.gcd (P j) (P k)) := by
    by_contra hgcd_not_unit
    have hgcd_ne_zero : EuclideanDomain.gcd (P j) (P k) ≠ 0 := by
      intro hg
      obtain ⟨q, hq⟩ := EuclideanDomain.gcd_dvd_left (P j) (P k)
      have hpj0 : P j = 0 := by
        rw [hq, hg, zero_mul]
      exact hP_ne_zero j hpos.1 hpj0
    have hdeg_ne_zero : (EuclideanDomain.gcd (P j) (P k)).degree ≠ 0 := by
      intro hdeg
      exact hgcd_not_unit ((Polynomial.isUnit_iff_degree_eq_zero).2 hdeg)
    have hdeg_nonneg : (0 : WithBot ℕ) ≤ (EuclideanDomain.gcd (P j) (P k)).degree :=
      Polynomial.zero_le_degree_iff.mpr hgcd_ne_zero
    have hdeg_pos : (0 : WithBot ℕ) < (EuclideanDomain.gcd (P j) (P k)).degree :=
      lt_of_le_of_ne hdeg_nonneg (Ne.symm hdeg_ne_zero)
    obtain ⟨z, hzroot⟩ := Complex.exists_root hdeg_pos
    have hboth := (Polynomial.isRoot_gcd_iff_isRoot_left_right
      (f := P j) (g := P k) (α := z)).1 hzroot
    rcases Nat.lt_or_gt_of_ne hjk with hjlt | hklt
    · exact hordered hpos.1 hjlt hboth.1 hboth.2
    · exact hordered hpos.2 hklt hboth.2 hboth.1
  exact (EuclideanDomain.gcd_isUnit_iff (x := P j) (y := P k)).1 hgcd_unit
