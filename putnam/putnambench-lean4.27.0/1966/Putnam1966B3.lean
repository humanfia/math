import Mathlib

open Topology Filter

set_option maxHeartbeats 1000000

private def putnam1966B3_S (p : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.Icc 1 n, p i

private noncomputable def putnam1966B3_term (p : ℕ → ℝ) (n : ℕ) : ℝ :=
  p n * (n : ℝ) ^ 2 / (putnam1966B3_S p n) ^ 2

private lemma putnam1966B3_S_nonneg
    {p : ℕ → ℝ} (hpos : ∀ n : ℕ, p n > 0) (n : ℕ) :
    0 ≤ putnam1966B3_S p n := by
  refine Finset.sum_nonneg ?_
  intro i _
  exact le_of_lt (hpos i)

private lemma putnam1966B3_S_pos
    {p : ℕ → ℝ} (hpos : ∀ n : ℕ, p n > 0) {n : ℕ} (hn : 1 ≤ n) :
    0 < putnam1966B3_S p n := by
  refine Finset.sum_pos (fun i _ => hpos i) ?_
  exact ⟨1, by simp [hn]⟩

private lemma putnam1966B3_S_mono
    {p : ℕ → ℝ} (hpos : ∀ n : ℕ, p n > 0) {m n : ℕ} (hmn : m ≤ n) :
    putnam1966B3_S p m ≤ putnam1966B3_S p n := by
  refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc le_rfl hmn) ?_
  intro i _ _
  exact le_of_lt (hpos i)

private lemma putnam1966B3_S_eq_prev_add
    (p : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    putnam1966B3_S p n = putnam1966B3_S p (n - 1) + p n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  have hle : 1 ≤ k + 1 := by omega
  simp [putnam1966B3_S, Finset.sum_Icc_succ_top hle]

private lemma putnam1966B3_term_nonneg
    {p : ℕ → ℝ} (hpos : ∀ n : ℕ, p n > 0) (n : ℕ) :
    0 ≤ putnam1966B3_term p n := by
  exact div_nonneg (mul_nonneg (le_of_lt (hpos n)) (sq_nonneg _)) (sq_nonneg _)

private lemma putnam1966B3_p_div_sq_le_inv_sub_inv
    {p : ℕ → ℝ} (hpos : ∀ n : ℕ, p n > 0) {n : ℕ} (hn : 2 ≤ n) :
    p n / (putnam1966B3_S p n) ^ 2
      ≤ 1 / putnam1966B3_S p (n - 1) - 1 / putnam1966B3_S p n := by
  have hn1 : 1 ≤ n := by omega
  have hprev1 : 1 ≤ n - 1 := by omega
  have hprev_pos : 0 < putnam1966B3_S p (n - 1) :=
    putnam1966B3_S_pos hpos hprev1
  have hS_pos : 0 < putnam1966B3_S p n := putnam1966B3_S_pos hpos hn1
  have hp_pos : 0 < p n := hpos n
  have hS_eq := putnam1966B3_S_eq_prev_add p hn1
  have hdiff :
      1 / putnam1966B3_S p (n - 1) - 1 / putnam1966B3_S p n =
        p n / (putnam1966B3_S p (n - 1) * putnam1966B3_S p n) := by
    rw [hS_eq]
    field_simp [ne_of_gt hprev_pos, ne_of_gt (add_pos hprev_pos hp_pos)]
    ring
  have hprev_le : putnam1966B3_S p (n - 1) ≤ putnam1966B3_S p n := by
    exact putnam1966B3_S_mono hpos (Nat.sub_le n 1)
  have hden_le :
      putnam1966B3_S p (n - 1) * putnam1966B3_S p n
        ≤ (putnam1966B3_S p n) ^ 2 := by
    nlinarith [hprev_pos, hS_pos, hprev_le]
  calc
    p n / (putnam1966B3_S p n) ^ 2
        ≤ p n / (putnam1966B3_S p (n - 1) * putnam1966B3_S p n) := by
          exact div_le_div_of_nonneg_left (le_of_lt hp_pos)
            (mul_pos hprev_pos hS_pos) hden_le
    _ = 1 / putnam1966B3_S p (n - 1) - 1 / putnam1966B3_S p n := hdiff.symm

private lemma putnam1966B3_sum_p_div_sq_le_inv
    {p : ℕ → ℝ} (hpos : ∀ n : ℕ, p n > 0) {a b : ℕ}
    (ha : 2 ≤ a) (hab : a ≤ b) :
    ∑ n ∈ Finset.Ico a b, p n / (putnam1966B3_S p n) ^ 2
      ≤ 1 / putnam1966B3_S p (a - 1) := by
  have hterm :
      ∑ n ∈ Finset.Ico a b, p n / (putnam1966B3_S p n) ^ 2
        ≤ ∑ n ∈ Finset.Ico a b,
            (1 / putnam1966B3_S p (n - 1) - 1 / putnam1966B3_S p n) := by
    refine Finset.sum_le_sum ?_
    intro n hn
    have hn' : 2 ≤ n := by
      rw [Finset.mem_Ico] at hn
      omega
    exact putnam1966B3_p_div_sq_le_inv_sub_inv hpos hn'
  have htel :
      ∑ n ∈ Finset.Ico a b,
          (1 / putnam1966B3_S p (n - 1) - 1 / putnam1966B3_S p n)
        = 1 / putnam1966B3_S p (a - 1) - 1 / putnam1966B3_S p (b - 1) := by
    have h := Finset.sum_Ico_sub (fun k : ℕ => 1 / putnam1966B3_S p (k - 1)) hab
    have h' :
        ∑ n ∈ Finset.Ico a b,
            (1 / putnam1966B3_S p n - 1 / putnam1966B3_S p (n - 1))
          = 1 / putnam1966B3_S p (b - 1) -
            1 / putnam1966B3_S p (a - 1) := by
      simpa using h
    calc
      ∑ n ∈ Finset.Ico a b,
          (1 / putnam1966B3_S p (n - 1) - 1 / putnam1966B3_S p n)
          = - ∑ n ∈ Finset.Ico a b,
              (1 / putnam1966B3_S p n - 1 / putnam1966B3_S p (n - 1)) := by
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl ?_
            intro n _
            ring
      _ = -(1 / putnam1966B3_S p (b - 1) -
            1 / putnam1966B3_S p (a - 1)) := by rw [h']
      _ = 1 / putnam1966B3_S p (a - 1) - 1 / putnam1966B3_S p (b - 1) := by ring
  have hb1 : 1 ≤ b - 1 := by omega
  have hlast_nonneg : 0 ≤ 1 / putnam1966B3_S p (b - 1) := by
    exact div_nonneg zero_le_one (le_of_lt (putnam1966B3_S_pos hpos hb1))
  calc
    ∑ n ∈ Finset.Ico a b, p n / (putnam1966B3_S p n) ^ 2
        ≤ 1 / putnam1966B3_S p (a - 1) - 1 / putnam1966B3_S p (b - 1) := by
          exact hterm.trans_eq htel
    _ ≤ 1 / putnam1966B3_S p (a - 1) := by linarith

private lemma putnam1966B3_cauchy_block
    {p : ℕ → ℝ} (hpos : ∀ n : ℕ, p n > 0) {M : ℕ} (hM : 1 ≤ M) :
    (M : ℝ) ^ 2 / putnam1966B3_S p (2 * M - 1)
      ≤ ∑ i ∈ Finset.Ico M (2 * M), 1 / p i := by
  let A : ℝ := ∑ i ∈ Finset.Ico M (2 * M), p i
  let R : ℝ := ∑ i ∈ Finset.Ico M (2 * M), 1 / p i
  have hnonempty : (Finset.Ico M (2 * M)).Nonempty := by
    refine ⟨M, ?_⟩
    rw [Finset.mem_Ico]
    constructor <;> omega
  have hA_pos : 0 < A := by
    dsimp [A]
    exact Finset.sum_pos (fun i _ => hpos i) hnonempty
  have hcauchy :=
    Finset.sq_sum_div_le_sum_sq_div (s := Finset.Ico M (2 * M))
      (f := fun _ : ℕ => (1 : ℝ)) (g := p) (fun i _ => hpos i)
  have hcard : (Finset.Ico M (2 * M)).card = M := by
    simp
    omega
  have hdivA : (M : ℝ) ^ 2 / A ≤ R := by
    simpa [A, R, hcard] using hcauchy
  have hA_le_S : A ≤ putnam1966B3_S p (2 * M - 1) := by
    dsimp [A, putnam1966B3_S]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
    · intro i hi
      rw [Finset.mem_Ico] at hi
      rw [Finset.mem_Icc]
      omega
    · intro i _ _
      exact le_of_lt (hpos i)
  exact (div_le_div_of_nonneg_left (sq_nonneg (M : ℝ)) hA_pos hA_le_S).trans hdivA

private lemma putnam1966B3_block_bound
    {p : ℕ → ℝ} (hpos : ∀ n : ℕ, p n > 0) {M : ℕ} (hM : 1 ≤ M) :
    ∑ n ∈ Finset.Ico (2 * M) (4 * M), putnam1966B3_term p n
      ≤ 16 * ∑ i ∈ Finset.Ico M (2 * M), 1 / p i := by
  have hsum_le :
      ∑ n ∈ Finset.Ico (2 * M) (4 * M), putnam1966B3_term p n
        ≤ ∑ n ∈ Finset.Ico (2 * M) (4 * M),
            (16 * (M : ℝ) ^ 2) * (p n / (putnam1966B3_S p n) ^ 2) := by
    refine Finset.sum_le_sum ?_
    intro n hn
    rw [Finset.mem_Ico] at hn
    have hn_sq :
        (n : ℝ) ^ 2 ≤ 16 * (M : ℝ) ^ 2 := by
      have hn_le_nat : n ≤ 4 * M := by omega
      have hn_le_real : (n : ℝ) ≤ (4 * M : ℕ) := by exact_mod_cast hn_le_nat
      have hsquare : (n : ℝ) ^ 2 ≤ ((4 * M : ℕ) : ℝ) ^ 2 :=
        (sq_le_sq₀ (by positivity) (by positivity)).2 hn_le_real
      have hcast : ((4 * M : ℕ) : ℝ) = 4 * (M : ℝ) := by
        norm_num [Nat.cast_mul]
      calc
        (n : ℝ) ^ 2 ≤ ((4 * M : ℕ) : ℝ) ^ 2 := hsquare
        _ = 16 * (M : ℝ) ^ 2 := by
          rw [hcast]
          ring
    have hq_nonneg : 0 ≤ p n / (putnam1966B3_S p n) ^ 2 := by
      exact div_nonneg (le_of_lt (hpos n)) (sq_nonneg _)
    calc
      putnam1966B3_term p n
          = (p n / (putnam1966B3_S p n) ^ 2) * (n : ℝ) ^ 2 := by
            simp [putnam1966B3_term, div_eq_mul_inv, pow_two, mul_assoc, mul_comm, mul_left_comm]
      _ ≤ (p n / (putnam1966B3_S p n) ^ 2) * (16 * (M : ℝ) ^ 2) := by
            exact mul_le_mul_of_nonneg_left hn_sq hq_nonneg
      _ = (16 * (M : ℝ) ^ 2) * (p n / (putnam1966B3_S p n) ^ 2) := by ring
  have htel :
      ∑ n ∈ Finset.Ico (2 * M) (4 * M), p n / (putnam1966B3_S p n) ^ 2
        ≤ 1 / putnam1966B3_S p (2 * M - 1) := by
    exact putnam1966B3_sum_p_div_sq_le_inv hpos (by omega) (by omega)
  have hcauchy := putnam1966B3_cauchy_block hpos hM
  calc
    ∑ n ∈ Finset.Ico (2 * M) (4 * M), putnam1966B3_term p n
        ≤ (16 * (M : ℝ) ^ 2) *
            ∑ n ∈ Finset.Ico (2 * M) (4 * M), p n / (putnam1966B3_S p n) ^ 2 := by
          calc
            ∑ n ∈ Finset.Ico (2 * M) (4 * M), putnam1966B3_term p n
                ≤ ∑ n ∈ Finset.Ico (2 * M) (4 * M),
                    (16 * (M : ℝ) ^ 2) * (p n / (putnam1966B3_S p n) ^ 2) := hsum_le
            _ = (16 * (M : ℝ) ^ 2) *
                    ∑ n ∈ Finset.Ico (2 * M) (4 * M),
                      p n / (putnam1966B3_S p n) ^ 2 := by
                  rw [Finset.mul_sum]
    _ ≤ (16 * (M : ℝ) ^ 2) * (1 / putnam1966B3_S p (2 * M - 1)) := by
          exact mul_le_mul_of_nonneg_left htel (by positivity)
    _ = 16 * ((M : ℝ) ^ 2 / putnam1966B3_S p (2 * M - 1)) := by ring
    _ ≤ 16 * ∑ i ∈ Finset.Ico M (2 * M), 1 / p i := by
          exact mul_le_mul_of_nonneg_left hcauchy (by norm_num)

private lemma putnam1966B3_dyadic_bound
    {p : ℕ → ℝ} (hpos : ∀ n : ℕ, p n > 0) (K : ℕ) :
    ∑ n ∈ Finset.range (2 ^ (K + 1)), putnam1966B3_term p n
      ≤ putnam1966B3_term p 1 +
        16 * ∑ i ∈ Finset.Ico 1 (2 ^ K), 1 / p i := by
  induction K with
  | zero =>
      simp [Finset.sum_range_succ, putnam1966B3_term]
  | succ K ih =>
      let M : ℕ := 2 ^ K
      have hM : 1 ≤ M := by
        dsimp [M]
        exact Nat.one_le_two_pow
      have hpow_old : 2 ^ (K + 1) = 2 * M := by
        dsimp [M]
        rw [pow_succ]
        ring
      have hpow_new : 2 ^ (K + 2) = 4 * M := by
        dsimp [M]
        rw [show K + 2 = K + 1 + 1 by omega, pow_succ, pow_succ]
        ring
      have hrange_split :
          ∑ n ∈ Finset.range (2 ^ (K + 2)), putnam1966B3_term p n
            = ∑ n ∈ Finset.range (2 ^ (K + 1)), putnam1966B3_term p n +
              ∑ n ∈ Finset.Ico (2 * M) (4 * M), putnam1966B3_term p n := by
        rw [hpow_new, hpow_old]
        rw [show 4 * M = 2 * M + 2 * M by omega]
        rw [Finset.sum_range_add]
        have hblock_range :
            ∑ x ∈ Finset.range (2 * M), putnam1966B3_term p (2 * M + x)
              = ∑ n ∈ Finset.Ico (2 * M) (2 * M + 2 * M), putnam1966B3_term p n := by
          rw [Finset.sum_Ico_eq_sum_range]
          simp
        rw [hblock_range]
      have hrec_split :
          ∑ i ∈ Finset.Ico 1 (2 ^ K), 1 / p i +
            ∑ i ∈ Finset.Ico M (2 * M), 1 / p i
            = ∑ i ∈ Finset.Ico 1 (2 ^ (K + 1)), 1 / p i := by
        have hconsec :=
          Finset.sum_Ico_consecutive (fun i : ℕ => 1 / p i)
            hM (by omega : M ≤ 2 * M)
        simpa [M, pow_succ, mul_comm, mul_left_comm, mul_assoc] using hconsec
      have hblock := putnam1966B3_block_bound hpos hM
      calc
        ∑ n ∈ Finset.range (2 ^ (K + 2)), putnam1966B3_term p n
            = ∑ n ∈ Finset.range (2 ^ (K + 1)), putnam1966B3_term p n +
              ∑ n ∈ Finset.Ico (2 * M) (4 * M), putnam1966B3_term p n := hrange_split
        _ ≤ (putnam1966B3_term p 1 +
              16 * ∑ i ∈ Finset.Ico 1 (2 ^ K), 1 / p i) +
              16 * ∑ i ∈ Finset.Ico M (2 * M), 1 / p i := by
            exact add_le_add ih hblock
        _ = putnam1966B3_term p 1 +
              16 * ∑ i ∈ Finset.Ico 1 (2 ^ (K + 1)), 1 / p i := by
            rw [← hrec_split]
            ring

private lemma putnam1966B3_Icc_eq_range_sum
    (p : ℕ → ℝ) (m : ℕ) :
    ∑ n ∈ Finset.Icc 1 m, putnam1966B3_term p n
      = ∑ n ∈ Finset.range (m + 1), putnam1966B3_term p n := by
  have hIcc : Finset.Icc 1 m = Finset.Ico 1 (m + 1) := by
    ext n
    simp
  have hsplit :=
    Finset.sum_Ico_consecutive (putnam1966B3_term p)
      (by omega : 0 ≤ 1) (by omega : 1 ≤ m + 1)
  have hzero : ∑ n ∈ Finset.Ico 0 1, putnam1966B3_term p n = 0 := by
    simp [putnam1966B3_term]
  rw [hzero, zero_add] at hsplit
  calc
    ∑ n ∈ Finset.Icc 1 m, putnam1966B3_term p n
        = ∑ n ∈ Finset.Ico 1 (m + 1), putnam1966B3_term p n := by rw [hIcc]
    _ = ∑ n ∈ Finset.Ico 0 (m + 1), putnam1966B3_term p n := hsplit
    _ = ∑ n ∈ Finset.range (m + 1), putnam1966B3_term p n := by
          rw [Finset.range_eq_Ico]

/--
Let $p_1, p_2, \dots$ be a sequence of positive real numbers. Prove that if $\sum_{n=1}^{\infty} \frac{1}{p_n}$ converges, then $$\sum_{n=1}^{\infty} \frac {n^2 p_n}{(\sum_{i=1}^{n} p_i)^2}$$ also converges.
-/
theorem putnam_1966_b3
(p : ℕ → ℝ)
(hpos : ∀ n : ℕ, p n > 0)
(hconv : ∃ r : ℝ, Tendsto (fun m : ℕ => ∑ n ∈ Finset.Icc 1 m, 1/(p n)) atTop (𝓝 r))
: ∃ r : ℝ, Tendsto (fun m : ℕ => ∑ n ∈ Finset.Icc 1 m, (p n) * n^2/(∑ i ∈ Finset.Icc 1 n, p i)^2) atTop (𝓝 r) :=
by
  obtain ⟨r, hr⟩ := hconv
  let recip : ℕ → ℝ := fun n => 1 / p n
  let target : ℕ → ℝ := putnam1966B3_term p
  have hrecip_nonneg : ∀ n : ℕ, 0 ≤ recip n := by
    intro n
    dsimp [recip]
    exact div_nonneg zero_le_one (le_of_lt (hpos n))
  have hrec_mono : Monotone fun m : ℕ => ∑ n ∈ Finset.Icc 1 m, recip n := by
    intro a b hab
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc le_rfl hab) ?_
    intro i _ _
    exact hrecip_nonneg i
  have hrec_bound_Icc : ∀ m : ℕ, ∑ n ∈ Finset.Icc 1 m, recip n ≤ r := by
    intro m
    exact hrec_mono.ge_of_tendsto (by simpa [recip] using hr) m
  have hrec_bound_Ico : ∀ m : ℕ, ∑ n ∈ Finset.Ico 1 m, recip n ≤ r := by
    intro m
    calc
      ∑ n ∈ Finset.Ico 1 m, recip n ≤ ∑ n ∈ Finset.Icc 1 m, recip n := by
        refine Finset.sum_le_sum_of_subset_of_nonneg Finset.Ico_subset_Icc_self ?_
        intro i _ _
        exact hrecip_nonneg i
      _ ≤ r := hrec_bound_Icc m
  have htarget_nonneg : ∀ n : ℕ, 0 ≤ target n := by
    intro n
    exact putnam1966B3_term_nonneg hpos n
  have hpartial_bound :
      ∀ m : ℕ, ∑ n ∈ Finset.range m, target n ≤ putnam1966B3_term p 1 + 16 * r := by
    intro m
    have hmle : m ≤ 2 ^ (m + 1) := by
      exact Nat.le_of_lt ((Nat.lt_succ_self m).trans (Nat.lt_two_pow_self (n := m + 1)))
    calc
      ∑ n ∈ Finset.range m, target n
          ≤ ∑ n ∈ Finset.range (2 ^ (m + 1)), target n := by
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
            · intro n hn
              rw [Finset.mem_range] at hn ⊢
              exact lt_of_lt_of_le hn hmle
            · intro n _ _
              exact htarget_nonneg n
      _ ≤ putnam1966B3_term p 1 +
            16 * ∑ i ∈ Finset.Ico 1 (2 ^ m), 1 / p i := by
            simpa [target] using putnam1966B3_dyadic_bound hpos m
      _ ≤ putnam1966B3_term p 1 + 16 * r := by
            have hb := hrec_bound_Ico (2 ^ m)
            dsimp [recip] at hb
            nlinarith
  have hsummable : Summable target :=
    summable_of_sum_range_le htarget_nonneg hpartial_bound
  refine ⟨∑' n : ℕ, target n, ?_⟩
  have htend_range :
      Tendsto (fun m : ℕ => ∑ n ∈ Finset.range m, target n) atTop
        (𝓝 (∑' n : ℕ, target n)) :=
    hsummable.hasSum.tendsto_sum_nat
  have htend_shift :
      Tendsto (fun m : ℕ => ∑ n ∈ Finset.range (m + 1), target n) atTop
        (𝓝 (∑' n : ℕ, target n)) :=
    htend_range.comp (Filter.tendsto_add_atTop_nat 1)
  refine htend_shift.congr ?_
  intro m
  simpa [target, putnam1966B3_term, putnam1966B3_S] using
    (putnam1966B3_Icc_eq_range_sum p m).symm
