import Mathlib

open Topology MvPolynomial Filter Set

private abbrev putnam_2009_b2_reachable (c : ℝ) : Prop :=
  ∃ s : ℕ → ℝ, s 0 = 0 ∧ StrictMono s ∧
    (∃ n : ℕ, s n = 1 ∧
      ((∑ i ∈ Finset.range n,
        ((s (i + 1)) ^ 3 - (s i) * (s (i + 1)) ^ 2)) = c))

noncomputable abbrev putnam_2009_b2_solution : Set ℝ := Ioc ((1 : ℝ) / 3) 1
-- Ioc (1 / 3) 1

private noncomputable def putnam_2009_b2_A (m : ℕ) : ℝ :=
  ((m : ℝ) + 1) * (2 * (m : ℝ) + 1) / (6 * (m : ℝ) ^ 2)

private lemma putnam_2009_b2_sum_range_succ_sq (n : ℕ) :
    (∑ i ∈ Finset.range n, ((i + 1 : ℝ) ^ 2)) =
      (n : ℝ) * (n + 1) * (2 * n + 1) / 6 := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ]
      rw [ih]
      push_cast
      ring_nf

private lemma putnam_2009_b2_uniform_cost_formula {m : ℕ} (hm : m ≠ 0) :
    (∑ i ∈ Finset.range m,
      ((((i + 1 : ℝ) / (m : ℝ)) ^ 3 -
        ((i : ℝ) / (m : ℝ)) * (((i + 1 : ℝ) / (m : ℝ)) ^ 2)))) =
      putnam_2009_b2_A m := by
  have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast hm
  dsimp [putnam_2009_b2_A]
  calc
    (∑ i ∈ Finset.range m,
      ((((i + 1 : ℝ) / (m : ℝ)) ^ 3 -
        ((i : ℝ) / (m : ℝ)) * (((i + 1 : ℝ) / (m : ℝ)) ^ 2))))
        = ∑ i ∈ Finset.range m, ((i + 1 : ℝ) ^ 2 / (m : ℝ) ^ 3) := by
          apply Finset.sum_congr rfl
          intro i hi
          field_simp [hmR]
          ring
    _ = ((m : ℝ) * ((m : ℝ) + 1) * (2 * (m : ℝ) + 1) / 6) /
          (m : ℝ) ^ 3 := by
          rw [← Finset.sum_div]
          rw [putnam_2009_b2_sum_range_succ_sq]
    _ = ((m : ℝ) + 1) * (2 * (m : ℝ) + 1) / (6 * (m : ℝ) ^ 2) := by
          field_simp [hmR]

private lemma putnam_2009_b2_A_le {m : ℕ} (hm : m ≠ 0) :
    putnam_2009_b2_A m ≤ (1 : ℝ) / 3 + 1 / (m : ℝ) := by
  have hmpos : 0 < (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hm
  have hmge : (1 : ℝ) ≤ (m : ℝ) := by
    exact_mod_cast (Nat.succ_le_iff.mpr (Nat.pos_of_ne_zero hm))
  dsimp [putnam_2009_b2_A]
  field_simp [hmpos.ne']
  nlinarith

private lemma putnam_2009_b2_exists_A_lt {c : ℝ} (hc : (1 : ℝ) / 3 < c) :
    ∃ m : ℕ, m ≠ 0 ∧ putnam_2009_b2_A m < c := by
  have hε : 0 < c - (1 : ℝ) / 3 := by linarith
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (K := ℝ) hε
  refine ⟨n + 1, Nat.succ_ne_zero n, ?_⟩
  have hle := putnam_2009_b2_A_le (m := n + 1) (Nat.succ_ne_zero n)
  have hcast : (((n + 1 : ℕ) : ℝ)) = (n : ℝ) + 1 := by norm_num
  have htarget : (1 : ℝ) / 3 + 1 / ((n + 1 : ℕ) : ℝ) < c := by
    rw [hcast]
    linarith
  exact lt_of_le_of_lt hle htarget

private noncomputable def putnam_2009_b2_path (m : ℕ) (t : ℝ) : ℕ → ℝ :=
  fun k =>
    if k ≤ m then
      (k : ℝ) * t / (m : ℝ)
    else
      1 + ((k - (m + 1) : ℕ) : ℝ)

private lemma putnam_2009_b2_path_zero (m : ℕ) (t : ℝ) :
    putnam_2009_b2_path m t 0 = 0 := by
  dsimp [putnam_2009_b2_path]
  simp

private lemma putnam_2009_b2_path_m {m : ℕ} (hm : m ≠ 0) (t : ℝ) :
    putnam_2009_b2_path m t m = t := by
  have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast hm
  dsimp [putnam_2009_b2_path]
  simp
  field_simp [hmR]

private lemma putnam_2009_b2_path_succ_m {m : ℕ} (t : ℝ) :
    putnam_2009_b2_path m t (m + 1) = 1 := by
  dsimp [putnam_2009_b2_path]
  have hnot : ¬ m + 1 ≤ m := Nat.not_succ_le_self m
  simp [hnot]

private lemma putnam_2009_b2_path_strict {m : ℕ} (hm : m ≠ 0) {t : ℝ}
    (ht0 : 0 < t) (ht1 : t < 1) :
    StrictMono (putnam_2009_b2_path m t) := by
  refine strictMono_nat_of_lt_succ ?_
  intro k
  rcases lt_trichotomy k m with hlt | heq | hgt
  · have hk : k ≤ m := le_of_lt hlt
    have hks : k + 1 ≤ m := Nat.succ_le_of_lt hlt
    have hmRpos : 0 < (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hm
    dsimp [putnam_2009_b2_path]
    simp [hk, hks]
    field_simp [hmRpos.ne']
    nlinarith
  · subst k
    rw [putnam_2009_b2_path_m (m := m) hm, putnam_2009_b2_path_succ_m]
    exact ht1
  · have hk : ¬ k ≤ m := not_le_of_gt hgt
    have hks : ¬ k + 1 ≤ m := by omega
    dsimp [putnam_2009_b2_path]
    simp [hk, hks]
    exact_mod_cast (by omega : k - (m + 1) < k - m)

private lemma putnam_2009_b2_path_cost_formula {m : ℕ} (hm : m ≠ 0) (t : ℝ) :
    (∑ i ∈ Finset.range (m + 1),
      ((putnam_2009_b2_path m t (i + 1)) ^ 3 -
        putnam_2009_b2_path m t i * (putnam_2009_b2_path m t (i + 1)) ^ 2)) =
      putnam_2009_b2_A m * t ^ 3 + (1 - t) := by
  have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast hm
  rw [Finset.sum_range_succ]
  calc
    (∑ i ∈ Finset.range m,
      ((putnam_2009_b2_path m t (i + 1)) ^ 3 -
        putnam_2009_b2_path m t i * (putnam_2009_b2_path m t (i + 1)) ^ 2)) +
        ((putnam_2009_b2_path m t (m + 1)) ^ 3 -
          putnam_2009_b2_path m t m * (putnam_2009_b2_path m t (m + 1)) ^ 2)
        = (∑ i ∈ Finset.range m,
            (t ^ 3 * ((((i + 1 : ℝ) / (m : ℝ)) ^ 3 -
              ((i : ℝ) / (m : ℝ)) *
                (((i + 1 : ℝ) / (m : ℝ)) ^ 2))))) + (1 - t) := by
          congr 1
          · apply Finset.sum_congr rfl
            intro i hi
            have hi_lt : i < m := Finset.mem_range.mp hi
            have hi_le : i ≤ m := le_of_lt hi_lt
            have his_le : i + 1 ≤ m := Nat.succ_le_of_lt hi_lt
            dsimp [putnam_2009_b2_path]
            simp [hi_le, his_le]
            field_simp [hmR]
          · rw [putnam_2009_b2_path_succ_m, putnam_2009_b2_path_m (m := m) hm]
            ring
    _ = t ^ 3 * (∑ i ∈ Finset.range m,
            ((((i + 1 : ℝ) / (m : ℝ)) ^ 3 -
              ((i : ℝ) / (m : ℝ)) *
                (((i + 1 : ℝ) / (m : ℝ)) ^ 2)))) + (1 - t) := by
          rw [Finset.mul_sum]
    _ = putnam_2009_b2_A m * t ^ 3 + (1 - t) := by
          rw [putnam_2009_b2_uniform_cost_formula hm]
          ring

private lemma putnam_2009_b2_exists_t_for_cost {m : ℕ} {c : ℝ}
    (hA : putnam_2009_b2_A m < c) (hc1 : c < 1) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ putnam_2009_b2_A m * t ^ 3 + (1 - t) = c := by
  let F : ℝ → ℝ := fun t => putnam_2009_b2_A m * t ^ 3 + (1 - t)
  have hcont : ContinuousOn F (Icc (0 : ℝ) 1) := by
    dsimp [F]
    fun_prop
  have hcI : c ∈ Icc (F 1) (F 0) := by
    constructor
    · dsimp [F]
      norm_num
      exact hA.le
    · dsimp [F]
      norm_num
      exact hc1.le
  rcases intermediate_value_Icc' (show (0 : ℝ) ≤ 1 by norm_num) hcont hcI with
    ⟨t, htI, htF⟩
  have ht0ne : t ≠ 0 := by
    intro ht0
    have : (1 : ℝ) = c := by
      simpa [F, ht0] using htF
    linarith
  have ht1ne : t ≠ 1 := by
    intro ht1
    have : putnam_2009_b2_A m = c := by
      simpa [F, ht1] using htF
    linarith
  refine ⟨t, ?_, ?_, htF⟩
  · exact lt_of_le_of_ne htI.1 (Ne.symm ht0ne)
  · exact lt_of_le_of_ne htI.2 ht1ne

private lemma putnam_2009_b2_reachable_one : putnam_2009_b2_reachable 1 := by
  refine ⟨fun k : ℕ => (k : ℝ), ?_, ?_, 1, ?_, ?_⟩
  · norm_num
  · exact strictMono_nat_of_lt_succ (fun n => by norm_num)
  · norm_num
  · norm_num [Finset.sum_range_succ]

private lemma putnam_2009_b2_Ioc_mem_reachable {c : ℝ}
    (hc : c ∈ Ioc ((1 : ℝ) / 3) 1) :
    putnam_2009_b2_reachable c := by
  by_cases hc_eq : c = 1
  · subst c
    exact putnam_2009_b2_reachable_one
  · have hc_lt1 : c < 1 := lt_of_le_of_ne hc.2 hc_eq
    rcases putnam_2009_b2_exists_A_lt hc.1 with ⟨m, hm, hAm⟩
    rcases putnam_2009_b2_exists_t_for_cost hAm hc_lt1 with ⟨t, ht0, ht1, htcost⟩
    refine ⟨putnam_2009_b2_path m t, putnam_2009_b2_path_zero m t,
      putnam_2009_b2_path_strict hm ht0 ht1, m + 1, putnam_2009_b2_path_succ_m t, ?_⟩
    rw [putnam_2009_b2_path_cost_formula hm, htcost]

private lemma putnam_2009_b2_reachable_mem_Ioc {c : ℝ}
    (hc : putnam_2009_b2_reachable c) :
    c ∈ Ioc ((1 : ℝ) / 3) 1 := by
  rcases hc with ⟨s, hs0, hsmono, n, hsn, hsum⟩
  have hnpos : 0 < n := by
    by_contra hnot
    have hn0 : n = 0 := Nat.eq_zero_of_not_pos hnot
    have : (0 : ℝ) = 1 := by
      rw [← hs0, ← hsn, hn0]
    norm_num at this
  have hmono : Monotone s := hsmono.monotone
  let E : ℝ := ∑ i ∈ Finset.range n,
    (((s (i + 1) - s i) ^ 2 * (2 * s (i + 1) + s i)) / 3)
  have hcost_decomp :
      (∑ i ∈ Finset.range n,
        ((s (i + 1)) ^ 3 - (s i) * (s (i + 1)) ^ 2)) = (1 : ℝ) / 3 + E := by
    dsimp [E]
    calc
      (∑ i ∈ Finset.range n,
        ((s (i + 1)) ^ 3 - (s i) * (s (i + 1)) ^ 2))
          = ∑ i ∈ Finset.range n,
              (((s (i + 1)) ^ 3 - (s i) ^ 3) / 3 +
                ((s (i + 1) - s i) ^ 2 * (2 * s (i + 1) + s i)) / 3) := by
            apply Finset.sum_congr rfl
            intro i hi
            ring
      _ = (∑ i ∈ Finset.range n, (((s (i + 1)) ^ 3 - (s i) ^ 3) / 3)) +
            (∑ i ∈ Finset.range n,
              (((s (i + 1) - s i) ^ 2 * (2 * s (i + 1) + s i)) / 3)) := by
            rw [Finset.sum_add_distrib]
      _ = ((∑ i ∈ Finset.range n, ((s (i + 1)) ^ 3 - (s i) ^ 3)) / 3) +
            (∑ i ∈ Finset.range n,
              (((s (i + 1) - s i) ^ 2 * (2 * s (i + 1) + s i)) / 3)) := by
            rw [Finset.sum_div]
      _ = (1 : ℝ) / 3 +
            (∑ i ∈ Finset.range n,
              (((s (i + 1) - s i) ^ 2 * (2 * s (i + 1) + s i)) / 3)) := by
            rw [Finset.sum_range_sub (fun i => (s i) ^ 3)]
            rw [hsn, hs0]
            norm_num
  have hEpos : 0 < E := by
    dsimp [E]
    refine Finset.sum_pos' ?hnonneg ⟨0, Finset.mem_range.mpr hnpos, ?hpos⟩
    · intro i hi
      have hsi_nonneg : 0 ≤ s i := by
        rw [← hs0]
        exact hmono (Nat.zero_le i)
      have hsip_nonneg : 0 ≤ s (i + 1) := by
        rw [← hs0]
        exact hmono (Nat.zero_le (i + 1))
      have hfactor : 0 ≤ 2 * s (i + 1) + s i := by nlinarith
      exact div_nonneg (mul_nonneg (sq_nonneg _) hfactor) (by norm_num)
    · have hs1pos : 0 < s 1 := by
        rw [← hs0]
        exact hsmono (by norm_num : 0 < 1)
      have hdiff : 0 < s 1 - s 0 := by linarith
      have hfactor : 0 < 2 * s 1 + s 0 := by linarith
      exact div_pos (mul_pos (pow_pos hdiff 2) hfactor) (by norm_num)
  have hlower : (1 : ℝ) / 3 < c := by
    rw [← hsum, hcost_decomp]
    linarith
  have hupper_sum :
      (∑ i ∈ Finset.range n,
        ((s (i + 1)) ^ 3 - (s i) * (s (i + 1)) ^ 2)) ≤ 1 := by
    calc
      (∑ i ∈ Finset.range n,
        ((s (i + 1)) ^ 3 - (s i) * (s (i + 1)) ^ 2))
          ≤ ∑ i ∈ Finset.range n, (s (i + 1) - s i) := by
            refine Finset.sum_le_sum ?_
            intro i hi
            have hi_lt : i < n := Finset.mem_range.mp hi
            have hs_step : s i < s (i + 1) := hsmono (Nat.lt_succ_self i)
            have hdiff_nonneg : 0 ≤ s (i + 1) - s i := by linarith
            have hb_nonneg : 0 ≤ s (i + 1) := by
              rw [← hs0]
              exact hmono (Nat.zero_le (i + 1))
            have hb_le_one : s (i + 1) ≤ 1 := by
              rw [← hsn]
              exact hmono (Nat.succ_le_of_lt hi_lt)
            have hb_sq_le_b : (s (i + 1)) ^ 2 ≤ s (i + 1) := by
              nlinarith [mul_nonneg hb_nonneg (sub_nonneg.mpr hb_le_one)]
            have hb_sq_le_one : (s (i + 1)) ^ 2 ≤ 1 := hb_sq_le_b.trans hb_le_one
            calc
              (s (i + 1)) ^ 3 - (s i) * (s (i + 1)) ^ 2
                  = (s (i + 1)) ^ 2 * (s (i + 1) - s i) := by ring
              _ ≤ 1 * (s (i + 1) - s i) :=
                  mul_le_mul_of_nonneg_right hb_sq_le_one hdiff_nonneg
              _ = s (i + 1) - s i := by ring
      _ = 1 := by
            rw [Finset.sum_range_sub (fun i => s i)]
            rw [hsn, hs0]
            ring
  have hupper : c ≤ 1 := by
    rw [← hsum]
    exact hupper_sum
  exact ⟨hlower, hupper⟩
/--
A game involves jumping to the right on the real number line. If $a$ and $b$ are real numbers and $b > a$, the cost of jumping from $a$ to $b$ is $b^3-ab^2$. For what real numbers $c$ can one travel from $0$ to $1$ in a finite number of jumps with total cost exactly $c$?
-/
theorem putnam_2009_b2
: ({c : ℝ | ∃ s : ℕ → ℝ, s 0 = 0 ∧ StrictMono s ∧ (∃ n : ℕ, s n = 1 ∧ ((∑ i ∈ Finset.range n, ((s (i + 1)) ^ 3 - (s i) * (s (i + 1)) ^ 2)) = c))} = putnam_2009_b2_solution) :=
by
  rw [putnam_2009_b2_solution]
  ext c
  constructor
  · intro hc
    exact putnam_2009_b2_reachable_mem_Ioc (by
      simpa [putnam_2009_b2_reachable] using hc)
  · intro hc
    simpa [putnam_2009_b2_reachable] using putnam_2009_b2_Ioc_mem_reachable hc
