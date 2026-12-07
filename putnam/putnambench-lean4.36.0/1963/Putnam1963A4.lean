import Mathlib

open Filter Set

private lemma putnam_1963_a4_step {a : ℕ → ℝ} (ha : ∀ n, 0 < a n) {n : ℕ} (hn : 0 < n)
    (hT : (n : ℝ) * ((1 + a (n + 1)) / a n - 1) < 1) :
    a (n + 1) / (n + 1 : ℝ) < a n / (n : ℝ) - 1 / (n + 1 : ℝ) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hnp1R : (0 : ℝ) < n + 1 := by positivity
  have han : 0 < a n := ha n
  have h1 : ((1 + a (n + 1)) / a n - 1) < 1 / (n : ℝ) := by
    rw [lt_div_iff₀' hnR]
    simpa [mul_comm, mul_left_comm, mul_assoc] using hT
  have h2 : (1 + a (n + 1)) / a n < 1 + 1 / (n : ℝ) := by linarith
  have h3 : 1 + a (n + 1) < (1 + 1 / (n : ℝ)) * a n := by
    rw [div_lt_iff₀ han] at h2
    simpa [mul_comm, mul_left_comm, mul_assoc] using h2
  have h4 : a (n + 1) < ((n : ℝ) + 1) / (n : ℝ) * a n - 1 := by
    calc
      a (n + 1) < (1 + 1 / (n : ℝ)) * a n - 1 := by linarith
      _ = (((n : ℝ) + 1) / (n : ℝ)) * a n - 1 := by field_simp [hnR.ne']
  rw [div_lt_iff₀ hnp1R]
  calc
    a (n + 1) < ((n : ℝ) + 1) / (n : ℝ) * a n - 1 := h4
    _ = (a n / (n : ℝ) - 1 / ((n : ℝ) + 1)) * ((n : ℝ) + 1) := by
      field_simp [hnR.ne']

private lemma putnam_1963_a4_harmonic_tail_tendsto (N : ℕ) :
    Tendsto (fun k : ℕ => ∑ i ∈ Finset.range k, (1 / (N + i + 1 : ℝ))) atTop atTop := by
  let H : ℕ → ℝ := fun m => ∑ i ∈ Finset.range m, (1 / (i + 1 : ℝ))
  have hH : Tendsto (fun k : ℕ => H (N + k)) atTop atTop := by
    have h := Real.tendsto_sum_range_one_div_nat_succ_atTop.comp
      (tendsto_add_atTop_nat N)
    simpa [H, Nat.add_comm, Function.comp_def] using h
  have hHsub : Tendsto (fun k : ℕ => H (N + k) + (-H N)) atTop atTop :=
    Filter.tendsto_atTop_add_const_right atTop (-H N) hH
  have hEq :
      (fun k : ℕ => H (N + k) + (-H N)) =
        fun k : ℕ => ∑ i ∈ Finset.range k, (1 / (N + i + 1 : ℝ)) := by
    funext k
    have hsplit := Finset.sum_range_add (fun i : ℕ => (1 / (i + 1 : ℝ))) N k
    have hsplit' :
        H (N + k) = H N + (∑ x ∈ Finset.range k, (1 / (N + x + 1 : ℝ))) := by
      simpa [H, Nat.cast_add, add_assoc, add_comm, add_left_comm] using hsplit
    linarith
  simpa [hEq] using hHsub

private lemma putnam_1963_a4_not_eventually_lt_one
    (T : (ℕ → ℝ) → (ℕ → ℝ))
    (T_def : ∀ a n, T a n = n * ((1 + a (n + 1)) / a n - 1))
    {a : ℕ → ℝ} (ha : ∀ n, 0 < a n) :
    ¬ (∀ᶠ n in atTop, T a n < 1) := by
  intro hsmall
  have hEventually : ∀ᶠ n in atTop, 1 ≤ n ∧ T a n < 1 :=
    (eventually_ge_atTop 1).and hsmall
  rw [eventually_atTop] at hEventually
  rcases hEventually with ⟨N, hN⟩
  have hNpos : 0 < N := Nat.succ_le_iff.mp (hN N le_rfl).1
  have hstep : ∀ n ≥ N,
      a (n + 1) / (n + 1 : ℝ) < a n / (n : ℝ) - 1 / (n + 1 : ℝ) := by
    intro n hn
    have hnpos : 0 < n := Nat.succ_le_iff.mp (hN n hn).1
    refine putnam_1963_a4_step ha hnpos ?_
    simpa [T_def a n] using (hN n hn).2
  have htel : ∀ k : ℕ,
      a (N + k) / (N + k : ℝ) ≤
        a N / (N : ℝ) - ∑ i ∈ Finset.range k, (1 / (N + i + 1 : ℝ)) := by
    intro k
    induction k with
    | zero =>
        simp
    | succ k ih =>
        have hstepk := hstep (N + k) (Nat.le_add_right N k)
        have hle1 := le_of_lt hstepk
        have ih' :
            a (N + k) / ((N + k : ℕ) : ℝ) ≤
              a N / (N : ℝ) - ∑ i ∈ Finset.range k, (1 / (N + i + 1 : ℝ)) := by
          simpa [Nat.cast_add] using ih
        have hle1norm :
            a (N + (k + 1)) / (N + (k + 1) : ℝ) ≤
              a (N + k) / ((N + k : ℕ) : ℝ) - 1 / (((N + k : ℕ) : ℝ) + 1) := by
          convert hle1 using 1
          simp [Nat.cast_add, add_assoc]
        have hgoal :
            a (N + (k + 1)) / ((N : ℝ) + ((k : ℝ) + 1)) ≤
              a N / (N : ℝ) - ∑ i ∈ Finset.range (k + 1), (1 / (N + i + 1 : ℝ)) := by
          calc
            a (N + (k + 1)) / ((N : ℝ) + ((k : ℝ) + 1))
                ≤ a (N + k) / ((N + k : ℕ) : ℝ) - 1 / (((N + k : ℕ) : ℝ) + 1) := by
                  exact hle1norm
            _ ≤ (a N / (N : ℝ) - ∑ i ∈ Finset.range k, (1 / (N + i + 1 : ℝ))) -
                  1 / (((N + k : ℕ) : ℝ) + 1) := by linarith
            _ = a N / (N : ℝ) - ∑ i ∈ Finset.range (k + 1), (1 / (N + i + 1 : ℝ)) := by
                  rw [Finset.sum_range_succ]
                  simp [Nat.cast_add, add_assoc, add_comm]
                  ring
        convert hgoal using 1
        simp [Nat.cast_add]
  have htail := putnam_1963_a4_harmonic_tail_tendsto N
  have hlarge_event :
      ∀ᶠ k : ℕ in atTop,
        a N / (N : ℝ) < ∑ i ∈ Finset.range k, (1 / (N + i + 1 : ℝ)) :=
    htail.eventually (Ioi_mem_atTop (a N / (N : ℝ)))
  rw [eventually_atTop] at hlarge_event
  rcases hlarge_event with ⟨K, hK⟩
  have hlarge := hK K le_rfl
  have hden : 0 < (N + K : ℝ) := by exact_mod_cast Nat.add_pos_left hNpos K
  have hypos : 0 < a (N + K) / (N + K : ℝ) := div_pos (ha (N + K)) hden
  have hyupper := htel K
  nlinarith

private lemma putnam_1963_a4_linear_tendsto
    (T : (ℕ → ℝ) → (ℕ → ℝ))
    (T_def : ∀ a n, T a n = n * ((1 + a (n + 1)) / a n - 1))
    {A : ℝ} (hA : 0 < A) :
    Tendsto (T (fun n : ℕ => A * (n + 1))) atTop (nhds (1 + 1 / A)) := by
  have hAne : A ≠ 0 := ne_of_gt hA
  have hformula : T (fun n : ℕ => A * (n + 1)) =
      fun n : ℕ => (1 + 1 / A) * ((n : ℝ) / (n + 1 : ℝ)) := by
    funext n
    have hnp1 : ((n : ℝ) + 1) ≠ 0 := by positivity
    rw [T_def]
    field_simp [hAne, hnp1]
    rw [show ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 by norm_num]
    ring
  have hratio : Tendsto (fun n : ℕ => (n : ℝ) / (n + 1 : ℝ)) atTop (nhds 1) :=
    tendsto_natCast_div_add_atTop (1 : ℝ)
  have hlim :
      Tendsto (fun n : ℕ => (1 + 1 / A) * ((n : ℝ) / (n + 1 : ℝ))) atTop
        (nhds ((1 + 1 / A) * 1)) :=
    hratio.const_mul (1 + 1 / A)
  simpa [hformula] using hlim

/--
Let $\{a_n\}$ be a sequence of positive real numbers. Show that $\limsup_{n \to \infty} n\left(\frac{1+a_{n+1}}{a_n}-1\right) \geq 1$. Show that the number $1$ on the right-hand side of this inequality cannot be replaced by any larger number. (The symbol $\limsup$ is sometimes written $\overline{\lim}$.)
-/
theorem putnam_1963_a4
    (T : (ℕ → ℝ) → (ℕ → ℝ))
    (T_def : ∀ a n, T a n = n * ((1 + a (n + 1)) / a n - 1))
    (P : (ℕ → ℝ) → ℝ → Prop)
    (P_def : ∀ a C, P a C ↔ C ≤ limsup (T a) atTop ∨ ¬ BddAbove (range (T a))) :
    (∀ a, (∀ n, 0 < a n) → P a 1) ∧ (∀ C > 1, ∃ a, (∀ n, 0 < a n) ∧ ¬ P a C) :=
  by
  constructor
  · intro a ha
    refine (P_def a 1).2 ?_
    by_cases hbdd : BddAbove (range (T a))
    · left
      by_contra hlt
      have hsmall : ∀ᶠ n in atTop, T a n < 1 :=
        eventually_lt_of_limsup_lt (not_le.mp hlt) hbdd.isBoundedUnder_of_range
      exact putnam_1963_a4_not_eventually_lt_one T T_def ha hsmall
    · exact Or.inr hbdd
  · intro C hC
    let A : ℝ := 2 / (C - 1)
    have hCpos : 0 < C - 1 := sub_pos.mpr hC
    have hApos : 0 < A := by
      dsimp [A]
      positivity
    refine ⟨fun n : ℕ => A * (n + 1), ?_, ?_⟩
    · intro n
      positivity
    · have hlim : Tendsto (T (fun n : ℕ => A * (n + 1))) atTop (nhds (1 + 1 / A)) :=
        putnam_1963_a4_linear_tendsto T T_def hApos
      have hlimsup : limsup (T (fun n : ℕ => A * (n + 1))) atTop = 1 + 1 / A :=
        hlim.limsup_eq
      have hbdd : BddAbove (range (T (fun n : ℕ => A * (n + 1)))) :=
        hlim.bddAbove_range
      have hltC : 1 + 1 / A < C := by
        dsimp [A]
        field_simp [hCpos.ne']
        nlinarith
      rw [P_def]
      push_neg
      exact ⟨by simpa [hlimsup] using hltC, hbdd⟩
