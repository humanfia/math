import Mathlib

open Nat Topology Filter

private def putnam_2004_a1_successes (attempts : ℕ → Fin 2) (n : ℕ) : ℕ :=
  ∑ i : Fin n, (attempts i).1

private def putnam_2004_a1_score (attempts : ℕ → Fin 2) (n : ℕ) : ℤ :=
  5 * (putnam_2004_a1_successes attempts n : ℤ) - 4 * (n : ℤ)

private lemma putnam_2004_a1_successes_succ (attempts : ℕ → Fin 2) (n : ℕ) :
    putnam_2004_a1_successes attempts (n + 1) =
      putnam_2004_a1_successes attempts n + (attempts n).1 := by
  simp [putnam_2004_a1_successes, Fin.sum_univ_castSucc]

private lemma putnam_2004_a1_score_succ_le (attempts : ℕ → Fin 2) (n : ℕ) :
    putnam_2004_a1_score attempts (n + 1) ≤ putnam_2004_a1_score attempts n + 1 := by
  have hshot_nat : (attempts n).1 ≤ 1 := by
    omega
  have hshot_int : ((attempts n).1 : ℤ) ≤ 1 := by exact_mod_cast hshot_nat
  unfold putnam_2004_a1_score
  rw [putnam_2004_a1_successes_succ]
  omega

private lemma putnam_2004_a1_score_neg_of_avg_lt
    (attempts : ℕ → Fin 2) (n : ℕ) (hn : 1 ≤ n)
    (havg : ((putnam_2004_a1_successes attempts n : ℝ) / n) < 0.8) :
    putnam_2004_a1_score attempts n < 0 := by
  have hnpos_nat : 0 < n := by omega
  have hnpos_real : (0 : ℝ) < n := by exact_mod_cast hnpos_nat
  have hlt : (5 : ℝ) * (putnam_2004_a1_successes attempts n : ℝ) < 4 * (n : ℝ) := by
    norm_num at havg ⊢
    have hmul := (div_lt_iff₀ hnpos_real).mp havg
    nlinarith
  have hlt_nat : 5 * putnam_2004_a1_successes attempts n < 4 * n := by
    exact_mod_cast hlt
  unfold putnam_2004_a1_score
  omega

private lemma putnam_2004_a1_score_pos_of_avg_gt
    (attempts : ℕ → Fin 2) (n : ℕ) (hn : 1 ≤ n)
    (havg : 0.8 < ((putnam_2004_a1_successes attempts n : ℝ) / n)) :
    0 < putnam_2004_a1_score attempts n := by
  have hnpos_nat : 0 < n := by omega
  have hnpos_real : (0 : ℝ) < n := by exact_mod_cast hnpos_nat
  have hlt : 4 * (n : ℝ) < (5 : ℝ) * (putnam_2004_a1_successes attempts n : ℝ) := by
    norm_num at havg ⊢
    have hmul := (lt_div_iff₀ hnpos_real).mp havg
    nlinarith
  have hlt_nat : 4 * n < 5 * putnam_2004_a1_successes attempts n := by
    exact_mod_cast hlt
  unfold putnam_2004_a1_score
  omega

private lemma putnam_2004_a1_avg_eq_of_score_eq_zero
    (attempts : ℕ → Fin 2) (n : ℕ) (hn : 1 ≤ n)
    (hscore : putnam_2004_a1_score attempts n = 0) :
    ((putnam_2004_a1_successes attempts n : ℝ) / n) = 0.8 := by
  have hnpos_nat : 0 < n := by omega
  have hnpos_real : (0 : ℝ) < n := by exact_mod_cast hnpos_nat
  have hscore_int : 5 * (putnam_2004_a1_successes attempts n : ℤ) = 4 * (n : ℤ) := by
    unfold putnam_2004_a1_score at hscore
    omega
  have hscore_real : (5 : ℝ) * (putnam_2004_a1_successes attempts n : ℝ) = 4 * (n : ℝ) := by
    exact_mod_cast hscore_int
  norm_num
  rw [div_eq_iff (ne_of_gt hnpos_real)]
  nlinarith

private lemma putnam_2004_a1_exists_score_zero_between
    (attempts : ℕ → Fin 2) {a b : ℕ} (ha : 1 ≤ a) (hab : a < b)
    (hscore_a : putnam_2004_a1_score attempts a < 0)
    (hscore_b : 0 < putnam_2004_a1_score attempts b) :
    ∃ c : ℕ, a < c ∧ c < b ∧ putnam_2004_a1_score attempts c = 0 := by
  let P : ℕ → Prop := fun n => a < n ∧ 0 ≤ putnam_2004_a1_score attempts n
  have hP_exists : ∃ n, P n := ⟨b, hab, hscore_b.le⟩
  let c := Nat.find hP_exists
  have hc_spec : P c := Nat.find_spec hP_exists
  have hac : a < c := hc_spec.1
  have hscore_c_nonneg : 0 ≤ putnam_2004_a1_score attempts c := hc_spec.2
  have hc_le_b : c ≤ b := Nat.find_min' hP_exists (m := b) ⟨hab, hscore_b.le⟩
  have prev_score_neg :
      ∀ p, a ≤ p → p < c → putnam_2004_a1_score attempts p < 0 := by
    intro p hap_le hp_lt_c
    by_cases hap : a < p
    · have hnotPp : ¬ P p := Nat.find_min hP_exists hp_lt_c
      have hnot_nonneg : ¬ 0 ≤ putnam_2004_a1_score attempts p := by
        intro hp_nonneg
        exact hnotPp ⟨hap, hp_nonneg⟩
      omega
    · have hp_eq_a : p = a := by
        omega
      simpa [hp_eq_a] using hscore_a
  have hc_lt_b : c < b := by
    by_contra hnot
    have hcb : c = b := by omega
    let p := b - 1
    have hp_succ : p + 1 = b := by
      omega
    have hp_score_neg : putnam_2004_a1_score attempts p < 0 := by
      exact prev_score_neg p (by omega) (by omega)
    have hstep := putnam_2004_a1_score_succ_le attempts p
    rw [hp_succ] at hstep
    omega
  have hc_score_zero : putnam_2004_a1_score attempts c = 0 := by
    let p := c - 1
    have hp_succ : p + 1 = c := by
      omega
    have hp_score_neg : putnam_2004_a1_score attempts p < 0 := by
      exact prev_score_neg p (by omega) (by omega)
    have hstep := putnam_2004_a1_score_succ_le attempts p
    rw [hp_succ] at hstep
    omega
  exact ⟨c, hac, hc_lt_b, hc_score_zero⟩

abbrev putnam_2004_a1_solution : Prop := True
-- True
/--
Basketball star Shanille O'Keal's team statistician keeps track of the number, $S(N)$, of successful free throws she has made in her first $N$ attempts of the season. Early in the season, $S(N)$ was less than $80\%$ of $N$, but by the end of the season, $S(N)$ was more than $80\%$ of $N$. Was there necessarily a moment in between when $S(N)$ was exactly $80\%$ of $N$?
-/
theorem putnam_2004_a1
  (S : (ℕ → Fin 2) → ℕ → ℝ)
  (hS : ∀ attempts, ∀ N ≥ 1, S attempts N = (∑ i : Fin N, (attempts i).1) / N) :
  (∀ attempts a b,
    (1 ≤ a ∧ a < b ∧ S attempts a < 0.8 ∧ S attempts b > 0.8) →
      (∃ c : ℕ, a < c ∧ c < b ∧ S attempts c = 0.8))
  ↔ putnam_2004_a1_solution :=
by
  unfold putnam_2004_a1_solution
  constructor
  · intro _
    trivial
  · intro _ attempts a b hcross
    rcases hcross with ⟨ha, hab, hSa_lt, hSb_gt⟩
    have hb : 1 ≤ b := by omega
    have hSa_formula :
        S attempts a = (putnam_2004_a1_successes attempts a : ℝ) / a := by
      simpa [putnam_2004_a1_successes] using hS attempts a ha
    have hSb_formula :
        S attempts b = (putnam_2004_a1_successes attempts b : ℝ) / b := by
      simpa [putnam_2004_a1_successes] using hS attempts b hb
    have havg_a : ((putnam_2004_a1_successes attempts a : ℝ) / a) < 0.8 := by
      simpa [hSa_formula] using hSa_lt
    have havg_b : 0.8 < ((putnam_2004_a1_successes attempts b : ℝ) / b) := by
      simpa [hSb_formula] using hSb_gt
    have hscore_a := putnam_2004_a1_score_neg_of_avg_lt attempts a ha havg_a
    have hscore_b := putnam_2004_a1_score_pos_of_avg_gt attempts b hb havg_b
    rcases putnam_2004_a1_exists_score_zero_between attempts ha hab hscore_a hscore_b with
      ⟨c, hac, hcb, hscore_c⟩
    refine ⟨c, hac, hcb, ?_⟩
    have hc : 1 ≤ c := by omega
    have hSc_formula :
        S attempts c = (putnam_2004_a1_successes attempts c : ℝ) / c := by
      simpa [putnam_2004_a1_successes] using hS attempts c hc
    have havg_c := putnam_2004_a1_avg_eq_of_score_eq_zero attempts c hc hscore_c
    simpa [hSc_formula] using havg_c
