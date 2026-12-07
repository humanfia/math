import Mathlib

open Topology Filter Polynomial

/--
Let $\{a_n\}$ be a sequence of real numbers satisfying the inequalities $0 \leq a_k \leq 100a_n$ for $n \leq k \leq 2n$ and $n=1,2,\dots$, and such that the series $\sum_{n=0}^\infty a_n$ converges. Prove that $\lim_{n \to \infty}na_n=0$.
-/
theorem putnam_1963_b5
(a : ℤ → ℝ)
(haineq : ∀ n ≥ 1, ∀ k : ℤ, (n ≤ k ∧ k ≤ 2 * n) → (0 ≤ a k ∧ a k ≤ 100 * a n))
(haseries : ∃ S : ℝ, Tendsto (fun N : ℕ => ∑ n : Fin N, a n) atTop (𝓝 S))
: Tendsto (fun n : ℤ => n * a n) atTop (𝓝 0) :=
by
  classical
  let p : ℕ → ℝ := fun N => ∑ n ∈ Finset.range N, a (n : ℤ)
  obtain ⟨S, hS⟩ := haseries
  have hp : Tendsto p atTop (𝓝 S) := by
    simpa [p, Finset.sum_range] using hS
  have ha_nonneg_of_pos : ∀ {n : ℕ}, 1 ≤ n → 0 ≤ a (n : ℤ) := by
    intro n hn
    have hn_int : (1 : ℤ) ≤ (n : ℤ) := by exact_mod_cast hn
    have hnn : (n : ℤ) ≤ 2 * (n : ℤ) := by nlinarith
    exact (haineq (n : ℤ) hn_int (n : ℤ) ⟨le_rfl, hnn⟩).1
  have hhalf : Tendsto (fun n : ℕ => (n + 1) / 2) atTop atTop := by
    have hdiv : Tendsto (fun n : ℕ => n / 2) atTop atTop :=
      le_of_eq (Filter.map_div_atTop_eq_nat 2 (by norm_num))
    exact hdiv.comp (Filter.tendsto_add_atTop_nat 1)
  have htail :
      Tendsto
        (fun n : ℕ => ∑ k ∈ Finset.Ico ((n + 1) / 2) (n + 1), a (k : ℤ))
        atTop (𝓝 0) := by
    have htop :
        Tendsto (fun n : ℕ => p (n + 1)) atTop (𝓝 S) :=
      hp.comp (Filter.tendsto_add_atTop_nat 1)
    have hbot :
        Tendsto (fun n : ℕ => p ((n + 1) / 2)) atTop (𝓝 S) :=
      hp.comp hhalf
    have hdiff :
        Tendsto (fun n : ℕ => p (n + 1) - p ((n + 1) / 2)) atTop (𝓝 0) := by
      simpa using htop.sub hbot
    refine Filter.Tendsto.congr' ?_ hdiff
    exact Eventually.of_forall fun n => by
      have hle : (n + 1) / 2 ≤ n + 1 := Nat.div_le_self _ _
      simp [p, Finset.sum_Ico_eq_sub _ hle]
  have hnat_limit : Tendsto (fun n : ℕ => (n : ℝ) * a (n : ℤ)) atTop (𝓝 0) := by
    have htail_scaled :
        Tendsto
          (fun n : ℕ => 200 * ∑ k ∈ Finset.Ico ((n + 1) / 2) (n + 1), a (k : ℤ))
          atTop (𝓝 0) := by
      simpa using Filter.Tendsto.const_mul (200 : ℝ) htail
    refine squeeze_zero' ?_ ?_ htail_scaled
    · refine (Filter.eventually_ge_atTop (1 : ℕ)).mono ?_
      intro n hn
      exact mul_nonneg (by positivity) (ha_nonneg_of_pos hn)
    · refine (Filter.eventually_ge_atTop (1 : ℕ)).mono ?_
      intro n hn
      let s : Finset ℕ := Finset.Ico ((n + 1) / 2) (n + 1)
      have han : 0 ≤ a (n : ℤ) := ha_nonneg_of_pos hn
      have hterm : ∀ k ∈ s, a (n : ℤ) / 100 ≤ a (k : ℤ) := by
        intro k hk
        have hk_ge : (n + 1) / 2 ≤ k := (Finset.mem_Ico.mp hk).1
        have hk_lt : k < n + 1 := (Finset.mem_Ico.mp hk).2
        have hk_le_n : k ≤ n := Nat.lt_succ_iff.mp hk_lt
        have hn_le_two_k : n ≤ 2 * k := by omega
        have hk_pos : 1 ≤ k := by omega
        have hk_pos_int : (1 : ℤ) ≤ (k : ℤ) := by exact_mod_cast hk_pos
        have hk_le_n_int : (k : ℤ) ≤ (n : ℤ) := by exact_mod_cast hk_le_n
        have hn_le_two_k_int : (n : ℤ) ≤ 2 * (k : ℤ) := by exact_mod_cast hn_le_two_k
        have hnk := (haineq (k : ℤ) hk_pos_int (n : ℤ)
          ⟨hk_le_n_int, hn_le_two_k_int⟩).2
        nlinarith
      have hsum_lower :
          (s.card : ℝ) * (a (n : ℤ) / 100) ≤
            ∑ k ∈ s, a (k : ℤ) := by
        have hsum := Finset.sum_le_sum hterm
        simpa [s, Finset.sum_const, nsmul_eq_mul] using hsum
      have hcard_nat : n ≤ 2 * s.card := by
        simp [s, Nat.card_Ico]
        omega
      have hcard_real : (n : ℝ) ≤ 2 * (s.card : ℝ) := by
        exact_mod_cast hcard_nat
      have hmul :
          (n : ℝ) * a (n : ℤ) ≤
            (2 * (s.card : ℝ)) * a (n : ℤ) :=
        mul_le_mul_of_nonneg_right hcard_real han
      have hscaled :
          (2 * (s.card : ℝ)) * a (n : ℤ) ≤
            200 * ∑ k ∈ s, a (k : ℤ) := by
        have hscaled' :
            200 * ((s.card : ℝ) * (a (n : ℤ) / 100)) ≤
              200 * ∑ k ∈ s, a (k : ℤ) :=
          mul_le_mul_of_nonneg_left hsum_lower (by norm_num)
        nlinarith
      exact hmul.trans hscaled
  have hcomp :
      Tendsto (fun n : ℤ => ((Int.toNat n : ℕ) : ℝ) * a ((Int.toNat n : ℕ) : ℤ))
        atTop (𝓝 0) := by
    have htoNat : Tendsto (fun n : ℤ => Int.toNat n) atTop atTop := by
      rw [Filter.tendsto_atTop_atTop]
      intro N
      refine ⟨(N : ℤ), ?_⟩
      intro n hn
      have hn_nonneg : (0 : ℤ) ≤ n := by
        exact le_trans (by exact_mod_cast Nat.zero_le N) hn
      have hN_int : (N : ℤ) ≤ (Int.toNat n : ℤ) := by
        simpa [Int.toNat_of_nonneg hn_nonneg] using hn
      exact_mod_cast hN_int
    exact hnat_limit.comp htoNat
  refine Filter.Tendsto.congr' ?_ hcomp
  refine (Filter.eventually_ge_atTop (0 : ℤ)).mono ?_
  intro n hn
  have hnat_int : ((Int.toNat n : ℤ) = n) := Int.toNat_of_nonneg hn
  have hnat_real : (((Int.toNat n : ℕ) : ℝ) = (n : ℝ)) := by
    exact_mod_cast hnat_int
  change (((Int.toNat n : ℕ) : ℝ) * a ((Int.toNat n : ℕ) : ℤ) = (n : ℝ) * a n)
  rw [hnat_real, hnat_int]
