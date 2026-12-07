import Mathlib

open Topology Filter Set Matrix

abbrev putnam_2019_b5_solution : ℕ × ℕ := ⟨2019, 1010⟩
-- ⟨2019, 1010⟩

private lemma putnam_2019_b5_odd_fwdDiff
    (F : ℕ → ℤ)
    (hF : ∀ x, x ≥ 1 → F (x + 2) = F (x + 1) + F x) :
    ∀ r n : ℕ,
      ((fwdDiff (1 : ℕ))^[r] (fun n : ℕ => ((F (2 * n + 1) : ℤ) : ℝ))) n =
        ((F (2 * n + r + 1) : ℤ) : ℝ) := by
  intro r
  induction r with
  | zero =>
      intro n
      simp
  | succ r ih =>
      intro n
      rw [Function.iterate_succ_apply', fwdDiff, ih (n + 1), ih n]
      let m : ℕ := 2 * n + r + 1
      have hrec_int : F (m + 2) = F (m + 1) + F m := hF m (by dsimp [m]; omega)
      have hrec_real : ((F (m + 2) : ℤ) : ℝ) =
          ((F (m + 1) : ℤ) : ℝ) + ((F m : ℤ) : ℝ) := by
        exact_mod_cast hrec_int
      have hleft : 2 * (n + 1) + r + 1 = m + 2 := by dsimp [m]; omega
      have hright : 2 * n + (r + 1) + 1 = m + 1 := by dsimp [m]; omega
      rw [hleft, hright, hrec_real]
      ring

private lemma putnam_2019_b5_F_eq_fib
    (F : ℕ → ℤ)
    (hF : ∀ x, x ≥ 1 → F (x + 2) = F (x + 1) + F x)
    (F12 : F 1 = 1 ∧ F 2 = 1) :
    ∀ n : ℕ, 1 ≤ n → F n = (Nat.fib n : ℤ) := by
  intro n hn
  induction n using Nat.strong_induction_on with
  | h n ih =>
      by_cases h1 : n = 1
      · subst n
        simpa using F12.1
      · by_cases h2 : n = 2
        · subst n
          simpa using F12.2
        · have hn3 : 3 ≤ n := by omega
          let m : ℕ := n - 2
          have hm1 : 1 ≤ m := by dsimp [m]; omega
          have hm_lt : m < n := by dsimp [m]; omega
          have hm1_lt : m + 1 < n := by dsimp [m]; omega
          have hn_m : n = m + 2 := by dsimp [m]; omega
          calc
            F n = F (m + 2) := by rw [hn_m]
            _ = F (m + 1) + F m := hF m hm1
            _ = (Nat.fib (m + 1) : ℤ) + (Nat.fib m : ℤ) := by
              rw [ih (m + 1) hm1_lt (by omega), ih m hm_lt hm1]
            _ = (Nat.fib (m + 2) : ℤ) := by
              rw [add_comm]
              exact_mod_cast (Nat.fib_add_two (n := m)).symm
            _ = (Nat.fib n : ℤ) := by rw [hn_m]

private lemma putnam_2019_b5_fib_eq_of_ge_two {m n : ℕ}
    (hm : 2 ≤ m) (hn : 2 ≤ n) (h : Nat.fib m = Nat.fib n) : m = n := by
  exact (Nat.fib_strictMonoOn.eq_iff_eq (by simpa [Set.mem_Ici] using hm)
    (by simpa [Set.mem_Ici] using hn)).mp h

private lemma putnam_2019_b5_no_fib_between {a k : ℕ} (_ha : 2 ≤ a)
    (hlo : Nat.fib a < Nat.fib k) (hhi : Nat.fib k < Nat.fib (a + 1)) : False := by
  by_cases hk : k ≤ a
  · have hmono := Nat.fib_mono hk
    omega
  · have hk' : a + 1 ≤ k := by omega
    have hmono := Nat.fib_mono hk'
    omega

private lemma putnam_2019_b5_fib_diff_unique {j k : ℕ}
    (hj : 1 ≤ j) (hk : 1 ≤ k)
    (h : (Nat.fib j : ℤ) - (Nat.fib k : ℤ) =
      (Nat.fib 2019 : ℤ) - (Nat.fib 1010 : ℤ)) :
    j = 2019 ∧ k = 1010 := by
  have hf1010_2017 : (Nat.fib 1010 : ℤ) < (Nat.fib 2017 : ℤ) := by
    exact_mod_cast ((Nat.fib_lt_fib (by norm_num : 2 ≤ 1010)).2 (by norm_num : 1010 < 2017))
  have hf1010_2019 : (Nat.fib 1010 : ℤ) < (Nat.fib 2019 : ℤ) := by
    exact_mod_cast ((Nat.fib_lt_fib (by norm_num : 2 ≤ 1010)).2 (by norm_num : 1010 < 2019))
  have hf1010_pos : (0 : ℤ) < (Nat.fib 1010 : ℤ) := by
    exact_mod_cast ((Nat.fib_pos).2 (by norm_num : 0 < 1010))
  have hCpos : (0 : ℤ) < (Nat.fib 2019 : ℤ) - (Nat.fib 1010 : ℤ) := by
    linarith
  have hf2019 : (Nat.fib 2019 : ℤ) = (Nat.fib 2017 : ℤ) + (Nat.fib 2018 : ℤ) := by
    have hnat : Nat.fib 2019 = Nat.fib 2017 + Nat.fib 2018 := by
      simpa only [show 2017 + 2 = 2019 by norm_num,
        show 2017 + 1 = 2018 by norm_num] using (Nat.fib_add_two (n := 2017))
    exact_mod_cast hnat
  have hC_gt_2018 :
      (Nat.fib 2018 : ℤ) < (Nat.fib 2019 : ℤ) - (Nat.fib 1010 : ℤ) := by
    linarith
  have hj_ge : 2019 ≤ j := by
    by_contra hnot
    have hj_le : j ≤ 2018 := by omega
    have hfj_le : (Nat.fib j : ℤ) ≤ (Nat.fib 2018 : ℤ) := by
      exact_mod_cast (Nat.fib_mono hj_le)
    have hfk_ge : (1 : ℤ) ≤ (Nat.fib k : ℤ) := by
      have hpos : 0 < Nat.fib k := (Nat.fib_pos).2 (by omega)
      exact_mod_cast (by omega : 1 ≤ Nat.fib k)
    linarith
  have hcases : j = 2019 ∨ j = 2020 ∨ 2021 ≤ j := by omega
  rcases hcases with rfl | rfl | hj_large
  · have hkfib_int : (Nat.fib k : ℤ) = (Nat.fib 1010 : ℤ) := by
      linarith
    have hkfib_nat : Nat.fib k = Nat.fib 1010 := by
      exact_mod_cast hkfib_int
    have hk_ge_two : 2 ≤ k := by
      by_contra hnot
      have hk_one : k = 1 := by omega
      subst k
      norm_num at hkfib_nat
    exact ⟨rfl, putnam_2019_b5_fib_eq_of_ge_two hk_ge_two (by norm_num) hkfib_nat⟩
  · have hf2020 : (Nat.fib 2020 : ℤ) = (Nat.fib 2018 : ℤ) + (Nat.fib 2019 : ℤ) := by
      have hnat : Nat.fib 2020 = Nat.fib 2018 + Nat.fib 2019 := by
        simpa only [show 2018 + 2 = 2020 by norm_num,
          show 2018 + 1 = 2019 by norm_num] using (Nat.fib_add_two (n := 2018))
      exact_mod_cast hnat
    have hkfib_eq : (Nat.fib k : ℤ) = (Nat.fib 2018 : ℤ) + (Nat.fib 1010 : ℤ) := by
      linarith
    have hk_gt_2018 : Nat.fib 2018 < Nat.fib k := by
      have hpos : (0 : ℤ) < (Nat.fib 1010 : ℤ) := by
        exact_mod_cast ((Nat.fib_pos).2 (by norm_num : 0 < 1010))
      exact_mod_cast (by linarith : (Nat.fib 2018 : ℤ) < (Nat.fib k : ℤ))
    have hk_lt_2019 : Nat.fib k < Nat.fib 2019 := by
      exact_mod_cast (by linarith : (Nat.fib k : ℤ) < (Nat.fib 2019 : ℤ))
    exact (putnam_2019_b5_no_fib_between (a := 2018) (k := k) (by norm_num)
      hk_gt_2018 hk_lt_2019).elim
  · have hrecj : (Nat.fib j : ℤ) = (Nat.fib (j - 2) : ℤ) + (Nat.fib (j - 1) : ℤ) := by
      have hnat : Nat.fib j = Nat.fib (j - 2) + Nat.fib (j - 1) := by
        calc
          Nat.fib j = Nat.fib ((j - 2) + 2) := by congr 1; omega
          _ = Nat.fib (j - 2) + Nat.fib ((j - 2) + 1) := Nat.fib_add_two
          _ = Nat.fib (j - 2) + Nat.fib (j - 1) := by
            rw [show (j - 2) + 1 = j - 1 by omega]
      exact_mod_cast hnat
    have hC_lt_jsub2 :
        (Nat.fib 2019 : ℤ) - (Nat.fib 1010 : ℤ) < (Nat.fib (j - 2) : ℤ) := by
      have hle_nat : Nat.fib 2019 ≤ Nat.fib (j - 2) := Nat.fib_mono (by omega)
      have hle : (Nat.fib 2019 : ℤ) ≤ (Nat.fib (j - 2) : ℤ) := by exact_mod_cast hle_nat
      linarith
    have hk_gt : Nat.fib (j - 1) < Nat.fib k := by
      exact_mod_cast (by linarith : (Nat.fib (j - 1) : ℤ) < (Nat.fib k : ℤ))
    have hk_lt : Nat.fib k < Nat.fib j := by
      exact_mod_cast (by linarith : (Nat.fib k : ℤ) < (Nat.fib j : ℤ))
    have hjm1_two : 2 ≤ j - 1 := by omega
    have hj_eq : j = (j - 1) + 1 := by omega
    rw [hj_eq] at hk_lt
    exact (putnam_2019_b5_no_fib_between (a := j - 1) (k := k) hjm1_two hk_gt hk_lt).elim

/--
Let $F_m$ be the $m$th Fibonacci number, defined by $F_1 = F_2 = 1$ and $F_m = F_{m-1} + F_{m-2}$ for all $m \geq 3$. Let $p(x)$ be the polynomial of degree $1008$ such that $p(2n + 1) = F_{2n+1}$ for $n = 0,1,2,\ldots,1008$. Find integers $j$ and $k$ such that $p(2019) = F_j - F_k$.
-/
theorem putnam_2019_b5
(F : ℕ → ℤ)
(P : Polynomial ℝ)
(hF : ∀ x, x ≥ 1 → F (x + 2) = F (x + 1) + F x)
(F12 : F 1 = 1 ∧ F 2 = 1)
(Pdeg: Polynomial.degree P = 1008)
(hp: ∀ n : ℕ, (n ≤ 1008) → P.eval (2 * n + 1 : ℝ) = F (2 * n + 1))
: ∀ j k : ℕ, (P.eval 2019 = F j - F k ∧ 1 ≤ j ∧ 1 ≤ k) ↔ ⟨j, k⟩ = putnam_2019_b5_solution  :=
by
  let Q : Polynomial ℝ := P.comp (Polynomial.C (2 : ℝ) * Polynomial.X + Polynomial.C (1 : ℝ))
  have hPnat : P.natDegree = 1008 := by
    exact Polynomial.natDegree_eq_of_degree_eq_some Pdeg
  have hlin : (Polynomial.C (2 : ℝ) * Polynomial.X + Polynomial.C (1 : ℝ)).natDegree = 1 := by
    exact Polynomial.natDegree_linear (by norm_num : (2 : ℝ) ≠ 0)
  have hQdeg : Q.natDegree < 1009 := by
    have hle : Q.natDegree ≤ P.natDegree *
        (Polynomial.C (2 : ℝ) * Polynomial.X + Polynomial.C (1 : ℝ)).natDegree := by
      simpa [Q] using (Polynomial.natDegree_comp_le
        (p := P) (q := Polynomial.C (2 : ℝ) * Polynomial.X + Polynomial.C (1 : ℝ)))
    rw [hPnat, hlin] at hle
    omega
  have hQ_at (n : ℕ) (hn : n ≤ 1008) :
      Q.eval (n : ℝ) = ((F (2 * n + 1) : ℤ) : ℝ) := by
    have hqeval : Q.eval (n : ℝ) = P.eval ((2 : ℝ) * (n : ℝ) + 1) := by
      simp [Q, Polynomial.eval_comp]
    rw [hqeval]
    simpa [Nat.cast_add, Nat.cast_mul] using hp n hn
  have hQ1009 : Q.eval (1009 : ℝ) = P.eval 2019 := by
    norm_num [Q, Polynomial.eval_comp]
  have hQsum :
      ∑ k ∈ Finset.range (1009 + 1),
        (((-1 : ℤ) ^ (1009 - k) * (Nat.choose 1009 k : ℤ)) •
          Q.eval ((0 : ℝ) + k • (1 : ℝ))) = 0 := by
    have hzero := congr_fun (Polynomial.fwdDiff_iter_eq_zero_of_degree_lt
      (P := Q) hQdeg) (0 : ℝ)
    rw [fwdDiff_iter_eq_sum_shift] at hzero
    exact hzero
  have hFsum :
      ∑ k ∈ Finset.range (1009 + 1),
        (((-1 : ℤ) ^ (1009 - k) * (Nat.choose 1009 k : ℤ)) •
          (((F (2 * ((0 : ℕ) + k • (1 : ℕ)) + 1) : ℤ) : ℝ))) =
        ((F 1010 : ℤ) : ℝ) := by
    have hformula := fwdDiff_iter_eq_sum_shift (1 : ℕ)
      (fun n : ℕ => ((F (2 * n + 1) : ℤ) : ℝ)) 1009 0
    have hcalc := putnam_2019_b5_odd_fwdDiff F hF 1009 0
    rw [hformula] at hcalc
    simpa using hcalc
  have hprefix :
      (∑ k ∈ Finset.range 1009,
        (((-1 : ℤ) ^ (1009 - k) * (Nat.choose 1009 k : ℤ)) •
          Q.eval ((k : ℕ) : ℝ))) =
      ∑ k ∈ Finset.range 1009,
        (((-1 : ℤ) ^ (1009 - k) * (Nat.choose 1009 k : ℤ)) •
          (((F (2 * k + 1) : ℤ) : ℝ))) := by
    refine Finset.sum_congr rfl ?_
    intro k hk
    have hk_le : k ≤ 1008 := by
      have hk_lt : k < 1009 := Finset.mem_range.mp hk
      omega
    rw [hQ_at k hk_le]
  have hQsplit :
      (Finset.sum (Finset.range 1009) fun k =>
        (((-1 : ℤ) ^ (1009 - k) * (Nat.choose 1009 k : ℤ)) •
          Q.eval ((k : ℕ) : ℝ))) + P.eval 2019 = 0 := by
    rw [Finset.sum_range_succ] at hQsum
    simpa [hQ1009] using hQsum
  have hFsplit :
      (Finset.sum (Finset.range 1009) fun k =>
        (((-1 : ℤ) ^ (1009 - k) * (Nat.choose 1009 k : ℤ)) •
          (((F (2 * k + 1) : ℤ) : ℝ)))) + ((F 2019 : ℤ) : ℝ) =
        ((F 1010 : ℤ) : ℝ) := by
    rw [Finset.sum_range_succ] at hFsum
    simpa using hFsum
  have hPval : P.eval 2019 = ((F 2019 : ℤ) : ℝ) - ((F 1010 : ℤ) : ℝ) := by
    linarith
  have hFfib := putnam_2019_b5_F_eq_fib F hF F12
  intro j k
  constructor
  · rintro ⟨hjk, hj, hk⟩
    have hdiff_real : ((F j - F k : ℤ) : ℝ) =
        ((F 2019 - F 1010 : ℤ) : ℝ) := by
      rw [Int.cast_sub, Int.cast_sub]
      rw [← hjk, hPval]
    have hdiff_int : F j - F k = F 2019 - F 1010 := by
      exact_mod_cast hdiff_real
    have hnatfib :
        (Nat.fib j : ℤ) - (Nat.fib k : ℤ) =
          (Nat.fib 2019 : ℤ) - (Nat.fib 1010 : ℤ) := by
      rw [← hFfib j hj, ← hFfib k hk, ← hFfib 2019 (by norm_num),
        ← hFfib 1010 (by norm_num)]
      exact hdiff_int
    rcases putnam_2019_b5_fib_diff_unique hj hk hnatfib with ⟨rfl, rfl⟩
    rfl
  · intro hpair
    have hj : j = 2019 := by
      simpa [putnam_2019_b5_solution] using congrArg Prod.fst hpair
    have hk : k = 1010 := by
      simpa [putnam_2019_b5_solution] using congrArg Prod.snd hpair
    subst j
    subst k
    constructor
    · rw [hPval]
    · norm_num
