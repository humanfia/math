import Mathlib

open Topology MvPolynomial Filter Set

namespace Putnam2009B1

private def factProd (L : List ℕ) : ℚ :=
  ((L.map Nat.factorial).prod : ℚ)

private def Good (q : ℚ) : Prop :=
  ∃ A B : List ℕ,
    (∀ p ∈ A, Nat.Prime p) ∧
    (∀ p ∈ B, Nat.Prime p) ∧
    q = factProd A / factProd B

private lemma factProd_ne_zero (L : List ℕ) : factProd L ≠ 0 := by
  simp [factProd, Nat.factorial_ne_zero]

private lemma factProd_append (A B : List ℕ) :
    factProd (A ++ B) = factProd A * factProd B := by
  simp [factProd, List.map_append, List.prod_append, Nat.cast_mul]

private lemma primes_append {A B : List ℕ}
    (hA : ∀ p ∈ A, Nat.Prime p) (hB : ∀ p ∈ B, Nat.Prime p) :
    ∀ p ∈ A ++ B, Nat.Prime p := by
  intro p hp
  rcases List.mem_append.mp hp with hp | hp
  · exact hA p hp
  · exact hB p hp

private lemma good_one : Good (1 : ℚ) := by
  refine ⟨[], [], ?_, ?_, ?_⟩ <;> simp [factProd]

private lemma good_mul {x y : ℚ} (hx : Good x) (hy : Good y) : Good (x * y) := by
  rcases hx with ⟨A, B, hA, hB, hxeq⟩
  rcases hy with ⟨C, D, hC, hD, hyeq⟩
  refine ⟨A ++ C, B ++ D, ?_, ?_, ?_⟩
  · exact primes_append hA hC
  · exact primes_append hB hD
  · rw [hxeq, hyeq]
    simp only [factProd_append]
    field_simp [factProd_ne_zero]

private lemma good_div {x y : ℚ} (hx : Good x) (hy : Good y) : Good (x / y) := by
  rcases hx with ⟨A, B, hA, hB, hxeq⟩
  rcases hy with ⟨C, D, hC, hD, hyeq⟩
  refine ⟨A ++ D, B ++ C, ?_, ?_, ?_⟩
  · exact primes_append hA hD
  · exact primes_append hB hC
  · rw [hxeq, hyeq]
    simp only [factProd_append]
    field_simp [factProd_ne_zero]

private lemma good_prime_factorial {p : ℕ} (hp : Nat.Prime p) :
    Good ((Nat.factorial p : ℕ) : ℚ) := by
  refine ⟨[p], [], ?_, ?_, ?_⟩
  · intro q hq
    rw [List.mem_singleton] at hq
    simpa [hq] using hp
  · intro q hq
    simp at hq
  · simp [factProd]

private lemma good_prod_range_add_one (n : ℕ)
    (h : ∀ i, i < n → Good (((i + 1 : ℕ) : ℚ))) :
    Good (((∏ i ∈ Finset.range n, (i + 1)) : ℕ) : ℚ) := by
  induction n with
  | zero =>
      simpa using good_one
  | succ n ih =>
      have hprev : Good (((∏ i ∈ Finset.range n, (i + 1)) : ℕ) : ℚ) := by
        exact ih (fun i hi => h i (Nat.lt_trans hi (Nat.lt_succ_self n)))
      have hlast : Good (((n + 1 : ℕ) : ℚ)) := h n (Nat.lt_succ_self n)
      simpa [Finset.prod_range_succ, Nat.cast_mul] using good_mul hprev hlast

private lemma good_nat : ∀ n : ℕ, 0 < n → Good ((n : ℕ) : ℚ) := by
  intro n
  refine Nat.strong_induction_on n ?_
  intro n ih hnpos
  by_cases h1 : n = 1
  · subst n
    simpa using good_one
  · obtain ⟨p, hpprime, hpdvd⟩ := Nat.exists_prime_and_dvd h1
    have hp_le_n : p ≤ n := Nat.le_of_dvd hnpos hpdvd
    have hquot_pos : 0 < n / p := Nat.div_pos hp_le_n hpprime.pos
    have hquot_lt : n / p < n := Nat.div_lt_self hnpos hpprime.one_lt
    have hgood_quot : Good (((n / p : ℕ) : ℚ)) := ih (n / p) hquot_lt hquot_pos
    have hgood_fact : Good (((Nat.factorial (p - 1) : ℕ) : ℚ)) := by
      have hprod : Good (((∏ i ∈ Finset.range (p - 1), (i + 1)) : ℕ) : ℚ) := by
        apply good_prod_range_add_one
        intro i hi
        have hi_lt_p : i + 1 < p := by omega
        have hi_lt_n : i + 1 < n := lt_of_lt_of_le hi_lt_p hp_le_n
        exact ih (i + 1) hi_lt_n (Nat.succ_pos i)
      simpa [Finset.prod_range_add_one_eq_factorial] using hprod
    have hgood_pfact : Good (((Nat.factorial p : ℕ) : ℚ)) := good_prime_factorial hpprime
    have hgood_p_div :
        Good (((Nat.factorial p : ℕ) : ℚ) / ((Nat.factorial (p - 1) : ℕ) : ℚ)) :=
      good_div hgood_pfact hgood_fact
    have hfact_ratio :
        (((Nat.factorial p : ℕ) : ℚ) / ((Nat.factorial (p - 1) : ℕ) : ℚ)) = (p : ℚ) := by
      rw [show p = (p - 1) + 1 by exact (Nat.succ_pred_eq_of_pos hpprime.pos).symm,
        Nat.factorial_succ]
      norm_num [Nat.cast_mul]
      field_simp [Nat.factorial_ne_zero]
    have hgood_p : Good ((p : ℕ) : ℚ) := by
      simpa [hfact_ratio] using hgood_p_div
    have hmul := good_mul hgood_p hgood_quot
    have hmul_nat : p * (n / p) = n := Nat.mul_div_cancel' hpdvd
    simpa [← Nat.cast_mul, hmul_nat] using hmul

private lemma good_of_pos_rat {q : ℚ} (hq : q > 0) : Good q := by
  have hnum_pos_int : 0 < q.num := Rat.num_pos.mpr hq
  have hnum_pos_nat : 0 < q.num.natAbs := Int.natAbs_pos.mpr (ne_of_gt hnum_pos_int)
  have hgood_num : Good ((q.num.natAbs : ℕ) : ℚ) := good_nat q.num.natAbs hnum_pos_nat
  have hgood_den : Good ((q.den : ℕ) : ℚ) := good_nat q.den (Rat.den_pos q)
  have hdiv := good_div hgood_num hgood_den
  have hnum_abs_int : (q.num.natAbs : ℤ) = q.num :=
    Int.natAbs_of_nonneg (le_of_lt hnum_pos_int)
  have hcastnum : ((q.num.natAbs : ℕ) : ℚ) = (q.num : ℚ) := by
    rw [← Int.cast_natCast, hnum_abs_int]
  have hqeq : ((q.num.natAbs : ℕ) : ℚ) / ((q.den : ℕ) : ℚ) = q := by
    calc
      ((q.num.natAbs : ℕ) : ℚ) / ((q.den : ℕ) : ℚ) =
          (q.num : ℚ) / ((q.den : ℕ) : ℚ) := by rw [hcastnum]
      _ = q := Rat.num_div_den q
  rw [hqeq] at hdiv
  exact hdiv

private lemma good_to_exists {q : ℚ} (hq : Good q) :
    ∃ (k m : ℕ) (a : Fin k → ℕ) (b : Fin m → ℕ),
      (∀ i : Fin k, Nat.Prime (a i)) ∧ (∀ j : Fin m, Nat.Prime (b j)) ∧
      q = (∏ i : Fin k, Nat.factorial (a i))/(∏ j : Fin m, Nat.factorial (b j)) := by
  rcases hq with ⟨A, B, hA, hB, hqeq⟩
  refine ⟨A.length, B.length, (fun i => A[i.1]), (fun j => B[j.1]), ?_, ?_, ?_⟩
  · intro i
    exact hA A[i.1] (List.getElem_mem i.2)
  · intro j
    exact hB B[j.1] (List.getElem_mem j.2)
  · rw [hqeq]
    simp [factProd, Fin.prod_univ_fun_getElem]

end Putnam2009B1

/--
Show that every positive rational number can be written as a quotient of products of factorails of (not necessarily distinct) primes. For example, 10/9 = (2! * 5!)/(3! * 3! * 3!).
-/
theorem putnam_2009_b1
(isquotprodprimefact : ℚ → Prop)
(hisquotprodprimefact : ∀ q, isquotprodprimefact q ↔
  (∃ (k m : ℕ) (a : Fin k → ℕ) (b : Fin m → ℕ),
    (∀ i : Fin k, Nat.Prime (a i)) ∧ (∀ j : Fin m, Nat.Prime (b j))
    ∧ (q = (∏ i : Fin k, Nat.factorial (a i))/(∏ j : Fin m, Nat.factorial (b j)))))
: ∀ q : ℚ, q > 0 → isquotprodprimefact q :=
by
  intro q hq
  rw [hisquotprodprimefact]
  exact Putnam2009B1.good_to_exists (Putnam2009B1.good_of_pos_rat hq)
