import Mathlib

open Filter Topology

-- Note: uses (ℕ → ℝ) instead of (Fin n → ℝ)
abbrev putnam_1991_a3_solution : Set (Polynomial ℝ) :=
  {p : Polynomial ℝ | p.degree = 2 ∧
    (∃ r1 r2 : ℝ, r1 ≠ r2 ∧ p.eval r1 = 0 ∧ p.eval r2 = 0)}
-- {p : Polynomial ℝ | p.degree = 2 ∧ (∃ r1 r2 : ℝ, r1 ≠ r2 ∧ p.eval r1 = 0 ∧ p.eval r2 = 0)}

private lemma putnam_1991_a3_factor_two {p : Polynomial ℝ} {a b : ℝ}
    (hdeg : p.degree = 2) (hab : a ≠ b) (ha : p.eval a = 0) (hb : p.eval b = 0) :
    p = Polynomial.C p.leadingCoeff *
      ((Polynomial.X - Polynomial.C a) * (Polynomial.X - Polynomial.C b)) := by
  have ha_dvd : Polynomial.X - Polynomial.C a ∣ p := by
    rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def]
    exact ha
  have hb_dvd : Polynomial.X - Polynomial.C b ∣ p := by
    rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def]
    exact hb
  have hcop : IsCoprime (Polynomial.X - Polynomial.C a) (Polynomial.X - Polynomial.C b) := by
    exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr hab).isUnit
  have hdiv : (Polynomial.X - Polynomial.C a) * (Polynomial.X - Polynomial.C b) ∣ p :=
    hcop.mul_dvd ha_dvd hb_dvd
  have hmonic :
      (((Polynomial.X - Polynomial.C a) * (Polynomial.X - Polynomial.C b)) :
        Polynomial ℝ).Monic := by
    exact (Polynomial.monic_X_sub_C a).mul (Polynomial.monic_X_sub_C b)
  have hp_nat : p.natDegree = 2 := Polynomial.natDegree_eq_of_degree_eq_some hdeg
  have hprod_nat :
      (((Polynomial.X - Polynomial.C a) * (Polynomial.X - Polynomial.C b)) :
        Polynomial ℝ).natDegree = 2 := by
    rw [Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero a)
      (Polynomial.X_sub_C_ne_zero b), Polynomial.natDegree_X_sub_C,
      Polynomial.natDegree_X_sub_C]
  exact Polynomial.eq_leadingCoeff_mul_of_monic_of_dvd_of_natDegree_le hmonic hdiv
    (by rw [hp_nat, hprod_nat])

private lemma putnam_1991_a3_midpoint_derivative {c a b : ℝ} :
    (Polynomial.derivative
      (Polynomial.C c * ((Polynomial.X - Polynomial.C a) * (Polynomial.X - Polynomial.C b)))).eval
        ((a + b) / 2) = 0 := by
  simp [Polynomial.derivative_mul, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C,
    Polynomial.eval_X]
  ring_nf
  simp

private lemma putnam_1991_a3_quadratic_config {p : Polynomial ℝ} {n : ℕ} {a b : ℝ}
    (hn : n = p.degree) (hdeg : p.degree = 2) (hab : a < b)
    (ha : p.eval a = 0) (hb : p.eval b = 0) :
    (∃ r : ℕ → ℝ, (∀ i : Fin (n - 1), r i < r (i + 1)) ∧
    (∀ i : Fin n, p.eval (r i) = 0) ∧
    (∀ i : Fin (n - 1),
      (Polynomial.derivative p).eval ((r i + r (i + 1)) / 2) = 0)) := by
  have hn2 : n = 2 := by
    have h : (n : WithBot ℕ) = (2 : WithBot ℕ) := by
      rw [hn, hdeg]
    exact WithBot.coe_eq_coe.mp h
  have hfac := putnam_1991_a3_factor_two hdeg hab.ne ha hb
  have hmid : (Polynomial.derivative p).eval ((a + b) / 2) = 0 := by
    rw [hfac]
    exact putnam_1991_a3_midpoint_derivative
  refine ⟨fun k => if k = 0 then a else b, ?_, ?_, ?_⟩
  · intro i
    subst n
    fin_cases i
    simp [hab]
  · intro i
    subst n
    fin_cases i <;> simp [ha, hb]
  · intro i
    subst n
    fin_cases i
    simpa using hmid

private lemma putnam_1991_a3_recip_sum_neg (k : ℕ) {r : ℕ → ℝ}
    (hlt : ∀ i : Fin (k + 2), r i < r (i + 1)) :
    (∑ i : Fin (k + 3), 1 / (((r 0 + r 1) / 2) - r i)) < 0 := by
  let m : ℝ := (r 0 + r 1) / 2
  have hmono : StrictMono (fun i : Fin (k + 3) => r i) := by
    rw [Fin.strictMono_iff_lt_succ]
    intro i
    simpa using hlt i
  have h01 : r 0 < r 1 := by simpa using hlt 0
  have hm0_ne : m - r 0 ≠ 0 := by
    have : 0 < m - r 0 := by
      dsimp [m]
      linarith
    exact ne_of_gt this
  have hm1_ne : m - r 1 ≠ 0 := by
    have : m - r 1 < 0 := by
      dsimp [m]
      linarith
    exact ne_of_lt this
  have hcancel : 1 / (m - r 0) + 1 / (m - r 1) = 0 := by
    field_simp [hm0_ne, hm1_ne]
    dsimp [m]
    ring
  have htail_neg : (∑ i : Fin (k + 1), 1 / (m - r (i.succ.succ))) < 0 := by
    apply Finset.sum_neg
    · intro i hi
      apply one_div_neg.mpr
      have hm_lt_r1 : m < r 1 := by
        dsimp [m]
        linarith
      have hidx : (1 : Fin (k + 3)) < i.succ.succ := by
        show (1 : ℕ) < (i.succ.succ : Fin (k + 3)).val
        simp
      have hr1 : r 1 < r (i.succ.succ) := hmono hidx
      linarith
    · exact Finset.univ_nonempty
  rw [Fin.sum_univ_succ]
  rw [Fin.sum_univ_succ]
  change 1 / (m - r 0) +
      (1 / (m - r 1) + ∑ i : Fin (k + 1), 1 / (m - r (i.succ.succ))) < 0
  rw [← add_assoc, hcancel]
  simpa using htail_neg

private lemma putnam_1991_a3_prod_eval_first_mid_ne_zero (k : ℕ) {r : ℕ → ℝ}
    (hlt : ∀ i : Fin (k + 2), r i < r (i + 1)) :
    (Polynomial.eval ((r 0 + r 1) / 2)
      (∏ i : Fin (k + 3), (Polynomial.X - Polynomial.C (r i)))) ≠ 0 := by
  let m : ℝ := (r 0 + r 1) / 2
  have hmono : StrictMono (fun i : Fin (k + 3) => r i) := by
    rw [Fin.strictMono_iff_lt_succ]
    intro i
    simpa using hlt i
  have h01 : r 0 < r 1 := by simpa using hlt 0
  rw [Polynomial.eval_prod]
  apply Finset.prod_ne_zero_iff.mpr
  intro i hi
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  by_cases hi0 : i = 0
  · subst i
    have : 0 < m - r 0 := by
      dsimp [m]
      linarith
    exact ne_of_gt this
  · by_cases hi1 : i = 1
    · subst i
      have : m - r 1 < 0 := by
        dsimp [m]
        linarith
      exact ne_of_lt this
    · have hv0 : i.val ≠ 0 := by
        intro h
        exact hi0 (Fin.ext h)
      have hv1 : i.val ≠ 1 := by
        intro h
        exact hi1 (Fin.ext h)
      have hm_lt_r1 : m < r 1 := by
        dsimp [m]
        linarith
      have hidx : (1 : Fin (k + 3)) < i := by
        show (1 : ℕ) < i.val
        omega
      have hr1 : r 1 < r i := hmono hidx
      exact sub_ne_zero.mpr (ne_of_lt (lt_trans hm_lt_r1 hr1))

private lemma putnam_1991_a3_prod_derivative_first_mid_ne_zero (k : ℕ) {r : ℕ → ℝ}
    (hlt : ∀ i : Fin (k + 2), r i < r (i + 1)) :
    (Polynomial.derivative
      (∏ i : Fin (k + 3), (Polynomial.X - Polynomial.C (r i)))).eval
        ((r 0 + r 1) / 2) ≠ 0 := by
  classical
  let m : ℝ := (r 0 + r 1) / 2
  let S : Multiset ℝ :=
    (Finset.univ : Finset (Fin (k + 3))).val.map (fun i : Fin (k + 3) => r i)
  let q : Polynomial ℝ := ∏ i : Fin (k + 3), (Polynomial.X - Polynomial.C (r i))
  have hsplit : q.Splits := by
    dsimp [q]
    exact Polynomial.Splits.prod (fun i hi => Polynomial.Splits.X_sub_C (r i))
  have hroots : q.roots = S := by
    dsimp [q, S]
    rw [Finset.prod_eq_multiset_prod]
    simpa [Multiset.map_map, Function.comp_def] using
      (Polynomial.roots_multiset_prod_X_sub_C
        ((Finset.univ : Finset (Fin (k + 3))).val.map (fun i : Fin (k + 3) => r i)))
  have hqeval_ne : q.eval m ≠ 0 := by
    dsimp [q, m]
    exact putnam_1991_a3_prod_eval_first_mid_ne_zero k hlt
  have hsum_neg : (q.roots.map fun z => 1 / (m - z)).sum < 0 := by
    rw [hroots]
    dsimp [S]
    simpa [Multiset.map_map, Finset.sum_eq_multiset_sum, m, Function.comp_def] using
      putnam_1991_a3_recip_sum_neg k hlt
  have hsum_ne : (q.roots.map fun z => 1 / (m - z)).sum ≠ 0 := ne_of_lt hsum_neg
  have hder := hsplit.eval_derivative_eq_eval_mul_sum hqeval_ne
  rw [hder]
  exact mul_ne_zero hqeval_ne hsum_ne

private lemma putnam_1991_a3_factor_all_roots {n : ℕ} {p : Polynomial ℝ} {r : ℕ → ℝ}
    (hp_nat : p.natDegree = n)
    (hroot : ∀ i : Fin n, p.eval (r i) = 0)
    (hmono : StrictMono (fun i : Fin n => r i)) :
    p = Polynomial.C p.leadingCoeff *
      ∏ i : Fin n, (Polynomial.X - Polynomial.C (r i)) := by
  classical
  let q : Polynomial ℝ := ∏ i : Fin n, (Polynomial.X - Polynomial.C (r i))
  have hmonic : q.Monic := by
    dsimp [q]
    exact Polynomial.monic_prod_of_monic _ _ (fun i hi => Polynomial.monic_X_sub_C (r i))
  have hpair : ((↑(Finset.univ : Finset (Fin n)) : Set (Fin n))).Pairwise
      (Function.onFun IsCoprime fun i : Fin n => Polynomial.X - Polynomial.C (r i)) := by
    intro a ha b hb hne
    exact Polynomial.pairwise_coprime_X_sub_C hmono.injective hne
  have hdiv_each : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      Polynomial.X - Polynomial.C (r i) ∣ p := by
    intro i hi
    rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def]
    exact hroot i
  have hdiv : q ∣ p := by
    dsimp [q]
    simpa using Finset.prod_dvd_of_coprime hpair hdiv_each
  have hq_nat : q.natDegree = n := by
    dsimp [q]
    rw [Finset.prod_eq_multiset_prod]
    simpa [Multiset.map_map, Function.comp_def] using
      (Polynomial.natDegree_multiset_prod_X_sub_C_eq_card
        ((Finset.univ : Finset (Fin n)).val.map (fun i : Fin n => r i)))
  exact Polynomial.eq_leadingCoeff_mul_of_monic_of_dvd_of_natDegree_le hmonic hdiv
    (by rw [hp_nat, hq_nat])
/--
Find all real polynomials $p(x)$ of degree $n \geq 2$ for which there exist real numbers $r_1< r_2<\cdots< r_n$ such that
\begin{enumerate}
\item $p(r_i)=0, \qquad i=1,2,\dots,n$, and
\item $p'(\frac{r_i+r_{i+1}}{2})=0 \qquad i=1,2,\dots,n-1$,
\end{enumerate}
where $p'(x)$ denotes the derivative of $p(x)$.
-/
theorem putnam_1991_a3
  (p : Polynomial ℝ)
  (n : ℕ)
  (hn : n = p.degree)
  (hge : n ≥ 2) :
  p ∈ putnam_1991_a3_solution ↔
    (∃ r : ℕ → ℝ, (∀ i : Fin (n - 1), r i < r (i + 1)) ∧
    (∀ i : Fin n, p.eval (r i) = 0) ∧
    (∀ i : Fin (n - 1), (Polynomial.derivative p).eval ((r i + r (i + 1)) / 2) = 0)) :=
by
  constructor
  · intro hp
    rcases hp with ⟨hdeg, a, b, hab, ha, hb⟩
    rcases lt_or_gt_of_ne hab with hablt | hblt
    · exact putnam_1991_a3_quadratic_config hn hdeg hablt ha hb
    · exact putnam_1991_a3_quadratic_config hn hdeg hblt hb ha
  · rintro ⟨r, hlt, hroot, hderiv⟩
    by_cases hn2 : n = 2
    · subst n
      have h01 : r 0 < r 1 := by simpa using hlt 0
      refine ⟨hn.symm, r 0, r 1, ne_of_lt h01, ?_, ?_⟩
      · simpa using hroot (0 : Fin 2)
      · simpa using hroot (1 : Fin 2)
    · have h3 : 3 ≤ n := by omega
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' h3
      subst n
      have hp_nat : p.natDegree = k + 3 :=
        Polynomial.natDegree_eq_of_degree_eq_some (by simpa using hn.symm)
      have hmono : StrictMono (fun i : Fin (k + 3) => r i) := by
        rw [Fin.strictMono_iff_lt_succ]
        intro i
        simpa using hlt i
      have hfac := putnam_1991_a3_factor_all_roots hp_nat hroot hmono
      have hlc_ne : p.leadingCoeff ≠ 0 := by
        refine Polynomial.leadingCoeff_ne_zero.mpr ?_
        intro hp0
        have hbot : ((k + 3 : ℕ) : WithBot ℕ) = (⊥ : WithBot ℕ) := by
          rw [hn]
          simp [hp0]
        exact WithBot.coe_ne_bot hbot
      have hprod_ne := putnam_1991_a3_prod_derivative_first_mid_ne_zero k hlt
      have hp_deriv_ne : (Polynomial.derivative p).eval ((r 0 + r 1) / 2) ≠ 0 := by
        rw [hfac]
        simpa [Polynomial.derivative_mul, Polynomial.eval_mul, Polynomial.eval_C] using
          mul_ne_zero hlc_ne hprod_ne
      have hp_deriv_zero : (Polynomial.derivative p).eval ((r 0 + r 1) / 2) = 0 := by
        simpa using hderiv (0 : Fin (k + 2))
      exact (hp_deriv_ne hp_deriv_zero).elim
