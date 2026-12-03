import Mathlib

open Polynomial
open scoped Topology

private lemma putnam_2022_b1_poly_iteratedDeriv_aeval_zero (Q : Polynomial ℤ) :
    ∀ n : ℕ, iteratedDeriv n (fun x : ℝ => aeval x Q) 0 =
      (n.factorial : ℝ) * (Q.coeff n : ℝ)
  | 0 => by
      simp [aeval_def, eval₂_eq_eval_map, ← Polynomial.coeff_zero_eq_eval_zero]
  | n + 1 => by
      rw [iteratedDeriv_succ']
      have hderiv : deriv (fun x : ℝ => aeval x Q) =
          fun x : ℝ => aeval x (Polynomial.derivative Q) := by
        funext x
        rw [Polynomial.deriv_aeval]
      rw [hderiv, putnam_2022_b1_poly_iteratedDeriv_aeval_zero (Polynomial.derivative Q) n]
      rw [Polynomial.coeff_derivative]
      norm_num [Nat.factorial_succ]
      ring

private lemma putnam_2022_b1_even_int_factorial_of_two_le {m : ℕ} (hm : 2 ≤ m) :
    Even ((m.factorial : ℕ) : ℤ) := by
  have h2dvd : 2 ∣ m.factorial := Nat.dvd_factorial (by norm_num) hm
  exact (even_iff_two_dvd.mpr h2dvd).natCast

private lemma putnam_2022_b1_qderiv_even (P : Polynomial ℤ) {i : ℕ} (hi : 0 < i) :
    Even ((i.factorial : ℤ) * (Polynomial.derivative P).coeff i) := by
  have hfac : Even (((i + 1).factorial : ℕ) : ℤ) :=
    putnam_2022_b1_even_int_factorial_of_two_le (by omega)
  have hrewrite : (i.factorial : ℤ) * (Polynomial.derivative P).coeff i =
      (((i + 1).factorial : ℕ) : ℤ) * P.coeff (i + 1) := by
    rw [Polynomial.coeff_derivative]
    norm_num [Nat.factorial_succ]
    ring
  rw [hrewrite]
  exact hfac.mul_right _

private lemma putnam_2022_b1_qderiv_odd_zero (P : Polynomial ℤ) (hP : Odd (P.coeff 1)) :
    Odd ((Polynomial.derivative P).coeff 0) := by
  rw [Polynomial.coeff_derivative]
  simpa using hP

private lemma putnam_2022_b1_exp_aeval_iteratedDeriv_odd
    (P : Polynomial ℤ) (Pconst : P.coeff 0 = 0) (Podd : Odd (P.coeff 1)) :
    ∀ k : ℕ, ∃ z : ℤ, Odd z ∧
      iteratedDeriv k (fun x : ℝ => Real.exp (aeval x P)) 0 = (z : ℝ) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k IH =>
      cases k with
      | zero =>
          refine ⟨1, by norm_num, ?_⟩
          have hP0 : (aeval (0 : ℝ) P) = 0 := by
            rw [aeval_def, eval₂_eq_eval_map, ← Polynomial.coeff_zero_eq_eval_zero]
            simp [Pconst]
          simp [hP0]
      | succ n =>
          classical
          have hsub_lt (i : ℕ) : n - i < n + 1 := by omega
          let qval : ℕ → ℤ := fun i => (i.factorial : ℤ) * (Polynomial.derivative P).coeff i
          let cval : (j : ℕ) → j < n + 1 → ℤ := fun j hj => Classical.choose (IH j hj)
          let term : ℕ → ℤ :=
            fun i => (n.choose i : ℤ) * qval i * cval (n - i) (hsub_lt i)
          refine ⟨∑ i ∈ Finset.range (n + 1), term i, ?_, ?_⟩
          · have hterm0_odd : Odd (term 0) := by
              have hcOdd : Odd (cval n (by omega)) :=
                (Classical.choose_spec (IH n (by omega))).1
              simpa [term, qval, cval] using
                (putnam_2022_b1_qderiv_odd_zero P Podd).mul hcOdd
            have hrest_even : Even (∑ i ∈ Finset.range n, term (i + 1)) := by
              refine Finset.sum_induction (fun i => term (i + 1)) (fun z : ℤ => Even z)
                (fun _ _ ha hb => ha.add hb) ?_ ?_
              · exact ⟨0, by simp⟩
              · intro i hi
                have hqEven : Even (qval (i + 1)) :=
                  putnam_2022_b1_qderiv_even P (Nat.succ_pos i)
                simpa [term, qval] using
                  ((hqEven.mul_left (n.choose (i + 1) : ℤ)).mul_right
                    (cval (n - (i + 1)) (hsub_lt (i + 1))))
            rw [Finset.sum_range_succ']
            exact hrest_even.add_odd hterm0_odd
          · have hrec :
                iteratedDeriv (n + 1) (fun x : ℝ => Real.exp (aeval x P)) 0 =
                  ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) *
                    iteratedDeriv i (fun x : ℝ => aeval x (Polynomial.derivative P)) 0 *
                    iteratedDeriv (n - i) (fun x : ℝ => Real.exp (aeval x P)) 0 := by
              rw [iteratedDeriv_succ']
              have hderiv : deriv (fun x : ℝ => Real.exp (aeval x P)) =
                  fun x : ℝ => aeval x (Polynomial.derivative P) * Real.exp (aeval x P) := by
                funext x
                rw [deriv_exp (Polynomial.differentiableAt_aeval P)]
                rw [Polynomial.deriv_aeval]
                ring
              rw [hderiv]
              exact iteratedDeriv_fun_mul
                ((Polynomial.contDiff_aeval (Polynomial.derivative P) (↑n)).contDiffAt)
                (((Polynomial.contDiff_aeval P (↑n)).exp).contDiffAt)
            rw [hrec]
            rw [Int.cast_sum]
            refine Finset.sum_congr rfl ?_
            intro i hi
            have hc : iteratedDeriv (n - i) (fun x : ℝ => Real.exp (aeval x P)) 0 =
                (cval (n - i) (hsub_lt i) : ℝ) :=
              (Classical.choose_spec (IH (n - i) (hsub_lt i))).2
            rw [putnam_2022_b1_poly_iteratedDeriv_aeval_zero (Polynomial.derivative P) i, hc]
            simp [term, qval]

/--
Suppose that $P(x)=a_1x+a_2x^2+\cdots+a_nx^n$ is a polynomial with integer coefficients, with $a_1$ odd. Suppose that $e^{P(x)}=b_0+b_1x+b_2x^2+\dots$ for all $x$. Prove that $b_k$ is nonzero for all $k \geq 0$.
-/
theorem putnam_2022_b1
    (P : Polynomial ℤ)
    (b : ℕ → ℝ)
    (Pconst : P.coeff 0 = 0)
    (Podd : Odd (P.coeff 1))
    (hB : ∀ x : ℝ, HasSum (fun i => b i * x ^ i) (Real.exp (aeval x P))) :
    ∀ k : ℕ, b k ≠ 0 :=
  by
  intro k hb0
  have hbF : HasFPowerSeriesAt (fun x : ℝ => Real.exp (aeval x P))
      (FormalMultilinearSeries.ofScalars ℝ b) 0 := by
    rw [hasFPowerSeriesAt_iff]
    filter_upwards [] with x
    simpa [FormalMultilinearSeries.coeff_ofScalars, smul_eq_mul, mul_comm] using hB x
  have hcoeff : (k.factorial : ℝ) * b k =
      iteratedDeriv k (fun x : ℝ => Real.exp (aeval x P)) 0 := by
    rcases hbF with ⟨r, hr⟩
    have hfact := hr.factorial_smul (1 : ℝ) k
    simpa [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul,
      iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod] using hfact
  obtain ⟨z, hzOdd, hz⟩ := putnam_2022_b1_exp_aeval_iteratedDeriv_odd P Pconst Podd k
  have hzNonzero : (z : ℝ) ≠ 0 := by
    rw [Int.cast_ne_zero]
    rcases hzOdd with ⟨m, rfl⟩
    omega
  apply hzNonzero
  rw [← hz, ← hcoeff, hb0, mul_zero]
