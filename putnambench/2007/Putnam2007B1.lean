import Mathlib

private lemma putnam_2007_b1_eval_pos
(f : Polynomial ℤ)
(hf : ∀ n : ℕ, f.coeff n ≥ 0)
(hfnconst : ∃ n : ℕ, n > 0 ∧ f.coeff n > 0)
{x : ℤ}
(hx : 0 < x)
: 0 < f.eval x := by
  rw [Polynomial.eval_eq_sum, Polynomial.sum]
  refine Finset.sum_pos' ?nonneg ?pos
  · intro i hi
    exact mul_nonneg (hf i) (pow_pos hx i).le
  · rcases hfnconst with ⟨i, _hi0, hci⟩
    refine ⟨i, ?_, ?_⟩
    · exact Polynomial.mem_support_iff.mpr hci.ne'
    · exact mul_pos hci (pow_pos hx i)

private lemma putnam_2007_b1_eval_strict_mono_from_one
(f : Polynomial ℤ)
(hf : ∀ n : ℕ, f.coeff n ≥ 0)
(hfnconst : ∃ n : ℕ, n > 0 ∧ f.coeff n > 0)
{x : ℤ}
(hx : 1 < x)
: f.eval 1 < f.eval x := by
  rw [Polynomial.eval_eq_sum, Polynomial.eval_eq_sum, Polynomial.sum, Polynomial.sum]
  refine Finset.sum_lt_sum ?le ?lt
  · intro i hi
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by norm_num : (0 : ℤ) ≤ 1) hx.le i) (hf i)
  · rcases hfnconst with ⟨i, hi0, hci⟩
    refine ⟨i, ?_, ?_⟩
    · exact Polynomial.mem_support_iff.mpr hci.ne'
    · exact mul_lt_mul_of_pos_left
        (pow_lt_pow_left₀ hx (by norm_num : (0 : ℤ) ≤ 1) (Nat.ne_of_gt hi0)) hci

private lemma putnam_2007_b1_eval_dvd_eval_step (f : Polynomial ℤ) (a : ℤ) :
  f.eval a ∣ f.eval (f.eval a + 1) - f.eval 1 := by
  simpa using (Polynomial.sub_dvd_eval_sub (f.eval a + 1) (1 : ℤ) f)

private lemma putnam_2007_b1_eval_one_dvd (f : Polynomial ℤ) :
  f.eval 1 ∣ f.eval (f.eval 1 + 1) := by
  have hdiff : f.eval 1 ∣ f.eval (f.eval 1 + 1) - f.eval 1 :=
    putnam_2007_b1_eval_dvd_eval_step f 1
  exact (dvd_sub_left (dvd_refl (f.eval 1))).mp hdiff

/--
Let $f$ be a nonconstant polynomial with positive integer coefficients. Prove that if $n$ is a positive integer, then $f(n)$ divides $f(f(n) + 1)$ if and only if $n = 1$
-/
theorem putnam_2007_b1
(f : Polynomial ℤ)
(hf : ∀ n : ℕ, f.coeff n ≥ 0)
(hfnconst : ∃ n : ℕ, n > 0 ∧ f.coeff n > 0)
(n : ℤ)
(hn : n > 0)
: f.eval n ∣ f.eval (f.eval n + 1) ↔ n = 1 :=
by
  constructor
  · intro hdiv
    by_contra hne
    have hn1 : 1 < n := by omega
    have hpos_one : 0 < f.eval 1 :=
      putnam_2007_b1_eval_pos f hf hfnconst (by norm_num : (0 : ℤ) < 1)
    have hstep : f.eval n ∣ f.eval (f.eval n + 1) - f.eval 1 :=
      putnam_2007_b1_eval_dvd_eval_step f n
    have hdiv_one : f.eval n ∣ f.eval 1 :=
      (dvd_sub_right hdiv).mp hstep
    have hle : f.eval n ≤ f.eval 1 := Int.le_of_dvd hpos_one hdiv_one
    have hlt : f.eval 1 < f.eval n :=
      putnam_2007_b1_eval_strict_mono_from_one f hf hfnconst hn1
    exact not_le_of_gt hlt hle
  · intro hn_eq
    subst n
    exact putnam_2007_b1_eval_one_dvd f
