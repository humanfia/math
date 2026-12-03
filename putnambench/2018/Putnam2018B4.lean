import Mathlib

open Polynomial

private def putnam_2018_b4_fibStep (M : ℕ) : ZMod M × ZMod M → ZMod M × ZMod M :=
  fun p => (p.2, p.1 + p.2)

private lemma putnam_2018_b4_fibStep_injective (M : ℕ) :
    Function.Injective (putnam_2018_b4_fibStep M) := by
  rintro ⟨a, b⟩ ⟨c, d⟩ h
  simp [putnam_2018_b4_fibStep] at h ⊢
  rcases h with ⟨hbd, hsum⟩
  constructor
  · exact add_right_cancel (show a + b = c + b by simpa [hbd] using hsum)
  · exact hbd

private lemma putnam_2018_b4_fibStep_iterate (M : ℕ) : ∀ n : ℕ,
    (putnam_2018_b4_fibStep M)^[n] ((0 : ZMod M), (1 : ZMod M)) =
      ((Nat.fib n : ZMod M), (Nat.fib (n + 1) : ZMod M)) := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Function.iterate_succ_apply']
      rw [ih]
      simp [putnam_2018_b4_fibStep, Nat.fib_add_two, add_comm, add_left_comm]

private lemma putnam_2018_b4_exists_fib_zmod_period (M : ℕ) [NeZero M] :
    ∃ c : ℕ, 0 < c ∧ ∀ n : ℕ, (Nat.fib (n + c) : ZMod M) = (Nat.fib n : ZMod M) := by
  let f := putnam_2018_b4_fibStep M
  let c := (Fintype.card (ZMod M × ZMod M)).factorial
  have hcpos : 0 < c := Nat.factorial_pos _
  have hfid : f^[c] = id :=
    (Function.injective_iff_iterate_factorial_card_eq_id (f := f)).mp
      (putnam_2018_b4_fibStep_injective M)
  have hpt : Function.IsPeriodicPt f c ((0 : ZMod M), (1 : ZMod M)) := by
    simpa [Function.IsPeriodicPt, Function.IsFixedPt] using
      congrFun hfid ((0 : ZMod M), (1 : ZMod M))
  have hper : Function.Periodic (fun n : ℕ => f^[n] ((0 : ZMod M), (1 : ZMod M))) c :=
    Function.IsPeriodicPt.periodic_iterate hpt
  refine ⟨c, hcpos, ?_⟩
  intro n
  have h := congrArg Prod.fst (hper n)
  simpa [f, putnam_2018_b4_fibStep_iterate M] using h

private lemma putnam_2018_b4_cheb_fib_step (a : ℝ) (n : ℕ) :
    (Polynomial.Chebyshev.T ℝ (Nat.fib (n + 3))).eval a =
      2 * (Polynomial.Chebyshev.T ℝ (Nat.fib (n + 2))).eval a *
          (Polynomial.Chebyshev.T ℝ (Nat.fib (n + 1))).eval a -
        (Polynomial.Chebyshev.T ℝ (Nat.fib n)).eval a := by
  have hmul := congrArg (fun p : ℝ[X] => p.eval a)
    (Polynomial.Chebyshev.T_mul_T ℝ ((Nat.fib (n + 2) : ℤ)) ((Nat.fib (n + 1) : ℤ)))
  simp only [eval_mul, eval_add, eval_ofNat] at hmul
  have hadd : ((Nat.fib (n + 2) : ℤ) + (Nat.fib (n + 1) : ℤ)) =
      (Nat.fib (n + 3) : ℤ) := by
    norm_num [Nat.fib_add_two, add_comm, add_left_comm]
  have hsub : ((Nat.fib (n + 2) : ℤ) - (Nat.fib (n + 1) : ℤ)) = (Nat.fib n : ℤ) := by
    have hle : Nat.fib (n + 1) ≤ Nat.fib (n + 2) := Nat.fib_le_fib_succ
    rw [← Nat.cast_sub hle, Nat.fib_add_two_sub_fib_add_one]
  rw [hadd, hsub] at hmul
  linarith

private lemma putnam_2018_b4_x_eq_cheb_fib
    (a : ℝ) (x : ℕ → ℝ)
    (hx0 : x 0 = 1)
    (hx12 : x 1 = a ∧ x 2 = a)
    (hxn : ∀ n, x (n + 3) = 2 * (x (n + 2)) * (x (n + 1)) - x n) :
    ∀ n : ℕ, x n = (Polynomial.Chebyshev.T ℝ (Nat.fib n)).eval a := by
  have htrip : ∀ n : ℕ,
      x n = (Polynomial.Chebyshev.T ℝ (Nat.fib n)).eval a ∧
      x (n + 1) = (Polynomial.Chebyshev.T ℝ (Nat.fib (n + 1))).eval a ∧
      x (n + 2) = (Polynomial.Chebyshev.T ℝ (Nat.fib (n + 2))).eval a := by
    intro n
    induction n with
    | zero =>
        simp [hx0, hx12.1, hx12.2]
    | succ n ih =>
        rcases ih with ⟨h0, h1, h2⟩
        refine ⟨h1, h2, ?_⟩
        rw [hxn n, h2, h1, h0, putnam_2018_b4_cheb_fib_step]
  intro n
  exact (htrip n).1

private lemma putnam_2018_b4_cos_eq_of_modEq_four_mul
    {N A B r : ℕ} (hN : N ≠ 0) (hmod : A ≡ B [MOD 4 * N]) :
    Real.cos ((A : ℝ) * (((2 * r + 1 : ℕ) : ℝ) * Real.pi / (2 * N))) =
    Real.cos ((B : ℝ) * (((2 * r + 1 : ℕ) : ℝ) * Real.pi / (2 * N))) := by
  rw [Real.cos_eq_cos_iff]
  rcases Nat.ModEq.dvd hmod with ⟨q, hq⟩
  refine ⟨q * (2 * r + 1 : ℤ), Or.inl ?_⟩
  have hqreal : (B : ℝ) - (A : ℝ) = ((4 * N : ℤ) * q : ℤ) := by
    exact_mod_cast hq
  have hden : (2 : ℝ) * N ≠ 0 := by positivity
  calc
    (B : ℝ) * (((2 * r + 1 : ℕ) : ℝ) * Real.pi / (2 * N))
        = (A : ℝ) * (((2 * r + 1 : ℕ) : ℝ) * Real.pi / (2 * N)) +
          (((4 * N : ℤ) * q : ℤ) : ℝ) * (((2 * r + 1 : ℕ) : ℝ) * Real.pi / (2 * N)) := by
            rw [← hqreal]
            ring
    _ = 2 * ↑(q * (2 * r + 1 : ℤ)) * Real.pi +
          (A : ℝ) * (((2 * r + 1 : ℕ) : ℝ) * Real.pi / (2 * N)) := by
            field_simp [hden]
            norm_num
            ring_nf

/--
Given a real number $a$, we define a sequence by $x_0 = 1$, $x_1 = x_2 = a$, and $x_{n+1} = 2x_n x_{n-1} - x_{n-2}$ for $n \geq 2$. Prove that if $x_n = 0$ for some $n$, then the sequence is periodic.
-/
theorem putnam_2018_b4
  (a : ℝ)
  (x : ℕ → ℝ)
  (hx0 : x 0 = 1)
  (hx12 : x 1 = a ∧ x 2 = a)
  (hxn : ∀ n, x (n + 3) = 2 * (x (n + 2)) * (x (n + 1)) - x n) :
  (∃ n, x n = 0) → (∃ c, c > 0 ∧ Function.Periodic x c) :=
by
  intro hzero
  rcases hzero with ⟨n, hnzero⟩
  have hxcheb := putnam_2018_b4_x_eq_cheb_fib a x hx0 hx12 hxn
  by_cases hn0 : n = 0
  · have : (1 : ℝ) = 0 := by
      rw [← hx0]
      simpa [hn0] using hnzero
    norm_num at this
  · have hNpos : 0 < Nat.fib n := Nat.fib_pos.mpr (Nat.pos_of_ne_zero hn0)
    have hNne : Nat.fib n ≠ 0 := Nat.ne_of_gt hNpos
    have hT : (Polynomial.Chebyshev.T ℝ (Nat.fib n)).eval a = 0 := by
      rw [← hxcheb n]
      exact hnzero
    have hroot : ∃ r : ℕ, r < Nat.fib n ∧
        a = Real.cos ((2 * r + 1) * Real.pi / (2 * Nat.fib n)) := by
      have hmem : a ∈ (Polynomial.Chebyshev.T ℝ (Nat.fib n)).roots := by
        rw [Polynomial.mem_roots (Polynomial.Chebyshev.T_ne_zero ℝ (Nat.fib n : ℤ))]
        exact hT
      rw [Polynomial.Chebyshev.roots_T_real (Nat.fib n)] at hmem
      simp only [Finset.mem_val, Finset.mem_image, Finset.mem_range] at hmem
      rcases hmem with ⟨r, hr, ha⟩
      exact ⟨r, hr, ha.symm⟩
    rcases hroot with ⟨r, _hr, ha⟩
    have hMne : 4 * Nat.fib n ≠ 0 := by positivity
    haveI : NeZero (4 * Nat.fib n) := ⟨hMne⟩
    rcases putnam_2018_b4_exists_fib_zmod_period (4 * Nat.fib n) with ⟨c, hcpos, hcmod_zmod⟩
    refine ⟨c, hcpos, ?_⟩
    intro m
    have hmod : Nat.fib (m + c) ≡ Nat.fib m [MOD 4 * Nat.fib n] := by
      have hv := congrArg ZMod.val (hcmod_zmod m)
      simpa [Nat.ModEq, ZMod.val_natCast] using hv
    rw [hxcheb (m + c), hxcheb m, ha]
    simp only [Polynomial.Chebyshev.T_real_cos]
    simpa [Nat.cast_add, Nat.cast_mul] using
      putnam_2018_b4_cos_eq_of_modEq_four_mul
        (N := Nat.fib n) (A := Nat.fib (m + c)) (B := Nat.fib m) (r := r) hNne hmod
