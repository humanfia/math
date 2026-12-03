import Mathlib

open Set

noncomputable section

private lemma complexPolynomial_eval (f g : Polynomial ℝ) (k : ℕ) :
    Polynomial.eval ((k : ℂ))
        (f.map (algebraMap ℝ ℂ) + Polynomial.C Complex.I * g.map (algebraMap ℝ ℂ)) =
      ((Polynomial.eval (k : ℝ) f : ℝ) : ℂ) +
        Complex.I * ((Polynomial.eval (k : ℝ) g : ℝ) : ℂ) := by
  simp [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_map]

private lemma forwardDiff_eval (P : Polynomial ℂ) (x : ℂ) :
    Polynomial.eval x (((Polynomial.taylor (1 : ℂ)) P) - P) =
      Polynomial.eval (x + 1) P - Polynomial.eval x P := by
  simp [Polynomial.taylor_apply]

private lemma recurrencePoly_eval (H : Polynomial ℂ) (ω x : ℂ) :
    Polynomial.eval x (((Polynomial.taylor (1 : ℂ)) H) - Polynomial.C ω * H) =
      Polynomial.eval (x + 1) H - ω * Polynomial.eval x H := by
  simp [Polynomial.taylor_apply]

private lemma forwardDiff_degree_lt {K : Type*} [Field K] (P : Polynomial K) (hP : P ≠ 0) :
    ((Polynomial.taylor (1 : K)) P - P).degree < P.degree := by
  have h := Polynomial.degree_sub_lt (p := (Polynomial.taylor (1 : K)) P) (q := P)
    (Polynomial.degree_taylor P (1 : K)) (by simpa using hP)
    (Polynomial.leadingCoeff_taylor (1 : K) P)
  simpa [Polynomial.degree_taylor P (1 : K)] using h

private lemma recurrence_degree_le (H : Polynomial ℂ) (ω : ℂ) :
    (((Polynomial.taylor (1 : ℂ)) H) - Polynomial.C ω * H).degree ≤ H.degree := by
  calc
    (((Polynomial.taylor (1 : ℂ)) H) - Polynomial.C ω * H).degree
        ≤ max (((Polynomial.taylor (1 : ℂ)) H).degree) ((Polynomial.C ω * H).degree) := by
          exact Polynomial.degree_sub_le _ _
    _ ≤ H.degree := by
      refine max_le ?_ ?_
      · rw [Polynomial.degree_taylor]
      · calc
          (Polynomial.C ω * H).degree ≤ (Polynomial.C ω).degree + H.degree :=
            Polynomial.degree_mul_le _ _
          _ ≤ (0 : WithBot ℕ) + H.degree := by
            gcongr
            exact Polynomial.degree_C_le
          _ = H.degree := by simp

private lemma recurrence_top_coeff (H : Polynomial ℂ) (ω : ℂ) :
    ((((Polynomial.taylor (1 : ℂ)) H) - Polynomial.C ω * H).coeff H.natDegree) =
      (1 - ω) * H.leadingCoeff := by
  rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_taylor_natDegree]
  change H.leadingCoeff - ω * H.leadingCoeff = (1 - ω) * H.leadingCoeff
  ring

private lemma recurrence_zero_of_eq_zero (H : Polynomial ℂ) {ω : ℂ} (hω : ω ≠ 1)
    (hR : ((Polynomial.taylor (1 : ℂ)) H) - Polynomial.C ω * H = 0) : H = 0 := by
  by_contra hH
  have hlc : H.leadingCoeff ≠ 0 := mt Polynomial.leadingCoeff_eq_zero.mp hH
  have hcoeff := congr_arg (fun P : Polynomial ℂ => P.coeff H.natDegree) hR
  change ((((Polynomial.taylor (1 : ℂ)) H) - Polynomial.C ω * H).coeff H.natDegree) = 0 at hcoeff
  rw [recurrence_top_coeff] at hcoeff
  exact mul_ne_zero (sub_ne_zero.mpr (Ne.symm hω)) hlc hcoeff

private lemma inj_nat_cast_complex_on (s : Finset ℕ) :
    Set.InjOn (fun k : ℕ => (k : ℂ)) s := by
  intro a _ b _ h
  exact (Nat.cast_injective (R := ℂ)) h

private lemma exp_step (n : ℕ) (hn : n ≠ 0) (k : ℕ) :
    Complex.exp (Complex.I * 2 * Real.pi * (k + 1) / n) =
      Complex.exp (Complex.I * 2 * Real.pi * k / n) *
        Complex.exp (Complex.I * 2 * Real.pi / n) := by
  rw [← Complex.exp_add]
  congr 1
  field_simp [Nat.cast_ne_zero.mpr hn]

private lemma omega_ne_one_shape (n : ℕ) (hn : n ≥ 3) :
    Complex.exp (Complex.I * 2 * Real.pi / n) ≠ 1 := by
  have hn0 : n ≠ 0 := by omega
  have hprim : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / n)) n := by
    simpa [mul_assoc] using Complex.isPrimitiveRoot_exp n hn0
  have hne : Complex.exp (2 * Real.pi * Complex.I / n) ≠ 1 := hprim.ne_one (by omega)
  simpa [mul_comm, mul_left_comm, mul_assoc] using hne

/--
Let $n \geq 3$ be an integer. Let $f(x)$ and $g(x)$ be polynomials with real coefficients such that the points $(f(1), g(1)), (f(2), g(2)), \dots, (f(n), g(n))$ in $\mathbb{R}^2$ are the vertices of a regular $n$-gon in counterclockwise order. Prove that at least one of $f(x)$ and $g(x)$ has degree greater than or equal to $n-1$.
-/
theorem putnam_2008_a5
(n : ℕ)
(nge3 : n ≥ 3)
(f g : Polynomial ℝ)
(hfg : ∃ O z : ℂ, z ≠ 0 ∧ ∀ k : ℕ, k ∈ Icc 1 n → (f.eval (k : ℝ)) + Complex.I * (g.eval (k : ℝ)) = O + z * Complex.exp (Complex.I * 2 * Real.pi * k / n))
: (f.natDegree ≥ n - 1 ∨ g.natDegree ≥ n - 1) :=
by
  by_contra h
  push_neg at h
  rcases h with ⟨hfdeg, hgdeg⟩
  rcases hfg with ⟨O, z, hz, hvals⟩
  let P : Polynomial ℂ := f.map (algebraMap ℝ ℂ) + Polynomial.C Complex.I * g.map (algebraMap ℝ ℂ)
  let ω : ℂ := Complex.exp (Complex.I * 2 * Real.pi / n)
  let H : Polynomial ℂ := (Polynomial.taylor (1 : ℂ)) P - P
  have hn0 : n ≠ 0 := by omega
  have hω : ω ≠ 1 := by
    simpa [ω] using omega_ne_one_shape n nge3
  have hstep :
      ∀ k : ℕ,
        Complex.exp (Complex.I * 2 * Real.pi * ((k + 1 : ℕ) : ℂ) / n) =
          Complex.exp (Complex.I * 2 * Real.pi * k / n) * ω := by
    intro k
    simpa [ω, Nat.cast_add, Nat.cast_one] using exp_step n hn0 k
  have hP_eval :
      ∀ k : ℕ, k ∈ Set.Icc 1 n →
        Polynomial.eval (k : ℂ) P =
          O + z * Complex.exp (Complex.I * 2 * Real.pi * k / n) := by
    intro k hk
    calc
      Polynomial.eval (k : ℂ) P =
          ((Polynomial.eval (k : ℝ) f : ℝ) : ℂ) +
            Complex.I * ((Polynomial.eval (k : ℝ) g : ℝ) : ℂ) := by
        simpa [P] using complexPolynomial_eval f g k
      _ = O + z * Complex.exp (Complex.I * 2 * Real.pi * k / n) := by
        simpa using hvals k hk
  have hH_eval :
      ∀ k : ℕ, k ∈ Set.Icc 1 (n - 1) →
        Polynomial.eval (k : ℂ) H =
          z * Complex.exp (Complex.I * 2 * Real.pi * k / n) * (ω - 1) := by
    intro k hk
    have hk_mem : k ∈ Set.Icc 1 n := by
      rw [Set.mem_Icc] at hk ⊢
      omega
    have hk1_mem : k + 1 ∈ Set.Icc 1 n := by
      rw [Set.mem_Icc] at hk ⊢
      omega
    dsimp [H]
    rw [forwardDiff_eval]
    have hx : ((k : ℂ) + 1) = ((k + 1 : ℕ) : ℂ) := by norm_num
    rw [hx, hP_eval (k + 1) hk1_mem, hP_eval k hk_mem]
    rw [hstep k]
    ring
  have hPnat : P.natDegree < n - 1 := by
    refine lt_of_le_of_lt (Polynomial.natDegree_add_le _ _) ?_
    refine max_lt ?_ ?_
    · exact lt_of_le_of_lt Polynomial.natDegree_map_le hfdeg
    · exact lt_of_le_of_lt
        ((Polynomial.natDegree_C_mul_le Complex.I (g.map (algebraMap ℝ ℂ))).trans
          Polynomial.natDegree_map_le) hgdeg
  have hHdeg : H.degree < ((n - 2 : ℕ) : WithBot ℕ) := by
    by_cases hP0 : P = 0
    · simp [H, hP0]
    · have hPnat_le_nat : P.natDegree ≤ n - 2 := by omega
      have hPdeg_le : P.degree ≤ ((n - 2 : ℕ) : WithBot ℕ) := by
        rw [Polynomial.degree_eq_natDegree hP0]
        exact WithBot.coe_le_coe.mpr hPnat_le_nat
      exact lt_of_lt_of_le (by simpa [H] using forwardDiff_degree_lt P hP0) hPdeg_le
  have hRzero : ((Polynomial.taylor (1 : ℂ)) H) - Polynomial.C ω * H = 0 := by
    refine Polynomial.eq_zero_of_degree_lt_of_eval_index_eq_zero (s := Finset.Icc 1 (n - 2))
      (v := fun k : ℕ => (k : ℂ)) (inj_nat_cast_complex_on _) ?_ ?_
    · have hRdeg :
          (((Polynomial.taylor (1 : ℂ)) H) - Polynomial.C ω * H).degree <
            ((n - 2 : ℕ) : WithBot ℕ) :=
        lt_of_le_of_lt (recurrence_degree_le H ω) hHdeg
      simpa using hRdeg
    · intro k hk
      have hkH : k ∈ Set.Icc 1 (n - 1) := by
        rw [Finset.mem_Icc] at hk
        rw [Set.mem_Icc]
        omega
      have hk1H : k + 1 ∈ Set.Icc 1 (n - 1) := by
        rw [Finset.mem_Icc] at hk
        rw [Set.mem_Icc]
        omega
      rw [recurrencePoly_eval]
      have hx : ((k : ℂ) + 1) = ((k + 1 : ℕ) : ℂ) := by norm_num
      rw [hx, hH_eval (k + 1) hk1H, hH_eval k hkH]
      rw [hstep k]
      ring
  have hHzero : H = 0 := recurrence_zero_of_eq_zero H hω hRzero
  have h1mem : (1 : ℕ) ∈ Set.Icc 1 (n - 1) := by
    rw [Set.mem_Icc]
    omega
  have hH1 := hH_eval 1 h1mem
  have hH1zero : Polynomial.eval ((1 : ℕ) : ℂ) H = 0 := by
    rw [hHzero]
    simp
  rw [hH1] at hH1zero
  have hnonzero :
      z * Complex.exp (Complex.I * 2 * Real.pi * (1 : ℕ) / n) * (ω - 1) ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero hz (Complex.exp_ne_zero _)) (sub_ne_zero.mpr hω)
  exact hnonzero hH1zero

end
