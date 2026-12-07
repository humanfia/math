import Mathlib

open Topology Filter Nat

abbrev putnam_1992_b5_solution : Prop := False
-- False

private lemma putnam_1992_b5_prod_fin_add_two_eq_factorial_succ_nat (m : ℕ) :
    (∏ i : Fin m, ((i : ℕ) + 2)) = Nat.factorial (m + 1) := by
  calc
    (∏ i : Fin m, ((i : ℕ) + 2)) = ∏ i ∈ Finset.range m, (i + 2) := by
      simpa using (Fin.prod_univ_eq_prod_range (fun i : ℕ => i + 2) m)
    _ = ∏ i ∈ Finset.range m, ((i + 1) + 1) := by
      simp [Nat.add_comm, Nat.add_left_comm]
    _ = ∏ i ∈ Finset.range (m + 1), (i + 1) := by
      rw [Finset.prod_range_succ']
      simp
    _ = Nat.factorial (m + 1) := by
      rw [Nat.factorial_eq_prod_range_add_one]

private lemma putnam_1992_b5_prod_fin_add_two_eq_factorial_succ (m : ℕ) :
    (∏ i : Fin m, ((i : ℚ) + 2)) = (Nat.factorial (m + 1) : ℚ) := by
  norm_num [← putnam_1992_b5_prod_fin_add_two_eq_factorial_succ_nat m]

private lemma putnam_1992_b5_one_add_sum_fin_inv_add_two_eq_harmonic_succ (m : ℕ) :
    (1 : ℚ) + ∑ i : Fin m, (((i : ℚ) + 2)⁻¹) = harmonic (m + 1) := by
  induction m with
  | zero => simp [harmonic_succ]
  | succ m ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_last, Fin.val_castSucc]
      rw [harmonic_succ]
      rw [← ih]
      norm_num
      ring

private lemma putnam_1992_b5_det_eq (m : ℕ) :
    Matrix.det (fun i j : Fin m ↦ ite (i = j) (((i : ℕ) + 3 : ℚ)) 1) =
      (Nat.factorial (m + 1) : ℚ) * harmonic (m + 1) := by
  let d : Fin m → ℚ := fun i ↦ (i : ℚ) + 2
  let A : Matrix (Fin m) (Fin m) ℚ := Matrix.diagonal d
  have hM : (fun i j : Fin m ↦ ite (i = j) (((i : ℕ) + 3 : ℚ)) 1) =
      A + Matrix.replicateCol Unit (fun _ : Fin m ↦ (1 : ℚ)) *
        Matrix.replicateRow Unit (fun _ : Fin m ↦ (1 : ℚ)) := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp [A, d, Matrix.mul_apply]
      ring
    · simp [A, d, Matrix.diagonal, Matrix.mul_apply, hij]
  letI hd : Invertible d := {
    invOf := fun i ↦ (d i)⁻¹
    invOf_mul_self := by
      funext i
      dsimp [d]
      field_simp
    mul_invOf_self := by
      funext i
      dsimp [d]
      field_simp }
  haveI : Invertible A := Matrix.diagonalInvertible d
  have hAunit : IsUnit A.det := by
    dsimp [A]
    rw [Matrix.det_diagonal]
    apply isUnit_iff_ne_zero.mpr
    exact Finset.prod_ne_zero_iff.mpr (by intro i _; dsimp [d]; positivity)
  have hdet := Matrix.det_add_replicateCol_mul_replicateRow (m := Fin m) (α := ℚ)
    (ι := Unit) (A := A) hAunit (fun _ : Fin m ↦ (1 : ℚ)) (fun _ : Fin m ↦ (1 : ℚ))
  rw [hM, hdet]
  have hAdet : A.det = (Nat.factorial (m + 1) : ℚ) := by
    dsimp [A]
    rw [Matrix.det_diagonal]
    simpa [d] using putnam_1992_b5_prod_fin_add_two_eq_factorial_succ m
  have hAinv : A⁻¹ = Matrix.diagonal (fun i : Fin m ↦ ((i : ℚ) + 2)⁻¹) := by
    have hd_inv : (⅟d : Fin m → ℚ) = fun i : Fin m ↦ ((i : ℚ) + 2)⁻¹ := by
      change hd.invOf = _
      rfl
    rw [← Matrix.invOf_eq_nonsing_inv A, Matrix.invOf_diagonal_eq, hd_inv]
  rw [hAdet, hAinv]
  have hinner :
      (1 + ((Matrix.replicateRow Unit (fun _ : Fin m ↦ (1 : ℚ)) *
          Matrix.diagonal (fun i : Fin m ↦ ((i : ℚ) + 2)⁻¹)) *
          Matrix.replicateCol Unit (fun _ : Fin m ↦ (1 : ℚ)))).det = harmonic (m + 1) := by
    rw [Matrix.det_unique]
    simpa [Matrix.mul_apply, Matrix.diagonal] using
      putnam_1992_b5_one_add_sum_fin_inv_add_two_eq_harmonic_succ m
  rw [hinner]

private lemma putnam_1992_b5_det_div_factorial (m : ℕ) :
    Matrix.det (fun i j : Fin m ↦ ite (i = j) (((i : ℕ) + 3 : ℚ)) 1) /
        Nat.factorial (m + 1) = harmonic (m + 1) := by
  rw [putnam_1992_b5_det_eq]
  field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m + 1))]

private lemma putnam_1992_b5_harmonic_not_isBounded :
    ¬ Bornology.IsBounded {x : ℚ | ∃ n ≥ 2, harmonic n = x} := by
  intro hb
  rcases (isBounded_iff_forall_norm_le.mp hb) with ⟨C, hC⟩
  have hlognat : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlarge : ∀ᶠ n : ℕ in atTop, C < Real.log (n : ℝ) ∧ 2 ≤ n :=
    (hlognat.eventually_gt_atTop C).and (Filter.eventually_atTop.mpr ⟨2, fun n hn ↦ hn⟩)
  rcases hlarge.exists with ⟨n, hCn, hn2⟩
  have hmem : harmonic n ∈ {x : ℚ | ∃ n ≥ 2, harmonic n = x} := ⟨n, hn2, rfl⟩
  have hbound := hC (harmonic n) hmem
  have hnorm : ‖harmonic n‖ = (harmonic n : ℝ) := by
    rw [← Rat.norm_cast_real, Real.norm_eq_abs, abs_of_nonneg]
    exact_mod_cast (by unfold harmonic; positivity : 0 ≤ harmonic n)
  have hnpos : 0 < (n : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le (by norm_num : 0 < 2) hn2)
  have hlogmono : Real.log (n : ℝ) ≤ Real.log ((n + 1 : ℕ) : ℝ) := by
    exact Real.log_le_log hnpos (by norm_num)
  have hlogH : Real.log ((n + 1 : ℕ) : ℝ) ≤ (harmonic n : ℝ) :=
    log_add_one_le_harmonic n
  rw [hnorm] at hbound
  linarith

/--
Let $D_n$ denote the value of the $(n-1) \times (n-1)$ determinant
\[
\left[
\begin{array}{cccccc}
3 & 1 & 1 & 1 & \cdots & 1 \\
1 & 4 & 1 & 1 & \cdots & 1 \\
1 & 1 & 5 & 1 & \cdots & 1 \\
1 & 1 & 1 & 6 & \cdots & 1 \\
\vdots & \vdots & \vdots & \vdots & \ddots & \vdots \\
1 & 1 & 1 & 1 & \cdots & n+1
\end{array}
\right].
\]
Is the set $\left\{ \frac{D_n}{n!} \right\}_{n \geq 2}$ bounded?
-/
theorem putnam_1992_b5
  (D : ℕ → ℚ)
  (hD : ∀ n, D n = Matrix.det (fun i j : Fin (n - 1) ↦ ite (i = j) ((i : ℕ) + 3 : ℚ) 1)) :
  putnam_1992_b5_solution ↔ (Bornology.IsBounded {x | ∃ n ≥ 2, D n / factorial n = x}) :=
by
  constructor
  · intro h
    exact False.elim h
  · intro hb
    exact putnam_1992_b5_harmonic_not_isBounded <|
      hb.subset (by
        intro x hx
        rcases hx with ⟨n, hn2, rfl⟩
        refine ⟨n, hn2, ?_⟩
        rw [hD n]
        have hn : n = (n - 1) + 1 := by omega
        have hdiv := putnam_1992_b5_det_div_factorial (n - 1)
        rw [← hn] at hdiv
        exact hdiv)
