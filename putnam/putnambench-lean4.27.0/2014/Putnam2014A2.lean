import Mathlib

open Topology Filter Nat

noncomputable abbrev putnam_2014_a2_solution : ℕ → ℝ :=
  fun n : ℕ => (-1 : ℝ) ^ (n - 1) / (((n - 1).factorial : ℝ) * (n.factorial : ℝ))
-- (fun n : ℕ => (-1) ^ (n - 1) / ((n - 1)! * (n)!))

private def putnam_2014_a2_rowDiff (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => if i = j then 1 else if j.1 + 1 = i.1 then -1 else 0

private def putnam_2014_a2_finPredSame {n : ℕ} (i : Fin n) (_hi : 0 < i.1) : Fin n :=
  ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩

private lemma putnam_2014_a2_rowDiff_det (n : ℕ) :
    (putnam_2014_a2_rowDiff n).det = 1 := by
  rw [Matrix.det_of_lowerTriangular (putnam_2014_a2_rowDiff n)]
  · simp [putnam_2014_a2_rowDiff]
  · intro i j hij
    have hlt : i < j := hij
    have hne : i ≠ j := ne_of_lt hlt
    have hpred : j.1 + 1 ≠ i.1 := by omega
    simp [putnam_2014_a2_rowDiff, hne, hpred]

private lemma putnam_2014_a2_rowDiff_mul_apply_zero {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) (hi : i.1 = 0) :
    (putnam_2014_a2_rowDiff n * A) i j = A i j := by
  rw [Matrix.mul_apply]
  calc
    (∑ x : Fin n, putnam_2014_a2_rowDiff n i x * A x j)
        = ∑ x : Fin n, (if x = i then A i j else 0) := by
            apply Finset.sum_congr rfl
            intro x _hx
            by_cases hxi : x = i
            · subst x
              simp [putnam_2014_a2_rowDiff]
            · have hix : i ≠ x := fun h => hxi h.symm
              have hxval : x.1 + 1 ≠ i.1 := by omega
              simp [putnam_2014_a2_rowDiff, hix, hxi, hxval]
      _ = A i j := by simp

private lemma putnam_2014_a2_rowDiff_mul_apply_pos {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) (hi : 0 < i.1) :
    (putnam_2014_a2_rowDiff n * A) i j =
      A i j - A (putnam_2014_a2_finPredSame i hi) j := by
  rw [Matrix.mul_apply]
  let p := putnam_2014_a2_finPredSame i hi
  have hp_val : p.1 + 1 = i.1 := by
    dsimp [p, putnam_2014_a2_finPredSame]
    omega
  have hpi : p ≠ i := by
    intro h
    have : p.1 = i.1 := congrArg Fin.val h
    omega
  calc
    (∑ x : Fin n, putnam_2014_a2_rowDiff n i x * A x j)
        = ∑ x : Fin n, (if x = i then A i j else if x = p then -A p j else 0) := by
            apply Finset.sum_congr rfl
            intro x _hx
            by_cases hxi : x = i
            · subst x
              simp [putnam_2014_a2_rowDiff]
            · by_cases hxp : x = p
              · subst x
                simp [putnam_2014_a2_rowDiff, hpi, hpi.symm, hp_val]
              · have hix : i ≠ x := fun h => hxi h.symm
                have hxval : x.1 + 1 ≠ i.1 := by
                  intro hxv
                  apply hxp
                  ext
                  dsimp [p, putnam_2014_a2_finPredSame]
                  omega
                simp [putnam_2014_a2_rowDiff, hix, hxi, hxp, hxval]
      _ = A i j + (-A p j) := by
            calc
              (∑ x : Fin n, if x = i then A i j else if x = p then -A p j else 0)
                  = ∑ x : Fin n,
                      ((if x = i then A i j else 0) + (if x = p then -A p j else 0)) := by
                        apply Finset.sum_congr rfl
                        intro x _hx
                        by_cases hxi : x = i
                        · simp [hxi, hpi.symm]
                        · simp [hxi]
                _ = (∑ x : Fin n, if x = i then A i j else 0) +
                    (∑ x : Fin n, if x = p then -A p j else 0) := by
                      exact Finset.sum_add_distrib
                _ = A i j + (-A p j) := by simp
      _ = A i j - A p j := by ring

private lemma putnam_2014_a2_prod_range_add_two_eq_factorial_succ (m : ℕ) :
    (∏ k ∈ Finset.range m, (k + 2)) = (m + 1).factorial := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [Finset.prod_range_succ, ih]
      rw [Nat.factorial_succ (m + 1)]
      ring

private lemma putnam_2014_a2_diag_prod_formula (m : ℕ) :
    (∏ k : Fin m, ((-1 : ℝ) /
      (((k.1 + 1 : ℕ) : ℝ) * ((k.1 + 2 : ℕ) : ℝ)))) =
      (-1 : ℝ) ^ m / ((m.factorial : ℝ) * ((m + 1).factorial : ℝ)) := by
  have h := Fin.prod_univ_eq_prod_range
    (fun x : ℕ => ((-1 : ℝ) / (((x + 1 : ℕ) : ℝ) * ((x + 2 : ℕ) : ℝ)))) m
  rw [h]
  rw [Finset.prod_div_distrib]
  rw [Finset.prod_const]
  rw [Finset.prod_mul_distrib]
  have h1 : (∏ x ∈ Finset.range m, (((x + 1 : ℕ) : ℝ))) = (m.factorial : ℝ) := by
    norm_cast
    exact Finset.prod_range_add_one_eq_factorial m
  have h2 : (∏ x ∈ Finset.range m, (((x + 2 : ℕ) : ℝ))) =
      ((m + 1).factorial : ℝ) := by
    norm_cast
    exact putnam_2014_a2_prod_range_add_two_eq_factorial_succ m
  rw [h1, h2]
  simp

/--
Let $A$ be the $n \times n$ matrix whose entry in the $i$-th row and $j$-th column is $\frac{1}{\min(i,j)}$ for $1 \leq i,j \leq n$. Compute $\det(A)$.
-/
theorem putnam_2014_a2
(n : ℕ)
(A : Matrix (Fin n) (Fin n) ℝ)
(npos : n > 0)
(hA : ∀ i j : Fin n, A i j = 1 / min (i.1 + 1 : ℚ) (j.1 + 1))
: A.det = putnam_2014_a2_solution n :=
by
  classical
  rcases n with _ | m
  · omega
  · have hdet_row : (putnam_2014_a2_rowDiff (m + 1) * A).det = A.det := by
      simp [putnam_2014_a2_rowDiff_det, Matrix.det_mul]
    have hupper : (putnam_2014_a2_rowDiff (m + 1) * A).BlockTriangular id := by
      intro i j hij
      have hijNat : j.1 < i.1 := hij
      have hi_ne_zero : i.1 ≠ 0 := by omega
      have hi_pos : 0 < i.1 := Nat.pos_of_ne_zero hi_ne_zero
      let p := putnam_2014_a2_finPredSame i hi_pos
      have hp_val : p.1 + 1 = i.1 := by
        dsimp [p, putnam_2014_a2_finPredSame]
        omega
      rw [putnam_2014_a2_rowDiff_mul_apply_pos A i j hi_pos]
      have hmin_i : min (i.1 + 1 : ℚ) (j.1 + 1) = (j.1 + 1 : ℚ) := by
        rw [min_eq_right]
        exact_mod_cast Nat.succ_le_succ (Nat.le_of_lt hijNat)
      have hmin_p : min (p.1 + 1 : ℚ) (j.1 + 1) = (j.1 + 1 : ℚ) := by
        rw [min_eq_right]
        have hle : j.1 + 1 ≤ p.1 + 1 := by omega
        exact_mod_cast hle
      rw [hA i j, hA p j, hmin_i, hmin_p]
      ring
    calc
      A.det = (putnam_2014_a2_rowDiff (m + 1) * A).det := hdet_row.symm
      _ = ∏ i : Fin (m + 1), (putnam_2014_a2_rowDiff (m + 1) * A) i i :=
        Matrix.det_of_upperTriangular hupper
      _ = putnam_2014_a2_solution (m + 1) := by
        rw [Fin.prod_univ_succ]
        have hzero : (putnam_2014_a2_rowDiff (m + 1) * A) 0 0 = 1 := by
          rw [putnam_2014_a2_rowDiff_mul_apply_zero A 0 0 rfl]
          rw [hA 0 0]
          norm_num
        rw [hzero, one_mul]
        have hsucc :
            (∏ i : Fin m, (putnam_2014_a2_rowDiff (m + 1) * A) i.succ i.succ) =
              ∏ i : Fin m,
                ((-1 : ℝ) / (((i.1 + 1 : ℕ) : ℝ) * ((i.1 + 2 : ℕ) : ℝ))) := by
          apply Finset.prod_congr rfl
          intro i _hi
          have hpos : 0 < (i.succ : Fin (m + 1)).1 := by simp [Fin.val_succ]
          let p := putnam_2014_a2_finPredSame i.succ hpos
          rw [putnam_2014_a2_rowDiff_mul_apply_pos A i.succ i.succ hpos]
          have hdiag : A i.succ i.succ = (1 : ℝ) / ((i.1 + 2 : ℕ) : ℝ) := by
            rw [hA]
            norm_num [Fin.val_succ]
            ring_nf
          have hpred : A p i.succ = (1 : ℝ) / ((i.1 + 1 : ℕ) : ℝ) := by
            rw [hA]
            dsimp [p, putnam_2014_a2_finPredSame]
            norm_num [Fin.val_succ]
          rw [hdiag, hpred]
          field_simp [Nat.cast_add_one_ne_zero,
            show (((i.1 + 2 : ℕ) : ℝ) ≠ 0) by positivity]
          norm_num [Nat.cast_add]
        rw [hsucc, putnam_2014_a2_diag_prod_formula]
        simp [putnam_2014_a2_solution]
