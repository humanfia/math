import Mathlib

private def distMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => |(i : ℝ) - (j : ℝ)|

private def rowStep (m : ℕ) : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ :=
  fun i j => if i = 0 then (j : ℝ) else if (j : ℕ) < (i : ℕ) then 1 else -1

private def bordered (m : ℕ) : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ :=
  fun i j =>
    if i = 0 then
      if j = 0 then 0 else 1
    else if j = 0 then 1
    else if i = j then -2 else 0

private def zeroSuccEquiv (m : ℕ) : Unit ⊕ Fin (m + 1) ≃ Fin (m + 2) where
  toFun
    | Sum.inl _ => 0
    | Sum.inr i => i.succ
  invFun i := if h : i = 0 then Sum.inl () else Sum.inr (i.pred h)
  left_inv x := by
    cases x with
    | inl u => cases u; simp
    | inr i => simp [Fin.succ_ne_zero]
  right_inv i := by
    by_cases h : i = 0
    · subst i
      simp
    · simp [h]

private lemma det_dist_eq_rowStep (m : ℕ) :
    (distMatrix (m + 2)).det = (rowStep m).det := by
  refine Matrix.det_eq_of_forall_row_eq_smul_add_pred (fun _ : Fin (m + 1) => (1 : ℝ)) ?_ ?_
  · intro j
    simp [distMatrix, rowStep, abs_of_nonneg]
  · intro i j
    have hne : (i.succ : Fin (m + 2)) ≠ 0 := Fin.succ_ne_zero i
    simp [distMatrix, rowStep, hne]
    by_cases h : (j : ℕ) ≤ (i : ℕ)
    · have h0 : 0 ≤ (i : ℝ) - (j : ℝ) := sub_nonneg.mpr (by exact_mod_cast h)
      have h1 : 0 ≤ (i : ℝ) + 1 - (j : ℝ) := by nlinarith
      simp [h, abs_of_nonneg h0, abs_of_nonneg h1]
      ring
    · have hij : (i : ℕ) < (j : ℕ) := Nat.lt_of_not_ge h
      have hsij : (i : ℕ) + 1 ≤ (j : ℕ) := Nat.succ_le_iff.mpr hij
      have h0 : (i : ℝ) - (j : ℝ) ≤ 0 :=
        sub_nonpos.mpr (by exact_mod_cast (Nat.le_of_lt hij))
      have h1 : (i : ℝ) + 1 - (j : ℝ) ≤ 0 := sub_nonpos.mpr (by exact_mod_cast hsij)
      simp [h, abs_of_nonpos h0, abs_of_nonpos h1]
      ring

private lemma det_rowStep_eq_bordered (m : ℕ) :
    (rowStep m).det = (bordered m).det := by
  refine Matrix.det_eq_of_forall_col_eq_smul_add_pred (fun _ : Fin (m + 1) => (1 : ℝ)) ?_ ?_
  · intro i
    by_cases hi : i = 0
    · simp [rowStep, bordered, hi]
    · have hpos : 0 < (i : ℕ) := Fin.pos_iff_ne_zero.mpr hi
      simp [rowStep, bordered, hi, hpos]
  · intro i j
    by_cases hi : i = 0
    · simp [rowStep, bordered, hi]
      ring
    · by_cases hsucc : i = j.succ
      · simp [rowStep, bordered, hsucc]
        norm_num
      · by_cases hlt : (j : ℕ) + 1 < (i : ℕ)
        · have hprev : (j : ℕ) < (i : ℕ) := by omega
          simp [rowStep, bordered, hi, hsucc, hlt, hprev]
        · have hprev : ¬(j : ℕ) < (i : ℕ) := by
            intro hji
            have hval : (i : ℕ) = (j : ℕ) + 1 := by omega
            exact hsucc (Fin.ext hval)
          simp [rowStep, bordered, hi, hsucc, hlt, hprev]

private lemma bordered_reindex (m : ℕ) :
    (bordered m).submatrix (zeroSuccEquiv m) (zeroSuccEquiv m) =
      Matrix.fromBlocks (0 : Matrix Unit Unit ℝ)
        (Matrix.of fun _ (_ : Fin (m + 1)) => (1 : ℝ))
        (Matrix.of fun (_ : Fin (m + 1)) _ => (1 : ℝ))
        (Matrix.diagonal fun _ : Fin (m + 1) => (-2 : ℝ)) := by
  ext i j
  cases i <;> cases j <;> simp [bordered, zeroSuccEquiv, Matrix.diagonal_apply]

private lemma det_bordered (m : ℕ) :
    (bordered m).det = (-1 : ℝ) ^ (m + 1) * (m + 1 : ℝ) * 2 ^ m := by
  rw [← Matrix.det_submatrix_equiv_self (zeroSuccEquiv m) (bordered m)]
  rw [bordered_reindex]
  let k := m + 1
  change (Matrix.fromBlocks (0 : Matrix Unit Unit ℝ)
      (Matrix.of fun _ (_ : Fin k) => (1 : ℝ))
      (Matrix.of fun (_ : Fin k) _ => (1 : ℝ))
      (Matrix.diagonal fun _ : Fin k => (-2 : ℝ))).det =
        (-1 : ℝ) ^ k * ((m : ℝ) + 1) * 2 ^ m
  let invNegTwoFun : Invertible (fun _ : Fin k => (-2 : ℝ)) :=
    { invOf := fun _ => (-1 / 2 : ℝ)
      invOf_mul_self := by ext i; norm_num
      mul_invOf_self := by ext i; norm_num }
  haveI : Invertible (fun _ : Fin k => (-2 : ℝ)) := invNegTwoFun
  haveI : Invertible (Matrix.diagonal fun _ : Fin k => (-2 : ℝ)) := Matrix.diagonalInvertible _
  have hInv : ⅟(fun _ : Fin k => (-2 : ℝ)) = fun _ : Fin k => (-1 / 2 : ℝ) := by
    exact invOf_eq_right_inv (by ext i; norm_num)
  rw [Matrix.det_fromBlocks₂₂]
  rw [Matrix.invOf_diagonal_eq (fun _ : Fin k => (-2 : ℝ))]
  rw [hInv]
  simp [Matrix.det_diagonal, Matrix.mul_apply, Matrix.diagonal_apply]
  dsimp [k]
  rw [pow_succ, pow_succ]
  have hpow : (-2 : ℝ) ^ m = (-1 : ℝ) ^ m * 2 ^ m := by
    rw [show (-2 : ℝ) = (-1) * 2 by norm_num, mul_pow]
  rw [hpow]
  norm_num [Nat.cast_add]
  ring

private lemma det_dist (m : ℕ) :
    (distMatrix (m + 2)).det = (-1 : ℝ) ^ (m + 1) * (m + 1 : ℝ) * 2 ^ m := by
  rw [det_dist_eq_rowStep, det_rowStep_eq_bordered, det_bordered]

/--
Let $D_n$ be the determinant of the $n$ by $n$ matrix whose value in the $i$th row and $j$th column is $|i-j|$. Show that $D_n = (-1)^{n-1} * (n-1) * (2^{n-2}).$
-/
theorem putnam_1969_a2
(D : (n : ℕ) → Matrix (Fin n) (Fin n) ℝ)
(hD : D = fun (n : ℕ) => λ (i : Fin n) (j : Fin n) => |(i : ℝ) - (j : ℝ)| )
: ∀ n, n ≥ 2 → (D n).det = (-1)^((n : ℤ)-1) * ((n : ℤ)-1) * 2^((n : ℤ)-2) :=
by
  intro n hn
  rcases Nat.exists_eq_add_of_le hn with ⟨m, rfl⟩
  rw [Nat.add_comm 2 m]
  rw [hD]
  have h1 : (((m + 2 : ℕ) : ℤ) - 1) = ((m + 1 : ℕ) : ℤ) := by omega
  have h2 : (((m + 2 : ℕ) : ℤ) - 2) = (m : ℤ) := by omega
  rw [h1, h2, zpow_natCast, zpow_natCast]
  convert det_dist m using 1
  all_goals first
    | rfl
    | (push_cast; ring)
