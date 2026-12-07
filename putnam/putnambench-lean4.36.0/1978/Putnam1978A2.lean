import Mathlib

private lemma putnam_1978_a2_det_update_last_single_eq_submatrix_det {n : ℕ}
    (M : Matrix (Fin n.succ) (Fin n.succ) ℝ) :
    (M.updateRow (Fin.last n) (Pi.single (Fin.last n) (1 : ℝ))).det =
      (M.submatrix Fin.castSucc Fin.castSucc).det := by
  rw [Matrix.det_succ_row _ (Fin.last n)]
  rw [Finset.sum_eq_single (Fin.last n)]
  · simp [Fin.succAbove_last]
    congr 1
    ext i j
    simp [Fin.castSucc_ne_last]
  · intro b _ hb
    simp [Pi.single_eq_of_ne hb]
  · intro h
    simp at h

private lemma putnam_1978_a2_det_update_last_one_eq_prod {n : ℕ} {a b : ℝ}
    {c : Fin n.succ → ℝ} {A : Matrix (Fin n.succ) (Fin n.succ) ℝ}
    (hA : A = fun i j ↦ ite (i < j) a (ite (i > j) b (c i))) :
    (A.updateRow (Fin.last n) (fun _ ↦ (1 : ℝ))).det =
      ∏ i : Fin n, (c i.castSucc - a) := by
  let S : Matrix (Fin n.succ) (Fin n.succ) ℝ :=
    A.updateRow (Fin.last n) (fun _ ↦ (1 : ℝ))
  let B : Matrix (Fin n.succ) (Fin n.succ) ℝ :=
    fun i j ↦ if i = Fin.last n then 1 else A i j - a
  let coeff : Fin n.succ → ℝ := fun i ↦ if i = Fin.last n then 0 else a
  have hSdetB : S.det = B.det := by
    apply Matrix.det_eq_of_forall_row_eq_smul_add_const coeff (Fin.last n)
    · simp [coeff]
    · intro i j
      by_cases hi : i = Fin.last n
      · simp [S, B, coeff, hi]
      · simp [S, B, coeff, hi]
  have htri : B.BlockTriangular OrderDual.toDual := by
    intro i j hij
    change i < j at hij
    have hi : i ≠ Fin.last n := Fin.ne_last_of_lt hij
    simp [B, hi, hA, hij]
  calc
    (A.updateRow (Fin.last n) (fun _ ↦ (1 : ℝ))).det = S.det := rfl
    _ = B.det := hSdetB
    _ = ∏ i : Fin n.succ, B i i := Matrix.det_of_lowerTriangular B htri
    _ = ∏ i : Fin n, (c i.castSucc - a) := by
      rw [Fin.prod_univ_castSucc]
      simp [B, hA, Fin.castSucc_ne_last]

private theorem putnam_1978_a2_aux
    (n : ℕ)
    (a b : ℝ)
    (hab : a ≠ b)
    (c : Fin n → ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A = fun i j ↦ ite (i < j) a (ite (i > j) b (c i)))
    (p : ℝ → ℝ)
    (hp : p = fun x ↦ ∏ i : Fin n, (c i - x)) :
    A.det = ((b * p a - a * p b) / (b - a)) := by
  induction n generalizing p with
  | zero =>
      have hden : b - a ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
      rw [Matrix.det_isEmpty]
      subst hp
      simp [hden]
  | succ n ih =>
      have hA' : ∀ i j, A i j = ite (i < j) a (ite (i > j) b (c i)) := by
        intro i j; rw [hA]
      let last : Fin n.succ := Fin.last n
      let oneVec : Fin n.succ → ℝ := fun _ ↦ 1
      let lastVec : Fin n.succ → ℝ := Pi.single last 1
      let topc : Fin n → ℝ := fun i ↦ c i.castSucc
      let topA : Matrix (Fin n) (Fin n) ℝ := A.submatrix Fin.castSucc Fin.castSucc
      let topp : ℝ → ℝ := fun x ↦ ∏ i : Fin n, (topc i - x)
      have htopA : topA = fun i j ↦ ite (i < j) a (ite (i > j) b (topc i)) := by
        ext i j
        simp [topA, topc, hA']
      have hih : topA.det = ((b * topp a - a * topp b) / (b - a)) :=
        ih topc topA htopA topp rfl
      have hrow :
          A =
            A.updateRow last
              (b • oneVec + (c last - b) • lastVec) := by
        ext i j
        by_cases hi : i = last
        · subst i
          by_cases hj : j = last
          · simp [last, oneVec, lastVec, hA', hj]
          · have hjlt : j < last := Fin.lt_last_iff_ne_last.mpr hj
            have hnot : ¬ last < j := not_lt.mpr hjlt.le
            simp [last, oneVec, lastVec, hA', hjlt, hnot, hj]
        · simp [last, hi]
      have hsplit :
          A.det =
            b * (A.updateRow last oneVec).det +
              (c last - b) * (A.updateRow last lastVec).det := by
        calc
          A.det =
              (A.updateRow last
                (b • oneVec + (c last - b) • lastVec)).det := by
            exact congrArg Matrix.det hrow
          _ =
              (A.updateRow last (b • oneVec)).det +
                (A.updateRow last ((c last - b) • lastVec)).det := by
            rw [Matrix.det_updateRow_add]
          _ =
              b * (A.updateRow last oneVec).det +
                (c last - b) * (A.updateRow last lastVec).det := by
            rw [Matrix.det_updateRow_smul, Matrix.det_updateRow_smul]
      have hone :
          (A.updateRow last oneVec).det = topp a := by
        simpa [last, oneVec, topp, topc] using
          putnam_1978_a2_det_update_last_one_eq_prod (n := n) (a := a) (b := b) (c := c) hA
      have hsingle :
          (A.updateRow last lastVec).det = topA.det := by
        simpa [last, lastVec, topA] using
          putnam_1978_a2_det_update_last_single_eq_submatrix_det (n := n) A
      have hpa : p a = topp a * (c last - a) := by
        rw [hp]
        change (∏ i : Fin n.succ, (c i - a)) = topp a * (c last - a)
        rw [Fin.prod_univ_castSucc]
      have hpb : p b = topp b * (c last - b) := by
        rw [hp]
        change (∏ i : Fin n.succ, (c i - b)) = topp b * (c last - b)
        rw [Fin.prod_univ_castSucc]
      have hden : b - a ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
      rw [hsplit, hone, hsingle, hih, hpa, hpb]
      field_simp [hden]
      ring

/--
Let $A$ be the real $n \times n$ matrix $(a_{ij})$ where $a_{ij} = a$ for $i < j$, $b \; (\neq a)$ for $i > j$, and $c_i$ for $i = j$. Show that $\det A = \frac{b p(a) - a p(b)}{b - a}$, where $p(x) = \prod_{i=1}^n (c_i - x)$.
-/
theorem putnam_1978_a2
(n : ℕ)
(npos : n > 0)
(a b : ℝ)
(hab : a ≠ b)
(c : Fin n → ℝ)
(A : Matrix (Fin n) (Fin n) ℝ)
(hA : A = fun i j ↦ ite (i < j) a (ite (i > j) b (c i)))
(p : ℝ → ℝ)
(hp : p = fun x ↦ ∏ i : Fin n, (c i - x))
: (A.det = ((b * p a - a * p b) / (b - a))) :=
by
  let _ : n > 0 := npos
  exact putnam_1978_a2_aux n a b hab c A hA p hp
