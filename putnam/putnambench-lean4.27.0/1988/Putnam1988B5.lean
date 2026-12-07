import Mathlib

open Set Filter Topology Matrix

abbrev putnam_1988_b5_solution : ℕ → ℕ := fun n : ℕ => 2 * n
-- (fun n : ℕ => 2 * n)

private lemma putnam_1988_b5_skew_diag_zero {m : Type*}
    (A : Matrix m m ℝ) (hA : ∀ i j, A i j = -(A j i)) (i : m) :
    A i i = 0 := by
  have h := hA i i
  linarith

private lemma putnam_1988_b5_sum_pair_sub {m : Type*} [Fintype m] [DecidableEq m]
    (i k : m) (x : m → ℝ) :
    (∑ j : m, (((if j = i then (1 : ℝ) else 0) -
      (if j = k then (1 : ℝ) else 0)) * x j)) = x i - x k := by
  classical
  simp_rw [sub_mul]
  rw [Finset.sum_sub_distrib]
  have hi : (∑ j : m, (if j = i then (1 : ℝ) else 0) * x j) = x i := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro b _ hb
      simp [hb]
    · simp
  have hk : (∑ j : m, (if j = k then (1 : ℝ) else 0) * x j) = x k := by
    rw [Finset.sum_eq_single k]
    · simp
    · intro b _ hb
      simp [hb]
    · simp
  rw [hi, hk]

private lemma putnam_1988_b5_sum_pair_sub_rev {m : Type*} [Fintype m] [DecidableEq m]
    (i k : m) (x : m → ℝ) :
    (∑ j : m, (((if j = k then (1 : ℝ) else 0) -
      (if j = i then (1 : ℝ) else 0)) * x j)) = x k - x i := by
  exact putnam_1988_b5_sum_pair_sub k i x

private lemma putnam_1988_b5_row_add_n_coeff
    (n a : ℕ) (hn : 0 < n) (ha : a ≤ n)
    (Mn : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℝ)
    (Mnskewsymm : ∀ i j, Mn i j = -(Mn j i))
    (hMn1 : ∀ i j, (1 ≤ (i.1 : ℤ) - j.1 ∧ (i.1 : ℤ) - j.1 ≤ n) →
      Mn i j = 1)
    (hMnn1 : ∀ i j, (i.1 : ℤ) - j.1 > n → Mn i j = -1)
    (j : Fin (2 * n + 1)) :
    let i : Fin (2 * n + 1) := ⟨a, by omega⟩
    let k : Fin (2 * n + 1) := ⟨a + n, by omega⟩
    Mn i j + Mn k j =
      (if j = i then (1 : ℝ) else 0) - (if j = k then (1 : ℝ) else 0) := by
  classical
  intro i k
  by_cases hji : j = i
  · subst j
    have hdiag : Mn i i = 0 := putnam_1988_b5_skew_diag_zero Mn Mnskewsymm i
    have hk : Mn k i = 1 := hMn1 k i (by
      dsimp [i, k]
      constructor <;> omega)
    have hik : i ≠ k := by
      intro h
      have := congrArg Fin.val h
      dsimp [i, k] at this
      omega
    simp [hdiag, hk, hik]
  · by_cases hjk : j = k
    · subst j
      have hdiag : Mn k k = 0 := putnam_1988_b5_skew_diag_zero Mn Mnskewsymm k
      have hki : Mn k i = 1 := hMn1 k i (by
        dsimp [i, k]
        constructor <;> omega)
      have hik_entry : Mn i k = -1 := by
        rw [Mnskewsymm i k, hki]
      simp [hji, hdiag, hik_entry]
    · have hne_i_val : j.1 ≠ a := by
        intro hj
        exact hji (Fin.ext (by simpa [i] using hj))
      have hne_k_val : j.1 ≠ a + n := by
        intro hj
        exact hjk (Fin.ext (by simpa [k] using hj))
      by_cases hlt : j.1 < a
      · have hi : Mn i j = 1 := hMn1 i j (by
          dsimp [i]
          constructor <;> omega)
        have hk : Mn k j = -1 := hMnn1 k j (by
          dsimp [k]
          omega)
        simp [hji, hjk, hi, hk]
      · have hgt_a : a < j.1 := by omega
        by_cases hlt2 : j.1 < a + n
        · have hji_entry : Mn j i = 1 := hMn1 j i (by
            dsimp [i]
            constructor <;> omega)
          have hi : Mn i j = -1 := by
            rw [Mnskewsymm i j, hji_entry]
          have hk : Mn k j = 1 := hMn1 k j (by
            dsimp [k]
            constructor <;> omega)
          simp [hji, hjk, hi, hk]
        · have hgt_k : a + n < j.1 := by omega
          have hji_entry : Mn j i = -1 := hMnn1 j i (by
            dsimp [i]
            omega)
          have hi : Mn i j = 1 := by
            rw [Mnskewsymm i j, hji_entry]
            norm_num
          have hjk_entry : Mn j k = 1 := hMn1 j k (by
            dsimp [k]
            constructor <;> omega)
          have hk : Mn k j = -1 := by
            rw [Mnskewsymm k j, hjk_entry]
          simp [hji, hjk, hi, hk]

private lemma putnam_1988_b5_row_add_np1_coeff
    (n a : ℕ) (hn : 0 < n) (ha : a < n)
    (Mn : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℝ)
    (Mnskewsymm : ∀ i j, Mn i j = -(Mn j i))
    (hMn1 : ∀ i j, (1 ≤ (i.1 : ℤ) - j.1 ∧ (i.1 : ℤ) - j.1 ≤ n) →
      Mn i j = 1)
    (hMnn1 : ∀ i j, (i.1 : ℤ) - j.1 > n → Mn i j = -1)
    (j : Fin (2 * n + 1)) :
    let i : Fin (2 * n + 1) := ⟨a, by omega⟩
    let k : Fin (2 * n + 1) := ⟨a + n + 1, by omega⟩
    Mn i j + Mn k j =
      (if j = k then (1 : ℝ) else 0) - (if j = i then (1 : ℝ) else 0) := by
  classical
  intro i k
  by_cases hji : j = i
  · subst j
    have hdiag : Mn i i = 0 := putnam_1988_b5_skew_diag_zero Mn Mnskewsymm i
    have hk : Mn k i = -1 := hMnn1 k i (by
      dsimp [i, k]
      omega)
    have hik : i ≠ k := by
      intro h
      have := congrArg Fin.val h
      dsimp [i, k] at this
      omega
    simp [hdiag, hk, hik]
  · by_cases hjk : j = k
    · subst j
      have hdiag : Mn k k = 0 := putnam_1988_b5_skew_diag_zero Mn Mnskewsymm k
      have hki_entry : Mn k i = -1 := hMnn1 k i (by
        dsimp [i, k]
        omega)
      have hik_entry : Mn i k = 1 := by
        rw [Mnskewsymm i k, hki_entry]
        norm_num
      simp [hji, hdiag, hik_entry]
    · have hne_i_val : j.1 ≠ a := by
        intro hj
        exact hji (Fin.ext (by simpa [i] using hj))
      have hne_k_val : j.1 ≠ a + n + 1 := by
        intro hj
        exact hjk (Fin.ext (by simpa [k] using hj))
      by_cases hlt : j.1 < a
      · have hi : Mn i j = 1 := hMn1 i j (by
          dsimp [i]
          constructor <;> omega)
        have hk : Mn k j = -1 := hMnn1 k j (by
          dsimp [k]
          omega)
        simp [hji, hjk, hi, hk]
      · have hgt_a : a < j.1 := by omega
        by_cases hlt2 : j.1 < a + n + 1
        · have hji_entry : Mn j i = 1 := hMn1 j i (by
            dsimp [i]
            constructor <;> omega)
          have hi : Mn i j = -1 := by
            rw [Mnskewsymm i j, hji_entry]
          have hk : Mn k j = 1 := hMn1 k j (by
            dsimp [k]
            constructor <;> omega)
          simp [hji, hjk, hi, hk]
        · have hgt_k : a + n + 1 < j.1 := by omega
          have hji_entry : Mn j i = -1 := hMnn1 j i (by
            dsimp [i]
            omega)
          have hi : Mn i j = 1 := by
            rw [Mnskewsymm i j, hji_entry]
            norm_num
          have hjk_entry : Mn j k = 1 := hMn1 j k (by
            dsimp [k]
            constructor <;> omega)
          have hk : Mn k j = -1 := by
            rw [Mnskewsymm k j, hjk_entry]
          simp [hji, hjk, hi, hk]

private lemma putnam_1988_b5_ker_le_span
    (n : ℕ) (hn : 0 < n)
    (Mn : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℝ)
    (Mnskewsymm : ∀ i j, Mn i j = -(Mn j i))
    (hMn1 : ∀ i j, (1 ≤ (i.1 : ℤ) - j.1 ∧ (i.1 : ℤ) - j.1 ≤ n) →
      Mn i j = 1)
    (hMnn1 : ∀ i j, (i.1 : ℤ) - j.1 > n → Mn i j = -1) :
    LinearMap.ker Mn.mulVecLin ≤
      Submodule.span ℝ ({(fun _ : Fin (2 * n + 1) => (1 : ℝ))} :
        Set (Fin (2 * n + 1) → ℝ)) := by
  classical
  intro x hx
  have hxzero : Mn *ᵥ x = 0 := by
    simpa [LinearMap.mem_ker, Matrix.mulVecLin_apply] using hx
  have row_zero (i : Fin (2 * n + 1)) :
      (∑ j : Fin (2 * n + 1), Mn i j * x j) = 0 := by
    have := congr_fun hxzero i
    simpa [Matrix.mulVec, dotProduct] using this
  have row_pair_zero (i k : Fin (2 * n + 1)) :
      (∑ j : Fin (2 * n + 1), (Mn i j + Mn k j) * x j) = 0 := by
    calc
      (∑ j : Fin (2 * n + 1), (Mn i j + Mn k j) * x j)
          = (∑ j : Fin (2 * n + 1), Mn i j * x j) +
              (∑ j : Fin (2 * n + 1), Mn k j * x j) := by
            simp [add_mul, Finset.sum_add_distrib]
      _ = 0 := by rw [row_zero i, row_zero k, zero_add]
  have eq_n : ∀ a (ha : a ≤ n),
      x (⟨a, by omega⟩ : Fin (2 * n + 1)) =
        x (⟨a + n, by omega⟩ : Fin (2 * n + 1)) := by
    intro a ha
    let i : Fin (2 * n + 1) := ⟨a, by omega⟩
    let k : Fin (2 * n + 1) := ⟨a + n, by omega⟩
    have hsum := row_pair_zero i k
    have hcoeff :
        (∑ j : Fin (2 * n + 1), (Mn i j + Mn k j) * x j) = x i - x k := by
      calc
        (∑ j : Fin (2 * n + 1), (Mn i j + Mn k j) * x j)
            = ∑ j : Fin (2 * n + 1),
                (((if j = i then (1 : ℝ) else 0) -
                  (if j = k then (1 : ℝ) else 0)) * x j) := by
              apply Finset.sum_congr rfl
              intro j _
              rw [putnam_1988_b5_row_add_n_coeff n a hn ha Mn Mnskewsymm hMn1 hMnn1 j]
        _ = x i - x k := putnam_1988_b5_sum_pair_sub i k x
    rw [hcoeff] at hsum
    dsimp [i, k] at hsum ⊢
    linarith
  have eq_np1 : ∀ a (ha : a < n),
      x (⟨a, by omega⟩ : Fin (2 * n + 1)) =
        x (⟨a + n + 1, by omega⟩ : Fin (2 * n + 1)) := by
    intro a ha
    let i : Fin (2 * n + 1) := ⟨a, by omega⟩
    let k : Fin (2 * n + 1) := ⟨a + n + 1, by omega⟩
    have hsum := row_pair_zero i k
    have hcoeff :
        (∑ j : Fin (2 * n + 1), (Mn i j + Mn k j) * x j) = x k - x i := by
      calc
        (∑ j : Fin (2 * n + 1), (Mn i j + Mn k j) * x j)
            = ∑ j : Fin (2 * n + 1),
                (((if j = k then (1 : ℝ) else 0) -
                  (if j = i then (1 : ℝ) else 0)) * x j) := by
              apply Finset.sum_congr rfl
              intro j _
              rw [putnam_1988_b5_row_add_np1_coeff n a hn ha Mn Mnskewsymm hMn1 hMnn1 j]
        _ = x k - x i := putnam_1988_b5_sum_pair_sub_rev i k x
    rw [hcoeff] at hsum
    dsimp [i, k] at hsum ⊢
    linarith
  have adj_second : ∀ a (ha : a < n),
      x (⟨a + n, by omega⟩ : Fin (2 * n + 1)) =
        x (⟨a + n + 1, by omega⟩ : Fin (2 * n + 1)) := by
    intro a ha
    exact (eq_n a ha.le).symm.trans (eq_np1 a ha)
  have second_eq : ∀ b (hb : b ≤ n),
      x (⟨n + b, by omega⟩ : Fin (2 * n + 1)) =
        x (⟨n, by omega⟩ : Fin (2 * n + 1)) := by
    intro b hb
    induction b with
    | zero =>
        simp
    | succ b ih =>
        have hb_lt : b < n := Nat.lt_of_succ_le hb
        have hadj := adj_second b hb_lt
        calc
          x (⟨n + (b + 1), by omega⟩ : Fin (2 * n + 1))
              = x (⟨b + n + 1, by omega⟩ : Fin (2 * n + 1)) := by
                apply congrArg x
                apply Fin.ext
                simp
                omega
          _ = x (⟨b + n, by omega⟩ : Fin (2 * n + 1)) := hadj.symm
          _ = x (⟨n + b, by omega⟩ : Fin (2 * n + 1)) := by
                apply congrArg x
                apply Fin.ext
                simp
                omega
          _ = x (⟨n, by omega⟩ : Fin (2 * n + 1)) := ih (Nat.le_of_succ_le hb)
  have all_eq : ∀ j : Fin (2 * n + 1),
      x j = x (⟨n, by omega⟩ : Fin (2 * n + 1)) := by
    intro j
    by_cases hjle : j.1 ≤ n
    · have hrel := eq_n j.1 hjle
      calc
        x j = x (⟨j.1, j.2⟩ : Fin (2 * n + 1)) := rfl
        _ = x (⟨j.1, by omega⟩ : Fin (2 * n + 1)) := by
              apply congrArg x
              apply Fin.ext
              simp
        _ = x (⟨j.1 + n, by omega⟩ : Fin (2 * n + 1)) := hrel
        _ = x (⟨n + j.1, by omega⟩ : Fin (2 * n + 1)) := by
              apply congrArg x
              apply Fin.ext
              simp
              omega
        _ = x (⟨n, by omega⟩ : Fin (2 * n + 1)) := second_eq j.1 hjle
    · have hjgt : n < j.1 := by omega
      let b := j.1 - n
      have hb_le : b ≤ n := by
        dsimp [b]
        omega
      calc
        x j = x (⟨n + b, by omega⟩ : Fin (2 * n + 1)) := by
              apply congrArg x
              apply Fin.ext
              simp [b]
              omega
        _ = x (⟨n, by omega⟩ : Fin (2 * n + 1)) := second_eq b hb_le
  refine Submodule.mem_span_singleton.mpr ⟨x (⟨n, by omega⟩ : Fin (2 * n + 1)), ?_⟩
  ext j
  simp [all_eq j]

private lemma putnam_1988_b5_det_zero
    (n : ℕ)
    (Mn : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℝ)
    (Mnskewsymm : ∀ i j, Mn i j = -(Mn j i)) :
    Mn.det = 0 := by
  have htranspose : Mnᵀ = -Mn := by
    ext i j
    exact Mnskewsymm j i
  have hpow : ((-1 : ℝ) ^ Fintype.card (Fin (2 * n + 1))) = -1 := by
    have hodd : Odd (Fintype.card (Fin (2 * n + 1))) := by
      rw [Fintype.card_fin]
      exact ⟨n, by ring⟩
    simpa using hodd.neg_one_pow (α := ℝ)
  have hdet_neg : Mn.det = -Mn.det := by
    calc
      Mn.det = Mnᵀ.det := (Matrix.det_transpose Mn).symm
      _ = (-Mn).det := by rw [htranspose]
      _ = (-1 : ℝ) ^ Fintype.card (Fin (2 * n + 1)) * Mn.det := Matrix.det_neg Mn
      _ = -Mn.det := by rw [hpow]; ring
  linarith
/--
For positive integers $n$, let $M_n$ be the $2n+1$ by $2n+1$ skew-symmetric matrix for which each entry in the first $n$ subdiagonals below the main diagonal is $1$ and each of the remaining entries below the main diagonal is $-1$. Find, with proof, the rank of $M_n$. (According to one definition, the rank of a matrix is the largest $k$ such that there is a $k \times k$ submatrix with nonzero determinant.) One may note that
\begin{align*}
M_1&=\begin{pmatrix} 0 & -1 & 1 \\ 1 & 0 & -1 \\ -1 & 1 & 0 \end{pmatrix} \\
M_2&=\begin{pmatrix} 0 & -1 & -1 & 1 & 1 \\ 1 & 0 & -1 & -1 & 1 \\ 1 & 1 & 0 & -1 & -1 \\ -1 & 1 & 1 & 0 & -1 \\ -1 & -1 & 1 & 1 & 0 \end{pmatrix}.
\end{align*}
-/
theorem putnam_1988_b5
    (n : ℕ) (hn : n > 0)
    (Mn : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℝ)
    (Mnskewsymm : ∀ i j, Mn i j = -(Mn j i))
    (hMn1 : ∀ i j, (1 ≤ (i.1 : ℤ) - j.1 ∧ (i.1 : ℤ) - j.1 ≤ n) → Mn i j = 1)
    (hMnn1 : ∀ i j, (i.1 : ℤ) - j.1 > n → Mn i j = -1) :
    Mn.rank = putnam_1988_b5_solution n :=
  by
  classical
  have hker_le := putnam_1988_b5_ker_le_span n hn Mn Mnskewsymm hMn1 hMnn1
  let oneVec : Fin (2 * n + 1) → ℝ := fun _ => 1
  have hone_ne : oneVec ≠ 0 := by
    intro h
    have := congr_fun h (0 : Fin (2 * n + 1))
    norm_num [oneVec] at this
  have hker_fin_le :
      Module.finrank ℝ (LinearMap.ker Mn.mulVecLin) ≤ 1 := by
    have hspan_fin : Module.finrank ℝ (Submodule.span ℝ ({oneVec} :
        Set (Fin (2 * n + 1) → ℝ))) = 1 := by
      simpa [oneVec] using finrank_span_singleton (K := ℝ) (v := oneVec) hone_ne
    exact (Submodule.finrank_mono hker_le).trans_eq hspan_fin
  have hdet0 : Mn.det = 0 := putnam_1988_b5_det_zero n Mn Mnskewsymm
  obtain ⟨v, hv_ne, hv_zero⟩ := (Matrix.exists_mulVec_eq_zero_iff (M := Mn)).2 hdet0
  have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker Mn.mulVecLin) := by
    rw [Module.finrank_pos_iff_exists_ne_zero]
    exact ⟨⟨v, by simpa [LinearMap.mem_ker, Matrix.mulVecLin_apply] using hv_zero⟩, by
      intro h
      apply hv_ne
      exact congrArg Subtype.val h⟩
  have hker_fin : Module.finrank ℝ (LinearMap.ker Mn.mulVecLin) = 1 := by
    exact le_antisymm hker_fin_le (Nat.succ_le_iff.mpr hker_pos)
  have hrn := LinearMap.finrank_range_add_finrank_ker Mn.mulVecLin
  have hrn' : Mn.rank + 1 = 2 * n + 1 := by
    simpa [Matrix.rank, hker_fin, Module.finrank_fin_fun] using hrn
  dsimp [putnam_1988_b5_solution]
  omega
