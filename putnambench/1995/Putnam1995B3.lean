import Mathlib

open Filter Topology Real Nat

private def putnam_1995_b3_idx (n : ℕ) (i j : Fin n) : Fin (n ^ 2) :=
  ⟨i.1 * n + j.1, by
    calc
      i.1 * n + j.1 < i.1 * n + n := Nat.add_lt_add_left j.2 _
      _ = (i.1 + 1) * n := by rw [Nat.succ_mul]
      _ ≤ n * n := Nat.mul_le_mul_right n (Nat.succ_le_of_lt i.2)
      _ = n ^ 2 := by rw [pow_two]
  ⟩

private def putnam_1995_b3_first (n : ℕ) (hn : 0 < n) : Fin (n ^ 2) :=
  ⟨0, pow_pos hn 2⟩

private abbrev putnam_1995_b3_digits (n : ℕ) (hn : 0 < n) :=
  {g : Fin (n ^ 2) → Fin 10 // g (putnam_1995_b3_first n hn) ≠ 0}

private noncomputable def putnam_1995_b3_digitsEquiv (n : ℕ) (hn : 0 < n) :
    {f : ℕ → ℕ // f 0 ≠ 0 ∧ (∀ i : Fin (n ^ 2), f i ≤ 9) ∧ (∀ i ≥ n ^ 2, f i = 0)} ≃
      putnam_1995_b3_digits n hn where
  toFun f :=
    ⟨fun i => ⟨f.1 i, Nat.lt_succ_of_le (f.2.2.1 i)⟩, by
      intro hzero
      have hval : f.1 0 = 0 := by
        simpa [putnam_1995_b3_first] using congrArg Fin.val hzero
      exact f.2.1 hval⟩
  invFun g :=
    ⟨fun k => if h : k < n ^ 2 then (g.1 ⟨k, h⟩).1 else 0, by
      constructor
      · intro hzero
        have hfin : g.1 (putnam_1995_b3_first n hn) = 0 := by
          apply Fin.ext
          simpa [putnam_1995_b3_first, dif_pos (pow_pos hn 2)] using hzero
        exact g.2 hfin
      · constructor
        · intro i
          simp
          omega
        · intro i hi
          simp [dif_neg (not_lt.mpr hi)]⟩
  left_inv f := by
    ext k
    by_cases hk : k < n ^ 2
    · simp [hk]
    · have htail := f.2.2.2 k (not_lt.mp hk)
      simp [hk, htail]
  right_inv g := by
    ext i
    simp [putnam_1995_b3_first]

private def putnam_1995_b3_matrix (n : ℕ) {hn : 0 < n}
    (g : putnam_1995_b3_digits n hn) : Matrix (Fin n) (Fin n) ℤ :=
  fun i j => ((g.1 (putnam_1995_b3_idx n i j) : ℕ) : ℤ)

private lemma putnam_1995_b3_tsum_digits (n : ℕ) (hn : 0 < n) :
    (∑' f : {f : ℕ → ℕ // f 0 ≠ 0 ∧ (∀ i : Fin (n ^ 2), f i ≤ 9) ∧ (∀ i ≥ n ^ 2, f i = 0)},
        Matrix.det ((fun i j : Fin n => (f.1 (i.1 * n + j.1) : ℤ)) : Matrix (Fin n) (Fin n) ℤ))
      = ∑' g : putnam_1995_b3_digits n hn, (putnam_1995_b3_matrix n g).det := by
  calc
    (∑' f : {f : ℕ → ℕ // f 0 ≠ 0 ∧ (∀ i : Fin (n ^ 2), f i ≤ 9) ∧ (∀ i ≥ n ^ 2, f i = 0)},
        Matrix.det ((fun i j : Fin n => (f.1 (i.1 * n + j.1) : ℤ)) : Matrix (Fin n) (Fin n) ℤ))
        = ∑' f : {f : ℕ → ℕ // f 0 ≠ 0 ∧ (∀ i : Fin (n ^ 2), f i ≤ 9) ∧ (∀ i ≥ n ^ 2, f i = 0)},
            (putnam_1995_b3_matrix n (putnam_1995_b3_digitsEquiv n hn f)).det := by
      apply tsum_congr
      intro f
      rfl
    _ = ∑' g : putnam_1995_b3_digits n hn, (putnam_1995_b3_matrix n g).det := by
      exact (putnam_1995_b3_digitsEquiv n hn).tsum_eq
        (fun g : putnam_1995_b3_digits n hn => (putnam_1995_b3_matrix n g).det)

private lemma putnam_1995_b3_sum_one_fixed :
    ∑' g : putnam_1995_b3_digits 1 (by norm_num), (putnam_1995_b3_matrix 1 g).det = 45 := by
  rw [tsum_fintype]
  native_decide

private lemma putnam_1995_b3_sum_one (h1 : 0 < 1) :
    ∑' g : putnam_1995_b3_digits 1 h1, (putnam_1995_b3_matrix 1 g).det = 45 := by
  convert putnam_1995_b3_sum_one_fixed using 2

private lemma putnam_1995_b3_sum_two_fixed :
    ∑' g : putnam_1995_b3_digits 2 (by norm_num), (putnam_1995_b3_matrix 2 g).det =
      10 * (45 : ℤ) ^ 2 := by
  rw [tsum_fintype]
  native_decide

private lemma putnam_1995_b3_sum_two (h2 : 0 < 2) :
    ∑' g : putnam_1995_b3_digits 2 h2, (putnam_1995_b3_matrix 2 g).det =
      10 * (45 : ℤ) ^ 2 := by
  convert putnam_1995_b3_sum_two_fixed using 2

private def putnam_1995_b3_gridEquiv (n : ℕ) : Fin n × Fin n ≃ Fin (n ^ 2) :=
  finProdFinEquiv.trans (finCongr (by rw [pow_two]))

private lemma putnam_1995_b3_gridEquiv_apply (n : ℕ) (i j : Fin n) :
    (putnam_1995_b3_gridEquiv n (i, j) : ℕ) = i.1 * n + j.1 := by
  simp [putnam_1995_b3_gridEquiv, finProdFinEquiv, Nat.mul_comm, Nat.add_comm]

private lemma putnam_1995_b3_gridEquiv_eq_idx (n : ℕ) (i j : Fin n) :
    putnam_1995_b3_gridEquiv n (i, j) = putnam_1995_b3_idx n i j := by
  apply Fin.ext
  simp [putnam_1995_b3_gridEquiv_apply, putnam_1995_b3_idx]

private def putnam_1995_b3_colSwap (n : ℕ) (h3 : 3 ≤ n) : Equiv.Perm (Fin n) :=
  Equiv.swap (⟨1, by omega⟩ : Fin n) (⟨2, by omega⟩ : Fin n)

private lemma putnam_1995_b3_fin_ne {n a b : ℕ} (ha : a < n) (hb : b < n)
    (hab : a ≠ b) : (⟨a, ha⟩ : Fin n) ≠ (⟨b, hb⟩ : Fin n) := by
  intro h
  exact hab (congrArg Fin.val h)

private lemma putnam_1995_b3_fin_zero_ne_one (n : ℕ) (h3 : 3 ≤ n) :
    (⟨0, by omega⟩ : Fin n) ≠ (⟨1, by omega⟩ : Fin n) := by
  exact putnam_1995_b3_fin_ne (by omega) (by omega) (by norm_num)

private lemma putnam_1995_b3_fin_zero_ne_two (n : ℕ) (h3 : 3 ≤ n) :
    (⟨0, by omega⟩ : Fin n) ≠ (⟨2, by omega⟩ : Fin n) := by
  exact putnam_1995_b3_fin_ne (by omega) (by omega) (by norm_num)

private lemma putnam_1995_b3_fin_one_ne_two (n : ℕ) (h3 : 3 ≤ n) :
    (⟨1, by omega⟩ : Fin n) ≠ (⟨2, by omega⟩ : Fin n) := by
  exact putnam_1995_b3_fin_ne (by omega) (by omega) (by norm_num)

private lemma putnam_1995_b3_colSwap_zero (n : ℕ) (h3 : 3 ≤ n) :
    putnam_1995_b3_colSwap n h3 (⟨0, by omega⟩ : Fin n) = (⟨0, by omega⟩ : Fin n) := by
  exact Equiv.swap_apply_of_ne_of_ne
    (putnam_1995_b3_fin_zero_ne_one n h3) (putnam_1995_b3_fin_zero_ne_two n h3)

private def putnam_1995_b3_colSwapIndex (n : ℕ) (h3 : 3 ≤ n) : Equiv.Perm (Fin (n ^ 2)) :=
  (putnam_1995_b3_gridEquiv n).symm.trans
    ((Equiv.prodCongr (Equiv.refl (Fin n)) (putnam_1995_b3_colSwap n h3)).trans
      (putnam_1995_b3_gridEquiv n))

private lemma putnam_1995_b3_colSwapIndex_idx (n : ℕ) (h3 : 3 ≤ n) (i j : Fin n) :
    putnam_1995_b3_colSwapIndex n h3 (putnam_1995_b3_idx n i j) =
      putnam_1995_b3_idx n i (putnam_1995_b3_colSwap n h3 j) := by
  rw [← putnam_1995_b3_gridEquiv_eq_idx n i j,
    ← putnam_1995_b3_gridEquiv_eq_idx n i (putnam_1995_b3_colSwap n h3 j)]
  simp [putnam_1995_b3_colSwapIndex, putnam_1995_b3_gridEquiv]

private lemma putnam_1995_b3_idx_zero_zero (n : ℕ) (hn : 0 < n) :
    putnam_1995_b3_idx n (⟨0, hn⟩ : Fin n) (⟨0, hn⟩ : Fin n) =
      putnam_1995_b3_first n hn := by
  apply Fin.ext
  simp [putnam_1995_b3_idx, putnam_1995_b3_first]

private lemma putnam_1995_b3_colSwapIndex_first (n : ℕ) (hn : 0 < n) (h3 : 3 ≤ n) :
    putnam_1995_b3_colSwapIndex n h3 (putnam_1995_b3_first n hn) =
      putnam_1995_b3_first n hn := by
  rw [← putnam_1995_b3_idx_zero_zero n hn, putnam_1995_b3_colSwapIndex_idx,
    putnam_1995_b3_colSwap_zero, putnam_1995_b3_idx_zero_zero]

private lemma putnam_1995_b3_colSwapIndex_self (n : ℕ) (h3 : 3 ≤ n) (k : Fin (n ^ 2)) :
    putnam_1995_b3_colSwapIndex n h3 (putnam_1995_b3_colSwapIndex n h3 k) = k := by
  apply (putnam_1995_b3_gridEquiv n).symm.injective
  cases h : (putnam_1995_b3_gridEquiv n).symm k with
  | mk i j =>
      simp [putnam_1995_b3_colSwapIndex, putnam_1995_b3_colSwap, h, Equiv.swap_apply_self]

private def putnam_1995_b3_swapDigits (n : ℕ) {hn : 0 < n} (h3 : 3 ≤ n) :
    putnam_1995_b3_digits n hn ≃ putnam_1995_b3_digits n hn where
  toFun g := ⟨fun k => g.1 (putnam_1995_b3_colSwapIndex n h3 k), by
    simpa [putnam_1995_b3_colSwapIndex_first n hn h3] using g.2⟩
  invFun g := ⟨fun k => g.1 (putnam_1995_b3_colSwapIndex n h3 k), by
    simpa [putnam_1995_b3_colSwapIndex_first n hn h3] using g.2⟩
  left_inv g := by
    ext k
    simp [putnam_1995_b3_colSwapIndex_self]
  right_inv g := by
    ext k
    simp [putnam_1995_b3_colSwapIndex_self]

private lemma putnam_1995_b3_matrix_swap (n : ℕ) {hn : 0 < n} (h3 : 3 ≤ n)
    (g : putnam_1995_b3_digits n hn) :
    putnam_1995_b3_matrix n (putnam_1995_b3_swapDigits n h3 g) =
      (putnam_1995_b3_matrix n g).submatrix id (putnam_1995_b3_colSwap n h3) := by
  ext i j
  simp [putnam_1995_b3_matrix, putnam_1995_b3_swapDigits, putnam_1995_b3_colSwapIndex_idx]

private lemma putnam_1995_b3_det_swap (n : ℕ) {hn : 0 < n} (h3 : 3 ≤ n)
    (g : putnam_1995_b3_digits n hn) :
    (putnam_1995_b3_matrix n (putnam_1995_b3_swapDigits n h3 g)).det =
      - (putnam_1995_b3_matrix n g).det := by
  rw [putnam_1995_b3_matrix_swap n h3 g]
  rw [Matrix.det_permute']
  have hsign : Equiv.Perm.sign (putnam_1995_b3_colSwap n h3) = -1 := by
    simp [putnam_1995_b3_colSwap, Equiv.Perm.sign_swap (putnam_1995_b3_fin_one_ne_two n h3)]
  rw [hsign]
  simp

private lemma putnam_1995_b3_sum_zero (n : ℕ) (hn : 0 < n) (h3 : 3 ≤ n) :
    ∑' g : putnam_1995_b3_digits n hn, (putnam_1995_b3_matrix n g).det = 0 := by
  let S : ℤ := ∑' g : putnam_1995_b3_digits n hn, (putnam_1995_b3_matrix n g).det
  have hS : S = -S := by
    calc
      S = ∑' g : putnam_1995_b3_digits n hn,
          (putnam_1995_b3_matrix n (putnam_1995_b3_swapDigits n h3 g)).det := by
        simpa [S] using ((putnam_1995_b3_swapDigits n h3).tsum_eq
          (fun g : putnam_1995_b3_digits n hn => (putnam_1995_b3_matrix n g).det)).symm
      _ = ∑' g : putnam_1995_b3_digits n hn, - (putnam_1995_b3_matrix n g).det := by
        exact tsum_congr (putnam_1995_b3_det_swap n h3)
      _ = -S := by
        simp [S]
  omega

abbrev putnam_1995_b3_solution : ℕ → ℤ :=
  fun n => if n = 1 then 45 else if n = 2 then 10 * (45 : ℤ) ^ 2 else 0

/--
To each positive integer with $n^{2}$ decimal digits, we associate the determinant of the matrix obtained by writing the digits in order across the rows. For example, for $n=2$, to the integer 8617 we associate $\det \left( \begin{array}{cc} 8 & 6 \ 1 & 7 \end{array} \right) = 50$. Find, as a function of $n$, the sum of all the determinants associated with $n^{2}$-digit integers. (Leading digits are assumed to be nonzero; for example, for $n=2$, there are 9000 determinants.)
-/
theorem putnam_1995_b3
(n : ℕ)
(hn : n > 0)
(digits_set : Set (ℕ → ℕ))
(hdigits_set : digits_set = {f | f 0 ≠ 0 ∧ (∀ i : Fin (n ^ 2), f i ≤ 9) ∧ (∀ i ≥ n ^ 2, f i = 0)})
(digits_to_matrix : (ℕ → ℕ) → Matrix (Fin n) (Fin n) ℤ)
(hdigits_to_matrix : digits_to_matrix = fun f => (fun i j => f (i.1 * n + j.1)))
: ∑' f : digits_set, (digits_to_matrix f).det = putnam_1995_b3_solution n := by
  subst digits_set
  subst digits_to_matrix
  change
    (∑' f : {f : ℕ → ℕ // f 0 ≠ 0 ∧ (∀ i : Fin (n ^ 2), f i ≤ 9) ∧ (∀ i ≥ n ^ 2, f i = 0)},
      Matrix.det ((fun i j : Fin n => (f.1 (i.1 * n + j.1) : ℤ)) : Matrix (Fin n) (Fin n) ℤ)) =
        putnam_1995_b3_solution n
  rw [putnam_1995_b3_tsum_digits n hn]
  by_cases hn1 : n = 1
  · subst n
    rw [putnam_1995_b3_sum_one hn]
    norm_num [putnam_1995_b3_solution]
  by_cases hn2 : n = 2
  · subst n
    rw [putnam_1995_b3_sum_two hn]
    norm_num [putnam_1995_b3_solution]
  · have h3 : 3 ≤ n := by omega
    rw [putnam_1995_b3_sum_zero n hn h3]
    simp [putnam_1995_b3_solution, hn1, hn2]
