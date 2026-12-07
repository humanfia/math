import Mathlib

open Filter Topology Real Nat

private def putnam1995B3DigitSet (n : ℕ) : Set (ℕ → ℕ) :=
  {f | f 0 ≠ 0 ∧ (∀ i : Fin (n ^ 2), f i ≤ 9) ∧ (∀ i ≥ n ^ 2, f i = 0)}

private def putnam1995B3DigitMatrix (n : ℕ) (f : ℕ → ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  fun i j => f (i.1 * n + j.1)

private lemma putnam1995B3DigitSet_finite (n : ℕ) :
    (putnam1995B3DigitSet n).Finite := by
  classical
  let extend : (Fin (n ^ 2) → Fin 10) → (ℕ → ℕ) := fun g k =>
    if h : k < n ^ 2 then (g ⟨k, h⟩ : ℕ) else 0
  refine (Set.finite_range extend).subset ?_
  intro f hf
  refine ⟨(fun i : Fin (n ^ 2) => ⟨f i, Nat.lt_succ_of_le (hf.2.1 i)⟩), ?_⟩
  ext k
  by_cases hk : k < n ^ 2
  · simp [extend, hk]
  · have hkge : k ≥ n ^ 2 := le_of_not_gt hk
    simp [extend, hk, hf.2.2 k hkge]

private lemma putnam1995B3_sum_fin9_succ :
    (∑ x : Fin 9, (((x.1 + 1 : ℕ) : ℤ))) = 45 := by
  rw [Fin.sum_univ_eq_sum_range (fun i => (((i + 1 : ℕ) : ℤ))) 9]
  norm_num [Finset.sum_range_id]

private lemma putnam1995B3_sum_fin9_succ_int :
    (∑ x : Fin 9, (((x.1 : ℤ) + 1))) = 45 := by
  simpa using putnam1995B3_sum_fin9_succ

private lemma putnam1995B3_sum_fin10_val :
    (∑ x : Fin 10, ((x.1 : ℕ) : ℤ)) = 45 := by
  rw [Fin.sum_univ_eq_sum_range (fun i => ((i : ℤ))) 10]
  norm_num [Finset.sum_range_id]

private lemma putnam1995B3_tuple_ad_sum :
    (∑ p : Fin 9 × Fin 10 × Fin 10 × Fin 10,
      (((p.1.1 + 1 : ℕ) : ℤ) * ((p.2.2.2.1 : ℕ) : ℤ))) = 100 * 45 * 45 := by
  simp only [Fintype.sum_prod_type]
  simp [Finset.sum_const]
  have hinner : ∀ a : Fin 9,
      (∑ d : Fin 10, (((a.1 : ℤ) + 1) * ((d.1 : ℕ) : ℤ))) =
        (((a.1 : ℤ) + 1) * 45) := by
    intro a
    rw [← Finset.mul_sum]
    simp [putnam1995B3_sum_fin10_val]
  simp_rw [hinner]
  calc
    (∑ x : Fin 9, 10 * (10 * (((x.1 : ℤ) + 1) * 45))) =
        ∑ x : Fin 9, 4500 * (((x.1 : ℤ) + 1)) := by
      apply Finset.sum_congr rfl
      intro x hx
      ring
    _ = 4500 * (∑ x : Fin 9, (((x.1 : ℤ) + 1))) := by rw [Finset.mul_sum]
    _ = 100 * 45 * 45 := by rw [putnam1995B3_sum_fin9_succ_int]; norm_num

private lemma putnam1995B3_tuple_bc_sum :
    (∑ p : Fin 9 × Fin 10 × Fin 10 × Fin 10,
      (((p.2.1.1 : ℕ) : ℤ) * ((p.2.2.1.1 : ℕ) : ℤ))) = 90 * 45 * 45 := by
  simp only [Fintype.sum_prod_type]
  simp [Finset.sum_const]
  have hinner : ∀ b : Fin 10,
      (∑ c : Fin 10, 10 * (((b.1 : ℤ)) * ((c.1 : ℕ) : ℤ))) =
        10 * (((b.1 : ℤ)) * 45) := by
    intro b
    rw [← Finset.mul_sum]
    rw [← Finset.mul_sum]
    simp [putnam1995B3_sum_fin10_val]
  simp_rw [hinner]
  calc
    9 * (∑ x : Fin 10, 10 * (((x.1 : ℤ)) * 45)) =
        ∑ x : Fin 10, 4050 * ((x.1 : ℤ)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x hx
      ring
    _ = 4050 * (∑ x : Fin 10, ((x.1 : ℤ))) := by rw [Finset.mul_sum]
    _ = 90 * 45 * 45 := by rw [putnam1995B3_sum_fin10_val]; norm_num

private lemma putnam1995B3_tuple_det_sum :
    (∑ p : Fin 9 × Fin 10 × Fin 10 × Fin 10,
      (((p.1.1 + 1 : ℕ) : ℤ) * ((p.2.2.2.1 : ℕ) : ℤ) -
        ((p.2.1.1 : ℕ) : ℤ) * ((p.2.2.1.1 : ℕ) : ℤ))) = 10 * 45 ^ 2 := by
  rw [Finset.sum_sub_distrib, putnam1995B3_tuple_ad_sum, putnam1995B3_tuple_bc_sum]
  norm_num

private lemma putnam1995B3_one :
    ∑' f : putnam1995B3DigitSet 1, (putnam1995B3DigitMatrix 1 f).det = 45 := by
  classical
  haveI : Fintype (putnam1995B3DigitSet 1) := (putnam1995B3DigitSet_finite 1).fintype
  rw [tsum_fintype]
  let e : putnam1995B3DigitSet 1 ≃ Fin 9 := {
    toFun := fun f => ⟨f.1 0 - 1, by
      have h0 : f.1 0 ≠ 0 := f.2.1
      have h9 : f.1 0 ≤ 9 := by simpa using f.2.2.1 (0 : Fin (1 ^ 2))
      omega⟩
    invFun := fun d => ⟨(fun k => if k = 0 then d.1 + 1 else 0), by
      constructor
      · simp
      constructor
      · intro i
        fin_cases i
        simp
      · intro k hk
        have hk0 : k ≠ 0 := by omega
        simp [hk0]⟩
    left_inv := fun f => by
      ext k
      by_cases hk0 : k = 0
      · subst k
        simp
        have hpos : 0 < f.1 0 := Nat.pos_of_ne_zero f.2.1
        omega
      · have hk : k ≥ 1 := by omega
        have hfzero : f.1 k = 0 := f.2.2.2 k (by simpa using hk)
        simp [hk0, hfzero]
    right_inv := fun d => by
      ext
      simp }
  refine (Fintype.sum_equiv e
    (fun f : putnam1995B3DigitSet 1 => (putnam1995B3DigitMatrix 1 f).det)
    (fun d : Fin 9 => (((d.1 + 1 : ℕ) : ℤ))) ?_).trans ?_
  · intro f
    simp [putnam1995B3DigitMatrix, e]
    have hpos : 0 < f.1 0 := Nat.pos_of_ne_zero f.2.1
    omega
  · exact putnam1995B3_sum_fin9_succ

private lemma putnam1995B3_two :
    ∑' f : putnam1995B3DigitSet 2, (putnam1995B3DigitMatrix 2 f).det = 10 * 45 ^ 2 := by
  classical
  haveI : Fintype (putnam1995B3DigitSet 2) := (putnam1995B3DigitSet_finite 2).fintype
  rw [tsum_fintype]
  let e : putnam1995B3DigitSet 2 ≃ Fin 9 × Fin 10 × Fin 10 × Fin 10 := {
    toFun := fun f => (⟨f.1 0 - 1, by
      have h0 : f.1 0 ≠ 0 := f.2.1
      have h9 : f.1 0 ≤ 9 := by simpa using f.2.2.1 (0 : Fin (2 ^ 2))
      omega⟩, ⟨f.1 1, Nat.lt_succ_of_le (f.2.2.1 (⟨1, by norm_num⟩ : Fin (2 ^ 2)))⟩,
      ⟨f.1 2, Nat.lt_succ_of_le (f.2.2.1 (⟨2, by norm_num⟩ : Fin (2 ^ 2)))⟩,
      ⟨f.1 3, Nat.lt_succ_of_le (f.2.2.1 (⟨3, by norm_num⟩ : Fin (2 ^ 2)))⟩)
    invFun := fun p => ⟨(fun k =>
      if k = 0 then p.1.1 + 1 else if k = 1 then p.2.1.1 else
        if k = 2 then p.2.2.1.1 else if k = 3 then p.2.2.2.1 else 0), by
      constructor
      · simp
      constructor
      · intro i
        fin_cases i <;> simp <;> omega
      · intro k hk
        have h0 : k ≠ 0 := by omega
        have h1 : k ≠ 1 := by omega
        have h2 : k ≠ 2 := by omega
        have h3 : k ≠ 3 := by omega
        simp [h0, h1, h2, h3]⟩
    left_inv := fun f => by
      ext k
      by_cases h0 : k = 0
      · subst k
        simp
        have hpos : 0 < f.1 0 := Nat.pos_of_ne_zero f.2.1
        omega
      by_cases h1 : k = 1
      · subst k
        simp
      by_cases h2 : k = 2
      · subst k
        simp [h0, h1]
      by_cases h3 : k = 3
      · subst k
        simp [h0, h1, h2]
      have hk : k ≥ 4 := by omega
      have hfzero : f.1 k = 0 := f.2.2.2 k (by simpa using hk)
      simp [h0, h1, h2, h3, hfzero]
    right_inv := fun p => by
      rcases p with ⟨a, b, c, d⟩
      ext <;> simp }
  refine (Fintype.sum_equiv e
    (fun f : putnam1995B3DigitSet 2 => (putnam1995B3DigitMatrix 2 f).det)
    (fun p : Fin 9 × Fin 10 × Fin 10 × Fin 10 =>
      (((p.1.1 + 1 : ℕ) : ℤ) * ((p.2.2.2.1 : ℕ) : ℤ) -
        ((p.2.1.1 : ℕ) : ℤ) * ((p.2.2.1.1 : ℕ) : ℤ))) ?_).trans ?_
  · intro f
    simp [putnam1995B3DigitMatrix, Matrix.det_fin_two, e]
    have hpos : 0 < f.1 0 := Nat.pos_of_ne_zero f.2.1
    omega
  · exact putnam1995B3_tuple_det_sum

private noncomputable def putnam1995B3SquarePosEquiv (n : ℕ) :
    Fin n × Fin n ≃ Fin (n ^ 2) :=
  finProdFinEquiv.trans (finCongr (by ring))

private lemma putnam1995B3SquarePosEquiv_apply_val (n : ℕ) (i j : Fin n) :
    ((putnam1995B3SquarePosEquiv n (i, j)).1 : ℕ) = i.1 * n + j.1 := by
  simp [putnam1995B3SquarePosEquiv, finProdFinEquiv_apply_val, Nat.mul_comm, Nat.add_comm]

private lemma putnam1995B3_large {n : ℕ} (h3 : 3 ≤ n) :
    ∑' f : putnam1995B3DigitSet n, (putnam1995B3DigitMatrix n f).det = 0 := by
  classical
  haveI : Fintype (putnam1995B3DigitSet n) := (putnam1995B3DigitSet_finite n).fintype
  rw [tsum_fintype]
  let r0 : Fin n := ⟨0, by omega⟩
  let r1 : Fin n := ⟨1, by omega⟩
  let r2 : Fin n := ⟨2, by omega⟩
  let σ : Equiv.Perm (Fin n) := Equiv.swap r1 r2
  have hσ0 : σ r0 = r0 := by
    apply Equiv.swap_apply_of_ne_of_ne
    · intro h
      have : (r0 : Fin n).1 = (r1 : Fin n).1 := congr_arg Fin.val h
      norm_num [r0, r1] at this
    · intro h
      have : (r0 : Fin n).1 = (r2 : Fin n).1 := congr_arg Fin.val h
      norm_num [r0, r2] at this
  have hσsign : Equiv.Perm.sign σ = -1 := by
    apply Equiv.Perm.sign_swap
    intro h
    have : (r1 : Fin n).1 = (r2 : Fin n).1 := congr_arg Fin.val h
    norm_num [r1, r2] at this
  let pos : Fin n × Fin n ≃ Fin (n ^ 2) := putnam1995B3SquarePosEquiv n
  let τ : Equiv.Perm (Fin (n ^ 2)) :=
    pos.symm.trans ((Equiv.prodCongr σ (Equiv.refl (Fin n))).trans pos)
  let finSub : Fin (n ^ 2) ≃ {k : ℕ // k < n ^ 2} := {
    toFun := fun i => ⟨i.1, i.2⟩
    invFun := fun k => ⟨k.1, k.2⟩
    left_inv := by intro i; rfl
    right_inv := by intro k; rfl }
  let permNat : Equiv.Perm ℕ := τ.extendDomain finSub
  have hperm_lin : ∀ i j : Fin n, permNat (i.1 * n + j.1) = (σ i).1 * n + j.1 := by
    intro i j
    have hτ : τ (pos (i, j)) = pos (σ i, j) := by
      simp [τ, pos]
    have happ := Equiv.Perm.extendDomain_apply_image τ finSub (pos (i, j))
    calc
      permNat (i.1 * n + j.1) = permNat ((pos (i, j)).1) := by
        rw [putnam1995B3SquarePosEquiv_apply_val]
      _ = (τ (pos (i, j))).1 := by simpa [permNat, finSub] using happ
      _ = (σ i).1 * n + j.1 := by rw [hτ, putnam1995B3SquarePosEquiv_apply_val]
  have hperm0 : permNat 0 = 0 := by
    have := hperm_lin r0 r0
    simpa [r0, hσ0] using this
  have hsymm0 : permNat.symm 0 = 0 := by
    apply permNat.injective
    simp [hperm0]
  have hperm_mem : ∀ {k : ℕ}, k < n ^ 2 → permNat k < n ^ 2 := by
    intro k hk
    have happ := Equiv.Perm.extendDomain_apply_subtype τ finSub hk
    let y : {k : ℕ // k < n ^ 2} := finSub (τ (finSub.symm ⟨k, hk⟩))
    have hval : permNat k = y.1 := by simpa [permNat, finSub, y] using happ
    rw [hval]
    exact y.2
  have hperm_fixed : ∀ {k : ℕ}, ¬ k < n ^ 2 → permNat k = k := by
    intro k hk
    simpa [permNat] using Equiv.Perm.extendDomain_apply_not_subtype τ finSub hk
  have hsymm_mem : ∀ {k : ℕ}, k < n ^ 2 → permNat.symm k < n ^ 2 := by
    intro k hk
    by_contra hnot
    have hfix : permNat (permNat.symm k) = permNat.symm k := hperm_fixed hnot
    have hleft : permNat (permNat.symm k) = k := by simp
    have heq : k = permNat.symm k := hleft.symm.trans hfix
    omega
  have hsymm_fixed : ∀ {k : ℕ}, n ^ 2 ≤ k → permNat.symm k = k := by
    intro k hk
    apply permNat.injective
    simp [hperm_fixed (not_lt_of_ge hk)]
  let E : putnam1995B3DigitSet n ≃ putnam1995B3DigitSet n := {
    toFun := fun f => ⟨(fun k => f.1 (permNat k)), by
      constructor
      · simpa [hperm0] using f.2.1
      constructor
      · intro i
        exact f.2.2.1 ⟨permNat i.1, hperm_mem i.2⟩
      · intro k hk
        have hfix : permNat k = k := hperm_fixed (not_lt_of_ge hk)
        simpa [hfix] using f.2.2.2 k hk⟩
    invFun := fun f => ⟨(fun k => f.1 (permNat.symm k)), by
      constructor
      · simpa [hsymm0] using f.2.1
      constructor
      · intro i
        exact f.2.2.1 ⟨permNat.symm i.1, hsymm_mem i.2⟩
      · intro k hk
        have hfix : permNat.symm k = k := hsymm_fixed hk
        simpa [hfix] using f.2.2.2 k hk⟩
    left_inv := fun f => by
      ext k
      simp
    right_inv := fun f => by
      ext k
      simp }
  have hmat : ∀ f : putnam1995B3DigitSet n,
      putnam1995B3DigitMatrix n (E f : ℕ → ℕ) =
        (putnam1995B3DigitMatrix n (f : ℕ → ℕ)).submatrix σ id := by
    intro f
    ext i j
    simp [putnam1995B3DigitMatrix, E, hperm_lin i j]
  have hdet : ∀ f : putnam1995B3DigitSet n,
      (putnam1995B3DigitMatrix n (E f : ℕ → ℕ)).det =
        - (putnam1995B3DigitMatrix n (f : ℕ → ℕ)).det := by
    intro f
    rw [hmat f, Matrix.det_permute σ, hσsign]
    simp
  let S : ℤ := ∑ f : putnam1995B3DigitSet n, (putnam1995B3DigitMatrix n (f : ℕ → ℕ)).det
  have hS : S = -S := by
    calc
      S = ∑ f : putnam1995B3DigitSet n, (putnam1995B3DigitMatrix n (E f : ℕ → ℕ)).det := by
        simpa [S] using
          (Equiv.sum_comp E
            (fun f : putnam1995B3DigitSet n =>
              (putnam1995B3DigitMatrix n (f : ℕ → ℕ)).det)).symm
      _ = ∑ f : putnam1995B3DigitSet n,
          - (putnam1995B3DigitMatrix n (f : ℕ → ℕ)).det := by
        apply Finset.sum_congr rfl
        intro f hf
        exact hdet f
      _ = -S := by
        simp [S, Finset.sum_neg_distrib]
  change S = 0
  omega

-- Note: Boosted the domain/range of digits_set to ℕ because of membership problems in Finset.range 10
-- fun n => if n = 1 then 45 else if n = 2 then 10 * 45^2 else 0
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
: ∑' f : digits_set, (digits_to_matrix f).det = ((fun n => if n = 1 then 45 else if n = 2 then 10 * 45^2 else 0) : ℕ → ℤ ) n := by
  classical
  rw [hdigits_set, hdigits_to_matrix]
  change ∑' f : putnam1995B3DigitSet n, (putnam1995B3DigitMatrix n f).det =
    ((fun n => if n = 1 then 45 else if n = 2 then 10 * 45^2 else 0) : ℕ → ℤ) n
  by_cases h1 : n = 1
  · subst n
    simpa using putnam1995B3_one
  by_cases h2 : n = 2
  · subst n
    simpa using putnam1995B3_two
  have h3 : 3 ≤ n := by omega
  simpa [h1, h2] using putnam1995B3_large h3
