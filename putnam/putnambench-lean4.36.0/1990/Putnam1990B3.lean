import Mathlib

open Filter Topology Nat

private abbrev Putnam1990B3DiagKey :=
  Option {p : Fin 15 × Fin 15 // p.1 ≠ p.2}

private abbrev Putnam1990B3Key :=
  Putnam1990B3DiagKey × Fin 15 × Fin 15

private lemma putnam_1990_b3_square_root_fin15 {n : ℕ}
    (h : (∃ x : ℤ, (n : ℤ) = x ^ 2) ∧ n ≤ 200) :
    ∃ k : Fin 15, n = k.val ^ 2 := by
  rcases h with ⟨⟨x, hx⟩, hn⟩
  refine ⟨⟨x.natAbs, ?_⟩, ?_⟩
  · have hxnat : x.natAbs ^ 2 = n := by
      apply Int.natCast_inj.mp
      rw [Nat.cast_pow, Int.natAbs_sq, hx]
    by_contra hlt
    have hge : 15 ≤ x.natAbs := by omega
    have hs : 15 ^ 2 ≤ x.natAbs ^ 2 := Nat.pow_le_pow_left hge 2
    norm_num at hs
    omega
  · apply Int.natCast_inj.mp
    rw [Nat.cast_pow, Int.natAbs_sq, hx]

private lemma putnam_1990_b3_key_card :
    ENat.card Putnam1990B3Key = (47475 : ℕ∞) := by
  rw [ENat.card_eq_coe_natCard]
  have hcard : Nat.card Putnam1990B3Key = 47475 := by
    have hneq : Fintype.card {p : Fin 15 × Fin 15 // p.1 ≠ p.2} = 210 := by
      have hdiag : Fintype.card {p : Fin 15 × Fin 15 // p.1 = p.2} = 15 := by
        let e : {p : Fin 15 × Fin 15 // p.1 = p.2} ≃ Fin 15 :=
        { toFun := fun p => p.1.1
          invFun := fun i => ⟨(i, i), rfl⟩
          left_inv := by
            rintro ⟨⟨i, j⟩, h⟩
            simp only at h
            subst j
            rfl
          right_inv := by
            intro i
            rfl }
        exact Fintype.card_congr e
      rw [Fintype.card_subtype_compl (fun p : Fin 15 × Fin 15 => p.1 = p.2)]
      rw [Fintype.card_prod]
      change 15 * 15 - Fintype.card {p : Fin 15 × Fin 15 // p.1 = p.2} = 210
      rw [hdiag]
    rw [Nat.card_eq_fintype_card]
    simp only [Putnam1990B3Key, Putnam1990B3DiagKey]
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_option, hneq]
    norm_num
  rw [hcard]
  norm_num

private lemma putnam_1990_b3_comm_of_entries
    {A B : Matrix (Fin 2) (Fin 2) ℕ}
    (h01 : A 0 1 = B 0 1)
    (h10 : A 1 0 = B 1 0)
    (hsum : A 0 0 + B 1 1 = B 0 0 + A 1 1) :
    A * B = B * A := by
  ext i j
  fin_cases i <;> fin_cases j
  · simp [Matrix.mul_apply, Fin.sum_univ_two, h01, h10]
    ring
  · simp [Matrix.mul_apply, Fin.sum_univ_two, h01]
    calc
      A 0 0 * B 0 1 + B 0 1 * B 1 1 =
          B 0 1 * (A 0 0 + B 1 1) := by ring
      _ = B 0 1 * (B 0 0 + A 1 1) := by rw [hsum]
      _ = B 0 0 * B 0 1 + B 0 1 * A 1 1 := by ring
  · simp [Matrix.mul_apply, Fin.sum_univ_two, h10]
    calc
      B 1 0 * B 0 0 + A 1 1 * B 1 0 =
          B 1 0 * (B 0 0 + A 1 1) := by ring
      _ = B 1 0 * (A 0 0 + B 1 1) := by rw [← hsum]
      _ = B 1 0 * A 0 0 + B 1 1 * B 1 0 := by ring
  · simp [Matrix.mul_apply, Fin.sum_univ_two, h01, h10]
    ring

/--
Let $S$ be a set of $2 \times 2$ integer matrices whose entries $a_{ij}$ (1) are all squares of integers, and, (2) satisfy $a_{ij} \leq 200$. Show that if $S$ has more than $50387$ ($=15^4-15^2-15+2$) elements, then it has two elements that commute.
-/
theorem putnam_1990_b3
(S : Set (Matrix (Fin 2) (Fin 2) ℕ))
(hS : ∀ A ∈ S, ∀ i j : Fin 2, (∃ x : ℤ, A i j = x ^ 2) ∧ A i j ≤ 200)
: (S.encard > 50387) → (∃ A ∈ S, ∃ B ∈ S, A ≠ B ∧ A * B = B * A) := by
  classical
  intro hlarge
  let root (A : S) (i j : Fin 2) : Fin 15 :=
    Classical.choose (putnam_1990_b3_square_root_fin15 (hS A.1 A.2 i j))
  have root_spec (A : S) (i j : Fin 2) :
      A.1 i j = (root A i j).val ^ 2 :=
    Classical.choose_spec (putnam_1990_b3_square_root_fin15 (hS A.1 A.2 i j))
  let diagKey (A : S) : Putnam1990B3DiagKey :=
    if h : root A 0 0 = root A 1 1 then
      none
    else
      some ⟨(root A 0 0, root A 1 1), h⟩
  let key (A : S) : Putnam1990B3Key :=
    (diagKey A, root A 0 1, root A 1 0)
  have hkeylt :
      (Set.univ : Set Putnam1990B3Key).encard < (Set.univ : Set S).encard := by
    rw [Set.encard_univ, putnam_1990_b3_key_card]
    simpa using (by
      exact (by norm_num : (47475 : ℕ∞) < 50387).trans hlarge)
  obtain ⟨A, -, B, -, hne, hkey⟩ :=
    Set.exists_ne_map_eq_of_encard_lt_of_maps_to
      (s := (Set.univ : Set S)) (t := (Set.univ : Set Putnam1990B3Key))
      (f := key) hkeylt (by intro A hA; simp)
  have hdiagKey : diagKey A = diagKey B := by
    exact congrArg Prod.fst hkey
  have h01root : root A 0 1 = root B 0 1 := by
    exact congrArg (fun x : Putnam1990B3Key => x.2.1) hkey
  have h10root : root A 1 0 = root B 1 0 := by
    exact congrArg (fun x : Putnam1990B3Key => x.2.2) hkey
  have h01 : A.1 0 1 = B.1 0 1 := by
    rw [root_spec A 0 1, root_spec B 0 1, h01root]
  have h10 : A.1 1 0 = B.1 1 0 := by
    rw [root_spec A 1 0, root_spec B 1 0, h10root]
  have hdiff :
      ((A.1 0 0 : ℤ) - (A.1 1 1 : ℤ) =
        (B.1 0 0 : ℤ) - (B.1 1 1 : ℤ)) := by
    dsimp [diagKey] at hdiagKey
    by_cases hA : root A 0 0 = root A 1 1
    · by_cases hB : root B 0 0 = root B 1 1
      · have hAdiag : A.1 0 0 = A.1 1 1 := by
          rw [root_spec A 0 0, root_spec A 1 1, hA]
        have hBdiag : B.1 0 0 = B.1 1 1 := by
          rw [root_spec B 0 0, root_spec B 1 1, hB]
        omega
      · simp [hA, hB] at hdiagKey
    · by_cases hB : root B 0 0 = root B 1 1
      · simp [hA, hB] at hdiagKey
      · simp [hA, hB] at hdiagKey
        rcases hdiagKey with ⟨h00, h11⟩
        rw [root_spec A 0 0, root_spec A 1 1,
          root_spec B 0 0, root_spec B 1 1, h00, h11]
  have hsum : A.1 0 0 + B.1 1 1 = B.1 0 0 + A.1 1 1 := by
    apply Int.natCast_inj.mp
    omega
  refine ⟨A.1, A.2, B.1, B.2, ?_, ?_⟩
  · intro hAB
    exact hne (Subtype.ext hAB)
  · exact putnam_1990_b3_comm_of_entries h01 h10 hsum
