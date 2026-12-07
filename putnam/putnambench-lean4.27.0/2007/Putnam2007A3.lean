import Mathlib

open Set
open scoped Nat

private def putnam_2007_a3_permSet (n : ℕ) : Set (Fin n → ℤ) :=
  {f | ∀ y : ℕ, 1 ≤ y → y ≤ n → ∃! x : Fin n, f x = (y : ℤ)}

private noncomputable def putnam_2007_a3_ofPerm (n : ℕ) (p : Equiv.Perm (Fin n)) :
    putnam_2007_a3_permSet n :=
  ⟨fun i => ((p i).val : ℤ) + 1, by
    intro y hy1 hyn
    let j : Fin n := ⟨y - 1, by omega⟩
    refine ⟨p.symm j, ?_, ?_⟩
    · have hjp : (p (p.symm j)).val = j.val := by simp
      have hjy : j.val + 1 = y := by
        dsimp [j]
        omega
      change (((p (p.symm j)).val : ℤ) + 1) = (y : ℤ)
      rw [hjp]
      exact_mod_cast hjy
    · intro x hx
      apply p.injective
      apply Fin.ext
      have hxnat : (p x).val + 1 = y := by
        have hxint : (((p x).val + 1 : ℕ) : ℤ) = (y : ℤ) := by
          simpa [Nat.cast_add, Nat.cast_one] using hx
        exact_mod_cast hxint
      have hjnat : j.val + 1 = y := by
        dsimp [j]
        omega
      exact Nat.succ.inj (by
        simpa [Nat.succ_eq_add_one] using hxnat.trans hjnat.symm)⟩

private noncomputable def putnam_2007_a3_pre {n : ℕ}
    (f : putnam_2007_a3_permSet n) : Fin n → Fin n := fun j =>
  Classical.choose (f.2 (j.val + 1) (by omega) (by omega))

private lemma putnam_2007_a3_pre_spec {n : ℕ}
    (f : putnam_2007_a3_permSet n) (j : Fin n) :
    f.1 (putnam_2007_a3_pre f j) = ((j.val + 1 : ℕ) : ℤ) :=
  (Classical.choose_spec (f.2 (j.val + 1) (by omega) (by omega))).1

private lemma putnam_2007_a3_pre_unique {n : ℕ}
    (f : putnam_2007_a3_permSet n) (j x : Fin n)
    (hx : f.1 x = ((j.val + 1 : ℕ) : ℤ)) :
    x = putnam_2007_a3_pre f j :=
  (Classical.choose_spec (f.2 (j.val + 1) (by omega) (by omega))).2 x hx

private lemma putnam_2007_a3_pre_injective {n : ℕ}
    (f : putnam_2007_a3_permSet n) :
    Function.Injective (putnam_2007_a3_pre f) := by
  intro a b hab
  apply Fin.ext
  have hfa := putnam_2007_a3_pre_spec f a
  have hfb := putnam_2007_a3_pre_spec f b
  rw [hab] at hfa
  have : ((a.val + 1 : ℕ) : ℤ) = ((b.val + 1 : ℕ) : ℤ) := hfa.symm.trans hfb
  norm_num at this
  omega

private lemma putnam_2007_a3_pre_ofPerm {n : ℕ} (p : Equiv.Perm (Fin n))
    (j : Fin n) :
    putnam_2007_a3_pre (putnam_2007_a3_ofPerm n p) j = p.symm j := by
  symm
  apply putnam_2007_a3_pre_unique
  dsimp [putnam_2007_a3_ofPerm]
  simp

private noncomputable def putnam_2007_a3_toPerm {n : ℕ}
    (f : putnam_2007_a3_permSet n) : Equiv.Perm (Fin n) :=
  (Equiv.ofBijective (putnam_2007_a3_pre f)
    ⟨putnam_2007_a3_pre_injective f,
      Finite.surjective_of_injective (putnam_2007_a3_pre_injective f)⟩).symm

private noncomputable def putnam_2007_a3_permEquiv (n : ℕ) :
    Equiv.Perm (Fin n) ≃ putnam_2007_a3_permSet n where
  toFun := putnam_2007_a3_ofPerm n
  invFun := putnam_2007_a3_toPerm
  left_inv := by
    intro p
    apply Equiv.ext
    intro i
    apply putnam_2007_a3_pre_injective (putnam_2007_a3_ofPerm n p)
    change putnam_2007_a3_pre (putnam_2007_a3_ofPerm n p)
        (putnam_2007_a3_toPerm (putnam_2007_a3_ofPerm n p) i) =
      putnam_2007_a3_pre (putnam_2007_a3_ofPerm n p) (p i)
    rw [putnam_2007_a3_toPerm]
    trans i
    · exact Equiv.apply_symm_apply
        (Equiv.ofBijective (putnam_2007_a3_pre (putnam_2007_a3_ofPerm n p))
          ⟨putnam_2007_a3_pre_injective (putnam_2007_a3_ofPerm n p),
            Finite.surjective_of_injective
              (putnam_2007_a3_pre_injective (putnam_2007_a3_ofPerm n p))⟩) i
    · symm
      rw [putnam_2007_a3_pre_ofPerm, p.symm_apply_apply]
  right_inv := by
    intro f
    ext i
    change (((putnam_2007_a3_toPerm f i).val : ℤ) + 1) = f.1 i
    have hpre_apply :
        putnam_2007_a3_pre f (putnam_2007_a3_toPerm f i) = i := by
      rw [putnam_2007_a3_toPerm]
      exact Equiv.apply_symm_apply
        (Equiv.ofBijective (putnam_2007_a3_pre f)
          ⟨putnam_2007_a3_pre_injective f,
            Finite.surjective_of_injective (putnam_2007_a3_pre_injective f)⟩) i
    have hspec := putnam_2007_a3_pre_spec f (putnam_2007_a3_toPerm f i)
    rw [hpre_apply] at hspec
    exact hspec.symm

private lemma putnam_2007_a3_permSet_ncard (n : ℕ) :
    (putnam_2007_a3_permSet n).ncard = Nat.factorial n := by
  rw [← Nat.card_coe_set_eq]
  rw [Nat.card_congr (putnam_2007_a3_permEquiv n).symm]
  rw [Nat.card_perm, Nat.card_fin]

private lemma putnam_2007_a3_div_three_mul_add_one (i : ℕ) :
    (3 * i + 1) / 3 = i := by
  apply Nat.div_eq_of_lt_le <;> omega

private lemma putnam_2007_a3_div_three_mul_add_two (i : ℕ) :
    (3 * i + 2) / 3 = i := by
  apply Nat.div_eq_of_lt_le <;> omega

private lemma putnam_2007_a3_mod_three_mul (i : ℕ) :
    (3 * i) % 3 = 0 := by
  exact Nat.mul_mod_right 3 i

private lemma putnam_2007_a3_mod_three_mul_add_one (i : ℕ) :
    (3 * i + 1) % 3 = 1 := by
  simp [Nat.add_comm, Nat.mul_comm]

private lemma putnam_2007_a3_mod_three_mul_add_two (i : ℕ) :
    (3 * i + 2) % 3 = 2 := by
  simp [Nat.add_comm, Nat.mul_comm]

private def putnam_2007_a3_classOneEquiv (k : ℕ) :
    Fin (k + 1) ≃ {a : Fin (3 * k + 1) // a.val % 3 = 0} where
  toFun i := ⟨⟨3 * i.val, by omega⟩,
    putnam_2007_a3_mod_three_mul i.val⟩
  invFun a := ⟨a.1.val / 3, by
    have hlt := a.1.isLt
    omega⟩
  left_inv i := by
    apply Fin.ext
    change (3 * i.val) / 3 = i.val
    exact Nat.mul_div_right i.val (by norm_num : 0 < 3)
  right_inv a := by
    apply Subtype.ext
    apply Fin.ext
    change 3 * (a.1.val / 3) = a.1.val
    have hmod : a.1.val % 3 = 0 := a.2
    have hdiv : 3 ∣ a.1.val := Nat.dvd_of_mod_eq_zero hmod
    have h := Nat.div_mul_cancel hdiv
    omega

private def putnam_2007_a3_classTwoEquiv (k : ℕ) :
    Fin k ≃ {a : Fin (3 * k + 1) // a.val % 3 = 1} where
  toFun i := ⟨⟨3 * i.val + 1, by omega⟩,
    by simp [putnam_2007_a3_mod_three_mul_add_one]⟩
  invFun a := ⟨a.1.val / 3, by
    have hlt := a.1.isLt
    have hmod : a.1.val % 3 = 1 := a.2
    have h := Nat.div_add_mod' a.1.val 3
    omega⟩
  left_inv i := by
    apply Fin.ext
    change (3 * i.val + 1) / 3 = i.val
    rw [putnam_2007_a3_div_three_mul_add_one]
  right_inv a := by
    apply Subtype.ext
    apply Fin.ext
    change 3 * (a.1.val / 3) + 1 = a.1.val
    have hmod : a.1.val % 3 = 1 := a.2
    have h := Nat.div_add_mod' a.1.val 3
    omega

private def putnam_2007_a3_classZeroEquiv (k : ℕ) :
    Fin k ≃ {a : Fin (3 * k + 1) // a.val % 3 = 2} where
  toFun i := ⟨⟨3 * i.val + 2, by omega⟩,
    by simp [putnam_2007_a3_mod_three_mul_add_two]⟩
  invFun a := ⟨a.1.val / 3, by
    have hlt := a.1.isLt
    have hmod : a.1.val % 3 = 2 := a.2
    have h := Nat.div_add_mod' a.1.val 3
    omega⟩
  left_inv i := by
    apply Fin.ext
    change (3 * i.val + 2) / 3 = i.val
    rw [putnam_2007_a3_div_three_mul_add_two]
  right_inv a := by
    apply Subtype.ext
    apply Fin.ext
    change 3 * (a.1.val / 3) + 2 = a.1.val
    have hmod : a.1.val % 3 = 2 := a.2
    have h := Nat.div_add_mod' a.1.val 3
    omega

private lemma putnam_2007_a3_classOne_card (k : ℕ) :
    Fintype.card {a : Fin (3 * k + 1) // a.val % 3 = 0} = k + 1 := by
  simpa using (Fintype.card_congr (putnam_2007_a3_classOneEquiv k).symm)

private lemma putnam_2007_a3_classTwo_card (k : ℕ) :
    Fintype.card {a : Fin (3 * k + 1) // a.val % 3 = 1} = k := by
  simpa using (Fintype.card_congr (putnam_2007_a3_classTwoEquiv k).symm)

private lemma putnam_2007_a3_classZero_card (k : ℕ) :
    Fintype.card {a : Fin (3 * k + 1) // a.val % 3 = 2} = k := by
  simpa using (Fintype.card_congr (putnam_2007_a3_classZeroEquiv k).symm)

private def putnam_2007_a3_actualResidue {k : ℕ} (a : Fin (3 * k + 1)) : ℕ :=
  (a.val + 1) % 3

private def putnam_2007_a3_actualResidueFin {k : ℕ} (a : Fin (3 * k + 1)) : Fin 3 :=
  ⟨putnam_2007_a3_actualResidue a, by
    dsimp [putnam_2007_a3_actualResidue]
    exact Nat.mod_lt _ (by norm_num)⟩

private lemma putnam_2007_a3_actualResidue_lt_three {k : ℕ}
    (a : Fin (3 * k + 1)) :
    putnam_2007_a3_actualResidue a < 3 := by
  dsimp [putnam_2007_a3_actualResidue]
  exact Nat.mod_lt _ (by norm_num)

private lemma putnam_2007_a3_actualResidue_eq_zero_or_one_or_two {k : ℕ}
    (a : Fin (3 * k + 1)) :
    putnam_2007_a3_actualResidue a = 0 ∨
      putnam_2007_a3_actualResidue a = 1 ∨
        putnam_2007_a3_actualResidue a = 2 := by
  have hlt := putnam_2007_a3_actualResidue_lt_three a
  omega

private lemma putnam_2007_a3_actualResidue_one_iff {k : ℕ}
    (a : Fin (3 * k + 1)) :
    putnam_2007_a3_actualResidue a = 1 ↔ a.val % 3 = 0 := by
  dsimp [putnam_2007_a3_actualResidue]
  have hlt : a.val % 3 < 3 := Nat.mod_lt a.val (by norm_num)
  have h := Nat.mod_add_div a.val 3
  omega

private lemma putnam_2007_a3_actualResidue_two_iff {k : ℕ}
    (a : Fin (3 * k + 1)) :
    putnam_2007_a3_actualResidue a = 2 ↔ a.val % 3 = 1 := by
  dsimp [putnam_2007_a3_actualResidue]
  have hlt : a.val % 3 < 3 := Nat.mod_lt a.val (by norm_num)
  have h := Nat.mod_add_div a.val 3
  omega

private lemma putnam_2007_a3_actualResidue_zero_iff {k : ℕ}
    (a : Fin (3 * k + 1)) :
    putnam_2007_a3_actualResidue a = 0 ↔ a.val % 3 = 2 := by
  dsimp [putnam_2007_a3_actualResidue]
  have hlt : a.val % 3 < 3 := Nat.mod_lt a.val (by norm_num)
  have h := Nat.mod_add_div a.val 3
  omega

private lemma putnam_2007_a3_actualResidue_one_card (k : ℕ) :
    Fintype.card {a : Fin (3 * k + 1) // putnam_2007_a3_actualResidue a = 1} =
      k + 1 := by
  calc
    Fintype.card {a : Fin (3 * k + 1) // putnam_2007_a3_actualResidue a = 1}
        = Fintype.card {a : Fin (3 * k + 1) // a.val % 3 = 0} :=
      Fintype.card_congr <|
        (Equiv.refl (Fin (3 * k + 1))).subtypeEquiv
          (fun a => putnam_2007_a3_actualResidue_one_iff a)
    _ = k + 1 := putnam_2007_a3_classOne_card k

private lemma putnam_2007_a3_actualResidue_two_card (k : ℕ) :
    Fintype.card {a : Fin (3 * k + 1) // putnam_2007_a3_actualResidue a = 2} =
      k := by
  calc
    Fintype.card {a : Fin (3 * k + 1) // putnam_2007_a3_actualResidue a = 2}
        = Fintype.card {a : Fin (3 * k + 1) // a.val % 3 = 1} :=
      Fintype.card_congr <|
        (Equiv.refl (Fin (3 * k + 1))).subtypeEquiv
          (fun a => putnam_2007_a3_actualResidue_two_iff a)
    _ = k := putnam_2007_a3_classTwo_card k

private lemma putnam_2007_a3_actualResidue_zero_card (k : ℕ) :
    Fintype.card {a : Fin (3 * k + 1) // putnam_2007_a3_actualResidue a = 0} =
      k := by
  calc
    Fintype.card {a : Fin (3 * k + 1) // putnam_2007_a3_actualResidue a = 0}
        = Fintype.card {a : Fin (3 * k + 1) // a.val % 3 = 2} :=
      Fintype.card_congr <|
        (Equiv.refl (Fin (3 * k + 1))).subtypeEquiv
          (fun a => putnam_2007_a3_actualResidue_zero_iff a)
    _ = k := putnam_2007_a3_classZero_card k

private lemma putnam_2007_a3_perm_actualResidue_one_card (k : ℕ)
    (p : Equiv.Perm (Fin (3 * k + 1))) :
    Fintype.card {i : Fin (3 * k + 1) // putnam_2007_a3_actualResidue (p i) = 1} =
      k + 1 := by
  calc
    Fintype.card {i : Fin (3 * k + 1) // putnam_2007_a3_actualResidue (p i) = 1}
        = Fintype.card {a : Fin (3 * k + 1) // putnam_2007_a3_actualResidue a = 1} :=
      Fintype.card_congr <| p.subtypeEquiv (fun _ => Iff.rfl)
    _ = k + 1 := putnam_2007_a3_actualResidue_one_card k

private lemma putnam_2007_a3_perm_actualResidue_two_card (k : ℕ)
    (p : Equiv.Perm (Fin (3 * k + 1))) :
    Fintype.card {i : Fin (3 * k + 1) // putnam_2007_a3_actualResidue (p i) = 2} =
      k := by
  calc
    Fintype.card {i : Fin (3 * k + 1) // putnam_2007_a3_actualResidue (p i) = 2}
        = Fintype.card {a : Fin (3 * k + 1) // putnam_2007_a3_actualResidue a = 2} :=
      Fintype.card_congr <| p.subtypeEquiv (fun _ => Iff.rfl)
    _ = k := putnam_2007_a3_actualResidue_two_card k

private lemma putnam_2007_a3_perm_actualResidue_zero_card (k : ℕ)
    (p : Equiv.Perm (Fin (3 * k + 1))) :
    Fintype.card {i : Fin (3 * k + 1) // putnam_2007_a3_actualResidue (p i) = 0} =
      k := by
  calc
    Fintype.card {i : Fin (3 * k + 1) // putnam_2007_a3_actualResidue (p i) = 0}
        = Fintype.card {a : Fin (3 * k + 1) // putnam_2007_a3_actualResidue a = 0} :=
      Fintype.card_congr <| p.subtypeEquiv (fun _ => Iff.rfl)
    _ = k := putnam_2007_a3_actualResidue_zero_card k

private lemma putnam_2007_a3_actualResidue_sum_zmod (k : ℕ) :
    (∑ a : Fin (3 * k + 1),
        ((putnam_2007_a3_actualResidue a : ℕ) : ZMod 3)) = 1 := by
  change (∑ a : Fin (3 * k + 1), (((a.val + 1) % 3 : ℕ) : ZMod 3)) = 1
  rw [Fin.sum_univ_eq_sum_range
    (fun i : ℕ => ((((i + 1) % 3 : ℕ) : ZMod 3))) (3 * k + 1)]
  induction k with
  | zero =>
      norm_num [putnam_2007_a3_actualResidue]
  | succ k ih =>
      have hlen : 3 * (k + 1) + 1 = (3 * k + 1) + 3 := by omega
      rw [hlen]
      rw [Finset.sum_range_succ]
      rw [Finset.sum_range_succ]
      rw [Finset.sum_range_succ]
      rw [ih]
      have h2 : ((3 * k + 1 + 1) % 3) = 2 := by
        rw [show 3 * k + 1 + 1 = 3 * k + 2 by ring]
        exact putnam_2007_a3_mod_three_mul_add_two k
      have h0 : ((3 * k + 2 + 1) % 3) = 0 := by
        rw [show 3 * k + 2 + 1 = 3 * (k + 1) by ring]
        exact Nat.mul_mod_right 3 (k + 1)
      have h1 : ((3 * k + 3 + 1) % 3) = 1 := by
        rw [show 3 * k + 3 + 1 = 3 * (k + 1) + 1 by ring]
        exact putnam_2007_a3_mod_three_mul_add_one (k + 1)
      rw [h2, h0, h1]
      native_decide

private lemma putnam_2007_a3_perm_actualResidue_sum_zmod (k : ℕ)
    (p : Equiv.Perm (Fin (3 * k + 1))) :
    (∑ i : Fin (3 * k + 1),
        ((putnam_2007_a3_actualResidue (p i) : ℕ) : ZMod 3)) = 1 := by
  simpa using
    (Equiv.sum_comp p
      (fun a : Fin (3 * k + 1) =>
        ((putnam_2007_a3_actualResidue a : ℕ) : ZMod 3))).trans
      (putnam_2007_a3_actualResidue_sum_zmod k)

private def putnam_2007_a3_zeroPositions (k : ℕ)
    (p : Equiv.Perm (Fin (3 * k + 1))) : Finset (Fin (3 * k + 1)) :=
  Finset.univ.filter fun i => putnam_2007_a3_actualResidue (p i) = 0

private lemma putnam_2007_a3_mem_zeroPositions {k : ℕ}
    (p : Equiv.Perm (Fin (3 * k + 1))) (i : Fin (3 * k + 1)) :
    i ∈ putnam_2007_a3_zeroPositions k p ↔
      putnam_2007_a3_actualResidue (p i) = 0 := by
  simp [putnam_2007_a3_zeroPositions]

private lemma putnam_2007_a3_zeroPositions_card (k : ℕ)
    (p : Equiv.Perm (Fin (3 * k + 1))) :
    (putnam_2007_a3_zeroPositions k p).card = k := by
  have hcard := putnam_2007_a3_perm_actualResidue_zero_card k p
  rw [Fintype.card_subtype] at hcard
  simpa [putnam_2007_a3_zeroPositions] using hcard

private def putnam_2007_a3_permGood (k : ℕ) (p : Equiv.Perm (Fin (3 * k + 1))) :
    Prop :=
  ∀ j : Fin (3 * k + 1),
    ¬3 ∣ ∑ i : Fin (3 * k + 1), if i ≤ j then (((p i).val : ℤ) + 1) else 0

private lemma putnam_2007_a3_actualResidue_cast_zmod {k : ℕ}
    (a : Fin (3 * k + 1)) :
    ((((a.val : ℤ) + 1 : ℤ) : ZMod 3)) =
      ((putnam_2007_a3_actualResidue a : ℕ) : ZMod 3) := by
  dsimp [putnam_2007_a3_actualResidue]
  norm_cast
  rw [ZMod.natCast_eq_natCast_iff']
  simp

private lemma putnam_2007_a3_prefix_cast_zmod (k : ℕ)
    (p : Equiv.Perm (Fin (3 * k + 1))) (j : Fin (3 * k + 1)) :
    (((∑ i : Fin (3 * k + 1), if i ≤ j then (((p i).val : ℤ) + 1) else 0 : ℤ) :
        ZMod 3)) =
      ∑ i : Fin (3 * k + 1),
        if i ≤ j then ((putnam_2007_a3_actualResidue (p i) : ℕ) : ZMod 3) else 0 := by
  rw [Int.cast_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hij : i ≤ j
  · simp only [hij, ↓reduceIte]
    exact putnam_2007_a3_actualResidue_cast_zmod (p i)
  · simp [hij]

private lemma putnam_2007_a3_permGood_iff_zmod (k : ℕ)
    (p : Equiv.Perm (Fin (3 * k + 1))) :
    putnam_2007_a3_permGood k p ↔
      ∀ j : Fin (3 * k + 1),
        (∑ i : Fin (3 * k + 1),
          if i ≤ j then ((putnam_2007_a3_actualResidue (p i) : ℕ) : ZMod 3) else 0) ≠ 0 := by
  constructor
  · intro hgood j hz
    have hcast := putnam_2007_a3_prefix_cast_zmod k p j
    have hzint :
        (((∑ i : Fin (3 * k + 1), if i ≤ j then (((p i).val : ℤ) + 1) else 0 : ℤ) :
          ZMod 3)) = 0 := by
      rwa [hcast]
    have hdiv :
        (3 : ℤ) ∣
          ∑ i : Fin (3 * k + 1), if i ≤ j then (((p i).val : ℤ) + 1) else 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd
        (∑ i : Fin (3 * k + 1), if i ≤ j then (((p i).val : ℤ) + 1) else 0) 3).mp hzint
    exact hgood j hdiv
  · intro hgood j hdiv
    have hzint :
        (((∑ i : Fin (3 * k + 1), if i ≤ j then (((p i).val : ℤ) + 1) else 0 : ℤ) :
          ZMod 3)) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd
        (∑ i : Fin (3 * k + 1), if i ≤ j then (((p i).val : ℤ) + 1) else 0) 3).mpr hdiv
    have hcast := putnam_2007_a3_prefix_cast_zmod k p j
    exact hgood j (by rwa [hcast] at hzint)

private lemma putnam_2007_a3_Iic_succ_eq_insert {n : ℕ} (j : Fin n) :
    Finset.Iic j.succ = insert j.succ (Finset.Iic j.castSucc) := by
  ext x
  simp only [Finset.mem_Iic, Finset.mem_insert]
  constructor
  · intro hxle
    by_cases hx : x = j.succ
    · exact Or.inl hx
    · right
      rw [Fin.le_def] at hxle ⊢
      have hne : x.val ≠ j.val + 1 := by
        intro hval
        apply hx
        apply Fin.ext
        simpa [Fin.val_succ] using hval
      have hxlt : x.val < j.val + 1 := Nat.lt_of_le_of_ne hxle hne
      exact Nat.le_of_lt_succ hxlt
  · rintro (rfl | hxle)
    · exact le_rfl
    · rw [Fin.le_def] at hxle ⊢
      exact Nat.le_trans hxle (Nat.le_succ j.val)

private lemma putnam_2007_a3_sum_Iic_eq_partialSum {n : ℕ}
    (f : Fin (n + 1) → ZMod 3) (j : Fin (n + 1)) :
    (∑ i ∈ Finset.Iic j, f i) = Fin.partialSum f j.succ := by
  induction j using Fin.induction with
  | zero =>
      have hIic : Finset.Iic (0 : Fin (n + 1)) = {0} := by
        ext x
        simp [Finset.mem_Iic, Fin.le_def]
      rw [hIic]
      rw [Finset.sum_singleton]
      rw [Fin.partialSum_succ]
      change f 0 = Fin.partialSum f (0 : Fin (n + 2)) + f 0
      rw [Fin.partialSum_zero]
      simp
  | succ j ih =>
      rw [putnam_2007_a3_Iic_succ_eq_insert j]
      rw [Finset.sum_insert]
      · rw [Fin.partialSum_succ]
        rw [← Fin.castSucc_succ j] at ih
        rw [ih]
        abel
      · simp [Finset.mem_Iic, Fin.le_def]

private lemma putnam_2007_a3_prefix_sum_eq_partialSum {n : ℕ}
    (f : Fin (n + 1) → ZMod 3) (j : Fin (n + 1)) :
    (∑ i : Fin (n + 1), if i ≤ j then f i else 0) =
      Fin.partialSum f j.succ := by
  rw [show (∑ i : Fin (n + 1), if i ≤ j then f i else 0) =
      ∑ i ∈ Finset.Iic j, f i by
    rw [Finset.sum_ite]
    simp only [Finset.sum_const_zero, add_zero]
    apply Finset.sum_congr
    · ext x
      simp [Finset.mem_Iic]
    · intro x hx
      rfl]
  exact putnam_2007_a3_sum_Iic_eq_partialSum f j

private lemma putnam_2007_a3_permGood_iff_partialSum (k : ℕ)
    (p : Equiv.Perm (Fin (3 * k + 1))) :
    putnam_2007_a3_permGood k p ↔
      ∀ j : Fin (3 * k + 1),
        Fin.partialSum
          (fun i : Fin (3 * k + 1) =>
            ((putnam_2007_a3_actualResidue (p i) : ℕ) : ZMod 3)) j.succ ≠ 0 := by
  rw [putnam_2007_a3_permGood_iff_zmod]
  simp_rw [putnam_2007_a3_prefix_sum_eq_partialSum]

private def putnam_2007_a3_residueZ (k : ℕ)
    (p : Equiv.Perm (Fin (3 * k + 1))) (i : Fin (3 * k + 1)) : ZMod 3 :=
  ((putnam_2007_a3_actualResidue (p i) : ℕ) : ZMod 3)

private def putnam_2007_a3_prefixState (k : ℕ)
    (p : Equiv.Perm (Fin (3 * k + 1))) (j : Fin (3 * k + 1)) : ZMod 3 :=
  Fin.partialSum (putnam_2007_a3_residueZ k p) j.succ

private def putnam_2007_a3_nonzeroCountUpTo (k : ℕ)
    (p : Equiv.Perm (Fin (3 * k + 1))) (j : Fin (3 * k + 1)) : ℕ :=
  ((Finset.Iic j).filter fun i => putnam_2007_a3_actualResidue (p i) ≠ 0).card

private lemma putnam_2007_a3_zmod_nonzero_cases {k : ℕ}
    {a : Fin (3 * k + 1)} (h : putnam_2007_a3_actualResidue a ≠ 0) :
    ((putnam_2007_a3_actualResidue a : ℕ) : ZMod 3) = 1 ∨
      ((putnam_2007_a3_actualResidue a : ℕ) : ZMod 3) = 2 := by
  rcases putnam_2007_a3_actualResidue_eq_zero_or_one_or_two a with h0 | h1 | h2
  · exact False.elim (h h0)
  · left
    rw [h1]
    norm_num
  · right
    rw [h2]
    norm_num

private lemma putnam_2007_a3_zmod_forced_toggle
    {x y : ZMod 3} (hx : x = 1 ∨ x = 2) (hy : y = 1 ∨ y = 2)
    (hxy : x + y ≠ 0) :
    x + y = -x := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · native_decide
  · exact False.elim (hxy (by native_decide))
  · exact False.elim (hxy (by native_decide))
  · native_decide

private lemma putnam_2007_a3_prefixState_parity (k : ℕ)
    (p : Equiv.Perm (Fin (3 * k + 1))) (hp : putnam_2007_a3_permGood k p) :
    ∀ j : Fin (3 * k + 1),
      putnam_2007_a3_prefixState k p j =
        if Even (putnam_2007_a3_nonzeroCountUpTo k p j) then
          -putnam_2007_a3_residueZ k p 0
        else
          putnam_2007_a3_residueZ k p 0 := by
  have hgood := (putnam_2007_a3_permGood_iff_partialSum k p).mp hp
  have hfirst : putnam_2007_a3_actualResidue (p 0) ≠ 0 := by
    intro hzero
    have hprefix0 :
        Fin.partialSum (fun i : Fin (3 * k + 1) =>
          ((putnam_2007_a3_actualResidue (p i) : ℕ) : ZMod 3)) (0 : Fin (3 * k + 1)).succ =
          ((putnam_2007_a3_actualResidue (p 0) : ℕ) : ZMod 3) := by
      rw [Fin.partialSum_succ]
      change Fin.partialSum
          (fun i : Fin (3 * k + 1) =>
            ((putnam_2007_a3_actualResidue (p i) : ℕ) : ZMod 3))
          (0 : Fin (3 * k + 2)) +
            ((putnam_2007_a3_actualResidue (p 0) : ℕ) : ZMod 3) =
          ((putnam_2007_a3_actualResidue (p 0) : ℕ) : ZMod 3)
      rw [Fin.partialSum_zero]
      simp
    exact hgood 0 (by rw [hprefix0, hzero]; norm_num)
  have hstart_cases : putnam_2007_a3_residueZ k p 0 = 1 ∨
      putnam_2007_a3_residueZ k p 0 = 2 := by
    exact putnam_2007_a3_zmod_nonzero_cases hfirst
  intro j
  induction j using Fin.induction with
  | zero =>
      have hIic : Finset.Iic (0 : Fin (3 * k + 1)) = {0} := by
        ext x
        simp [Finset.mem_Iic, Fin.le_def]
      have hcount :
          putnam_2007_a3_nonzeroCountUpTo k p 0 = 1 := by
        have hfilter :
            ({i ∈ ({0} : Finset (Fin (3 * k + 1))) |
              putnam_2007_a3_actualResidue (p i) ≠ 0}) = {0} := by
          ext x
          by_cases hx : x = 0
          · subst x
            simp [hfirst]
          · simp [hx]
        simp [putnam_2007_a3_nonzeroCountUpTo, hIic, hfilter]
      rw [putnam_2007_a3_prefixState, Fin.partialSum_succ]
      change Fin.partialSum (putnam_2007_a3_residueZ k p)
          (0 : Fin (3 * k + 2)) + putnam_2007_a3_residueZ k p 0 =
        if Even (putnam_2007_a3_nonzeroCountUpTo k p 0) then
          -putnam_2007_a3_residueZ k p 0
        else
          putnam_2007_a3_residueZ k p 0
      rw [Fin.partialSum_zero, hcount]
      simp
  | succ j ih =>
      have hcount_insert :
          putnam_2007_a3_nonzeroCountUpTo k p j.succ =
            putnam_2007_a3_nonzeroCountUpTo k p j.castSucc +
              if putnam_2007_a3_actualResidue (p j.succ) ≠ 0 then 1 else 0 := by
        simp only [putnam_2007_a3_nonzeroCountUpTo]
        rw [putnam_2007_a3_Iic_succ_eq_insert j]
        rw [Finset.filter_insert]
        by_cases hnew : putnam_2007_a3_actualResidue (p j.succ) ≠ 0
        · simp [hnew]
        · simp [hnew]
      rw [putnam_2007_a3_prefixState, Fin.partialSum_succ]
      change putnam_2007_a3_prefixState k p j.castSucc +
          putnam_2007_a3_residueZ k p j.succ =
        if Even (putnam_2007_a3_nonzeroCountUpTo k p j.succ) then
          -putnam_2007_a3_residueZ k p 0
        else
          putnam_2007_a3_residueZ k p 0
      by_cases hzero : putnam_2007_a3_actualResidue (p j.succ) = 0
      · have hres : putnam_2007_a3_residueZ k p j.succ = 0 := by
          simp [putnam_2007_a3_residueZ, hzero]
        have hcount :
            putnam_2007_a3_nonzeroCountUpTo k p j.succ =
              putnam_2007_a3_nonzeroCountUpTo k p j.castSucc := by
          rw [hcount_insert]
          simp [hzero]
        rw [hres, add_zero, hcount, ih]
      · have hres_cases : putnam_2007_a3_residueZ k p j.succ = 1 ∨
            putnam_2007_a3_residueZ k p j.succ = 2 := by
          exact putnam_2007_a3_zmod_nonzero_cases hzero
        have hcount :
            putnam_2007_a3_nonzeroCountUpTo k p j.succ =
              putnam_2007_a3_nonzeroCountUpTo k p j.castSucc + 1 := by
          rw [hcount_insert]
          simp [hzero]
        have hnew_nonzero :
            putnam_2007_a3_prefixState k p j.castSucc +
                putnam_2007_a3_residueZ k p j.succ ≠ 0 := by
          have hg := hgood j.succ
          rw [Fin.partialSum_succ] at hg
          change putnam_2007_a3_prefixState k p j.castSucc +
              putnam_2007_a3_residueZ k p j.succ ≠ 0 at hg
          exact hg
        rw [hcount, ih]
        by_cases heven : Even (putnam_2007_a3_nonzeroCountUpTo k p j.castSucc)
        · simp [heven, Nat.even_add_one]
          have hnew_nonzero' :
              -putnam_2007_a3_residueZ k p 0 +
                  putnam_2007_a3_residueZ k p j.succ ≠ 0 := by
            simpa [ih, heven] using hnew_nonzero
          have htoggle := putnam_2007_a3_zmod_forced_toggle
            (x := -putnam_2007_a3_residueZ k p 0)
            (y := putnam_2007_a3_residueZ k p j.succ) ?_ hres_cases hnew_nonzero'
          · simpa using htoggle
          · rcases hstart_cases with hs | hs <;> rw [hs] <;> native_decide
        · simp [heven, Nat.even_add_one]
          have hnew_nonzero' :
              putnam_2007_a3_residueZ k p 0 +
                  putnam_2007_a3_residueZ k p j.succ ≠ 0 := by
            simpa [ih, heven] using hnew_nonzero
          have htoggle := putnam_2007_a3_zmod_forced_toggle
            (x := putnam_2007_a3_residueZ k p 0)
            (y := putnam_2007_a3_residueZ k p j.succ) hstart_cases hres_cases hnew_nonzero'
          simpa using htoggle

private lemma putnam_2007_a3_permGood_first_actualResidue_ne_zero (k : ℕ)
    (p : Equiv.Perm (Fin (3 * k + 1))) (hp : putnam_2007_a3_permGood k p) :
    putnam_2007_a3_actualResidue (p 0) ≠ 0 := by
  have hgood0 := (putnam_2007_a3_permGood_iff_zmod k p).mp hp 0
  intro hzero
  apply hgood0
  simp [hzero]

private lemma putnam_2007_a3_zero_not_mem_zeroPositions_of_good (k : ℕ)
    (p : Equiv.Perm (Fin (3 * k + 1))) (hp : putnam_2007_a3_permGood k p) :
    (0 : Fin (3 * k + 1)) ∉ putnam_2007_a3_zeroPositions k p := by
  rw [putnam_2007_a3_mem_zeroPositions]
  exact putnam_2007_a3_permGood_first_actualResidue_ne_zero k p hp

private lemma putnam_2007_a3_nonzeroCountUpTo_last (k : ℕ)
    (p : Equiv.Perm (Fin (3 * k + 1))) :
    putnam_2007_a3_nonzeroCountUpTo k p (Fin.last (3 * k)) = 2 * k + 1 := by
  have hIic : Finset.Iic (Fin.last (3 * k)) =
      (Finset.univ : Finset (Fin (3 * k + 1))) := by
    ext x
    constructor
    · intro hx
      simp
    · intro hx
      rw [Finset.mem_Iic, Fin.le_def]
      exact Nat.le_of_lt_succ x.isLt
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin (3 * k + 1))))
    (p := fun i : Fin (3 * k + 1) => putnam_2007_a3_actualResidue (p i) = 0)
  have hzero : (Finset.filter
      (fun i : Fin (3 * k + 1) => putnam_2007_a3_actualResidue (p i) = 0)
      Finset.univ).card = k := by
    simpa [putnam_2007_a3_zeroPositions] using
      putnam_2007_a3_zeroPositions_card k p
  have huniv : (Finset.univ : Finset (Fin (3 * k + 1))).card = 3 * k + 1 := by
    simp
  have hnonzero :
      (Finset.filter
        (fun i : Fin (3 * k + 1) => putnam_2007_a3_actualResidue (p i) ≠ 0)
        Finset.univ).card = 2 * k + 1 := by
    have hsplit' :
        k + (Finset.filter
          (fun i : Fin (3 * k + 1) => putnam_2007_a3_actualResidue (p i) ≠ 0)
          Finset.univ).card = 3 * k + 1 := by
      simpa [hzero, huniv] using hsplit
    omega
  simpa [putnam_2007_a3_nonzeroCountUpTo, hIic] using hnonzero

private lemma putnam_2007_a3_permGood_first_actualResidue_eq_one (k : ℕ)
    (p : Equiv.Perm (Fin (3 * k + 1))) (hp : putnam_2007_a3_permGood k p) :
    putnam_2007_a3_actualResidue (p 0) = 1 := by
  have hpar := putnam_2007_a3_prefixState_parity k p hp (Fin.last (3 * k))
  have hcount := putnam_2007_a3_nonzeroCountUpTo_last k p
  have hprefix_total :
      putnam_2007_a3_prefixState k p (Fin.last (3 * k)) =
        ∑ i : Fin (3 * k + 1), putnam_2007_a3_residueZ k p i := by
    rw [putnam_2007_a3_prefixState]
    rw [← putnam_2007_a3_prefix_sum_eq_partialSum
      (putnam_2007_a3_residueZ k p) (Fin.last (3 * k))]
    apply Finset.sum_congr rfl
    intro i _
    have hi : i.val ≤ 3 * k := Nat.le_of_lt_succ i.isLt
    simp [Fin.le_def, hi]
  have htotal := putnam_2007_a3_perm_actualResidue_sum_zmod k p
  have htotal' :
      (∑ i : Fin (3 * k + 1), putnam_2007_a3_residueZ k p i) = 1 := by
    simpa [putnam_2007_a3_residueZ] using htotal
  have hodd : ¬Even (2 * k + 1) := by
    rintro ⟨m, hm⟩
    omega
  rw [hprefix_total, htotal', hcount] at hpar
  simp [hodd] at hpar
  have hstartZ : putnam_2007_a3_residueZ k p 0 = 1 := hpar.symm
  rcases putnam_2007_a3_actualResidue_eq_zero_or_one_or_two (p 0) with h0 | h1 | h2
  · exact False.elim ((putnam_2007_a3_permGood_first_actualResidue_ne_zero k p hp) h0)
  · exact h1
  · exfalso
    rw [putnam_2007_a3_residueZ, h2] at hstartZ
    exact (by native_decide : ¬((2 : ZMod 3) = 1)) hstartZ

private def putnam_2007_a3_wordDomainSigmaEquiv {k : ℕ}
    (r : Fin (3 * k + 1) → Fin 3) :
    (Σ c : Fin 3, {i : Fin (3 * k + 1) // r i = c}) ≃
      Fin (3 * k + 1) where
  toFun x := x.2.1
  invFun i := ⟨r i, ⟨i, rfl⟩⟩
  left_inv := by
    rintro ⟨c, i, hi⟩
    cases hi
    rfl
  right_inv := by
    intro i
    rfl

private def putnam_2007_a3_valueResidueSigmaEquiv (k : ℕ) :
    (Σ c : Fin 3,
      {a : Fin (3 * k + 1) // putnam_2007_a3_actualResidueFin a = c}) ≃
      Fin (3 * k + 1) where
  toFun x := x.2.1
  invFun a := ⟨putnam_2007_a3_actualResidueFin a, ⟨a, rfl⟩⟩
  left_inv := by
    rintro ⟨c, a, ha⟩
    cases ha
    rfl
  right_inv := by
    intro a
    rfl

private noncomputable def putnam_2007_a3_permOfResidueFiberEquiv {k : ℕ}
    (r : Fin (3 * k + 1) → Fin 3)
    (e : ∀ c : Fin 3,
      {i : Fin (3 * k + 1) // r i = c} ≃
        {a : Fin (3 * k + 1) // putnam_2007_a3_actualResidueFin a = c}) :
    Equiv.Perm (Fin (3 * k + 1)) :=
  (putnam_2007_a3_wordDomainSigmaEquiv r).symm.trans <|
    (Equiv.sigmaCongrRight e).trans (putnam_2007_a3_valueResidueSigmaEquiv k)

private noncomputable def putnam_2007_a3_residueFiberEquiv {k : ℕ}
    (r : Fin (3 * k + 1) → Fin 3) :
    {p : Equiv.Perm (Fin (3 * k + 1)) //
      ∀ i : Fin (3 * k + 1), putnam_2007_a3_actualResidueFin (p i) = r i} ≃
      (∀ c : Fin 3,
        {i : Fin (3 * k + 1) // r i = c} ≃
          {a : Fin (3 * k + 1) // putnam_2007_a3_actualResidueFin a = c}) where
  toFun p c :=
    { toFun := fun i => ⟨p.1 i.1, by
        rw [p.2 i.1, i.2]⟩
      invFun := fun a => ⟨p.1.symm a.1, by
        have hp := p.2 (p.1.symm a.1)
        rw [Equiv.apply_symm_apply] at hp
        exact hp.symm.trans a.2⟩
      left_inv := by
        intro i
        apply Subtype.ext
        simp
      right_inv := by
        intro a
        apply Subtype.ext
        simp }
  invFun e := ⟨putnam_2007_a3_permOfResidueFiberEquiv r e, by
    intro i
    change putnam_2007_a3_actualResidueFin ((e (r i) ⟨i, rfl⟩).1) = r i
    exact (e (r i) ⟨i, rfl⟩).2⟩
  left_inv := by
    intro p
    apply Subtype.ext
    ext i
    rfl
  right_inv := by
    intro e
    funext c
    apply Equiv.ext
    intro i
    apply Subtype.ext
    rcases i with ⟨i, hi⟩
    cases hi
    rfl

private def putnam_2007_a3_rankOnePred {k : ℕ}
    (q : Fin (2 * k + 1)) : Prop :=
  q = 0 ∨ Odd q.val

private def putnam_2007_a3_rankTwoPred {k : ℕ}
    (q : Fin (2 * k + 1)) : Prop :=
  q ≠ 0 ∧ Even q.val

private noncomputable def putnam_2007_a3_rankResidue {k : ℕ}
    (q : Fin (2 * k + 1)) : Fin 3 := by
  classical
  exact if putnam_2007_a3_rankOnePred q then 1 else 2

private lemma putnam_2007_a3_rankResidue_eq_one_iff {k : ℕ}
    (q : Fin (2 * k + 1)) :
    putnam_2007_a3_rankResidue q = 1 ↔
      putnam_2007_a3_rankOnePred q := by
  classical
  by_cases h : putnam_2007_a3_rankOnePred q
  · constructor
    · intro _
      exact h
    · intro _
      simp [putnam_2007_a3_rankResidue, h]
  · constructor
    · intro hEq
      exfalso
      have hv := congrArg Fin.val hEq
      simp [putnam_2007_a3_rankResidue, h] at hv
    · intro hh
      exact False.elim (h hh)

private lemma putnam_2007_a3_rankResidue_eq_two_iff {k : ℕ}
    (q : Fin (2 * k + 1)) :
    putnam_2007_a3_rankResidue q = 2 ↔
      putnam_2007_a3_rankTwoPred q := by
  classical
  by_cases h : putnam_2007_a3_rankOnePred q
  · constructor
    · intro hEq
      exfalso
      have hv := congrArg Fin.val hEq
      simp [putnam_2007_a3_rankResidue, h] at hv
    · intro htwo
      rcases h with h0 | hodd
      · exact False.elim (htwo.1 h0)
      · exact False.elim (Nat.not_even_iff_odd.mpr hodd htwo.2)
  · have hright : putnam_2007_a3_rankTwoPred q := by
      constructor
      · intro h0
        exact h (Or.inl h0)
      · exact Nat.not_odd_iff_even.mp (by
          intro ho
          exact h (Or.inr ho))
    constructor
    · intro _
      exact hright
    · intro _
      simp [putnam_2007_a3_rankResidue, h]

private lemma putnam_2007_a3_rankResidue_ne_zero {k : ℕ}
    (q : Fin (2 * k + 1)) :
    putnam_2007_a3_rankResidue q ≠ 0 := by
  classical
  dsimp [putnam_2007_a3_rankResidue]
  by_cases h : putnam_2007_a3_rankOnePred q <;> simp [h]

private def putnam_2007_a3_rankOneEquiv (k : ℕ) :
    Option (Fin k) ≃
      {q : Fin (2 * k + 1) // putnam_2007_a3_rankOnePred q} where
  toFun i :=
    match i with
    | none => ⟨0, Or.inl rfl⟩
    | some m =>
        ⟨⟨2 * m.val + 1, by
            have hlt := m.isLt
            omega⟩,
          Or.inr ⟨m.val, by ring⟩⟩
  invFun q :=
    if hq : q.1 = 0 then
      none
    else
      some ⟨q.1.val / 2, by
        rcases q.2 with h0 | hodd
        · exact False.elim (hq h0)
        · rcases hodd with ⟨m, hm⟩
          have hlt := q.1.isLt
          omega⟩
  left_inv i := by
    cases i with
    | none => rfl
    | some m =>
        have hne : (⟨2 * m.val + 1, by
            have hlt := m.isLt
            omega⟩ : Fin (2 * k + 1)) ≠ 0 := by
          intro hq
          have hv := congrArg Fin.val hq
          simp at hv
        change (if hq : (⟨2 * m.val + 1, by
            have hlt := m.isLt
            omega⟩ : Fin (2 * k + 1)) = 0 then none else
              some ⟨(2 * m.val + 1) / 2, by
                have hlt := m.isLt
                omega⟩) = some m
        rw [dif_neg hne]
        congr
        omega
  right_inv q := by
    rcases q with ⟨q, hqprop⟩
    by_cases hq0 : q = 0
    · apply Subtype.ext
      simp [hq0]
    · apply Subtype.ext
      apply Fin.ext
      rcases hqprop with h0 | hodd
      · exact False.elim (hq0 h0)
      · rcases hodd with ⟨m, hm⟩
        simp [hq0]
        omega

private lemma putnam_2007_a3_rankOne_card (k : ℕ) :
    Fintype.card {q : Fin (2 * k + 1) // putnam_2007_a3_rankOnePred q} =
      k + 1 := by
  calc
    Fintype.card {q : Fin (2 * k + 1) // putnam_2007_a3_rankOnePred q}
        = Fintype.card (Option (Fin k)) :=
      Fintype.card_congr (putnam_2007_a3_rankOneEquiv k).symm
    _ = k + 1 := by simp

private def putnam_2007_a3_rankTwoEquiv (k : ℕ) :
    Fin k ≃
      {q : Fin (2 * k + 1) // putnam_2007_a3_rankTwoPred q} where
  toFun i := ⟨⟨2 * i.val + 2, by
      have hlt := i.isLt
      omega⟩, by
    constructor
    · intro hq
      have hv := congrArg Fin.val hq
      simp at hv
    · exact ⟨i.val + 1, by ring⟩⟩
  invFun q := ⟨q.1.val / 2 - 1, by
    rcases q.2.2 with ⟨m, hm⟩
    have hpos : 0 < m := by
      by_contra hnp
      have hm0 : m = 0 := by omega
      have hq0 : q.1 = 0 := by
        apply Fin.ext
        simpa [hm0] using hm
      exact q.2.1 hq0
    have hlt := q.1.isLt
    omega⟩
  left_inv i := by
    apply Fin.ext
    simp
  right_inv q := by
    rcases q with ⟨q, hq⟩
    apply Subtype.ext
    apply Fin.ext
    rcases hq.2 with ⟨m, hm⟩
    have hpos : 0 < m := by
      by_contra hnp
      have hm0 : m = 0 := by omega
      have hq0 : q = 0 := by
        apply Fin.ext
        simpa [hm0] using hm
      exact hq.1 hq0
    simp
    omega

private lemma putnam_2007_a3_rankTwo_card (k : ℕ) :
    Fintype.card {q : Fin (2 * k + 1) // putnam_2007_a3_rankTwoPred q} =
      k := by
  simpa using (Fintype.card_congr (putnam_2007_a3_rankTwoEquiv k).symm)

private def putnam_2007_a3_nonzeroPositionsForZeros {k : ℕ}
    (S : Finset (Fin (3 * k + 1))) : Finset (Fin (3 * k + 1)) :=
  Finset.univ \ S

private lemma putnam_2007_a3_nonzeroPositionsForZeros_card {k : ℕ}
    {S : Finset (Fin (3 * k + 1))} (hS : S.card = k) :
    (putnam_2007_a3_nonzeroPositionsForZeros S).card = 2 * k + 1 := by
  rw [putnam_2007_a3_nonzeroPositionsForZeros]
  rw [Finset.card_sdiff_of_subset]
  · simp [hS]
    omega
  · intro x hx
    simp

private lemma putnam_2007_a3_mem_nonzeroPositionsForZeros {k : ℕ}
    {S : Finset (Fin (3 * k + 1))} {i : Fin (3 * k + 1)} :
    i ∈ putnam_2007_a3_nonzeroPositionsForZeros S ↔ i ∉ S := by
  simp [putnam_2007_a3_nonzeroPositionsForZeros]

private noncomputable def putnam_2007_a3_nonzeroRank {k : ℕ}
    (S : Finset (Fin (3 * k + 1))) (hS : S.card = k)
    (i : Fin (3 * k + 1)) (hi : i ∉ S) : Fin (2 * k + 1) :=
  ((putnam_2007_a3_nonzeroPositionsForZeros S).orderIsoOfFin
      (putnam_2007_a3_nonzeroPositionsForZeros_card hS)).symm
    ⟨i, by simpa [putnam_2007_a3_mem_nonzeroPositionsForZeros] using hi⟩

private lemma putnam_2007_a3_orderEmb_nonzeroRank {k : ℕ}
    (S : Finset (Fin (3 * k + 1))) (hS : S.card = k)
    (i : Fin (3 * k + 1)) (hi : i ∉ S) :
    (putnam_2007_a3_nonzeroPositionsForZeros S).orderEmbOfFin
        (putnam_2007_a3_nonzeroPositionsForZeros_card hS)
        (putnam_2007_a3_nonzeroRank S hS i hi) = i := by
  change ↑((putnam_2007_a3_nonzeroPositionsForZeros S).orderIsoOfFin
      (putnam_2007_a3_nonzeroPositionsForZeros_card hS)
      (((putnam_2007_a3_nonzeroPositionsForZeros S).orderIsoOfFin
        (putnam_2007_a3_nonzeroPositionsForZeros_card hS)).symm
        ⟨i, by simpa [putnam_2007_a3_mem_nonzeroPositionsForZeros] using hi⟩)) = i
  simp

private lemma putnam_2007_a3_nonzeroRank_orderEmb {k : ℕ}
    (S : Finset (Fin (3 * k + 1))) (hS : S.card = k)
    (q : Fin (2 * k + 1)) :
    putnam_2007_a3_nonzeroRank S hS
      ((putnam_2007_a3_nonzeroPositionsForZeros S).orderEmbOfFin
        (putnam_2007_a3_nonzeroPositionsForZeros_card hS) q)
      (by
        have hm := (putnam_2007_a3_nonzeroPositionsForZeros S).orderEmbOfFin_mem
          (putnam_2007_a3_nonzeroPositionsForZeros_card hS) q
        exact putnam_2007_a3_mem_nonzeroPositionsForZeros.mp hm) = q := by
  change ((putnam_2007_a3_nonzeroPositionsForZeros S).orderIsoOfFin
      (putnam_2007_a3_nonzeroPositionsForZeros_card hS)).symm
      ((putnam_2007_a3_nonzeroPositionsForZeros S).orderIsoOfFin
        (putnam_2007_a3_nonzeroPositionsForZeros_card hS) q) = q
  simp

private lemma putnam_2007_a3_card_Iic_filter_mem_orderEmbOfFin
    {α : Type*} [LinearOrder α] [LocallyFiniteOrderBot α]
    (s : Finset α) {m : ℕ} (hs : s.card = m) (q : Fin m) :
    ((Finset.Iic (s.orderEmbOfFin hs q)).filter fun x => x ∈ s).card =
      q.val + 1 := by
  have hset : ((Finset.Iic (s.orderEmbOfFin hs q)).filter fun x => x ∈ s) =
      (Finset.Iic q).map (s.orderEmbOfFin hs).toEmbedding := by
    ext x
    constructor
    · intro hx
      rw [Finset.mem_filter] at hx
      have hxle : x ≤ s.orderEmbOfFin hs q := by simpa using hx.1
      have hxs : x ∈ s := hx.2
      have hrange : x ∈ Set.range (s.orderEmbOfFin hs) := by
        rw [Finset.range_orderEmbOfFin]
        exact hxs
      rcases hrange with ⟨r, rfl⟩
      simp only [Finset.mem_map]
      refine ⟨r, ?_, rfl⟩
      rw [Finset.mem_Iic]
      exact (s.orderEmbOfFin hs).le_iff_le.mp hxle
    · intro hx
      rw [Finset.mem_map] at hx
      rcases hx with ⟨r, hrmem, rfl⟩
      rw [Finset.mem_Iic] at hrmem
      rw [Finset.mem_filter]
      constructor
      · rw [Finset.mem_Iic]
        exact (s.orderEmbOfFin hs).le_iff_le.mpr hrmem
      · exact s.orderEmbOfFin_mem hs r
  rw [hset, Finset.card_map]
  exact Fin.card_Iic q

private noncomputable def putnam_2007_a3_expectedResidueFin {k : ℕ}
    (S : Finset (Fin (3 * k + 1))) (hS : S.card = k)
    (i : Fin (3 * k + 1)) : Fin 3 := by
  classical
  exact if h : i ∈ S then 0 else
    putnam_2007_a3_rankResidue (putnam_2007_a3_nonzeroRank S hS i h)

private lemma putnam_2007_a3_expectedResidueFin_of_mem {k : ℕ}
    {S : Finset (Fin (3 * k + 1))} (hS : S.card = k)
    {i : Fin (3 * k + 1)} (hi : i ∈ S) :
    putnam_2007_a3_expectedResidueFin S hS i = 0 := by
  classical
  simp [putnam_2007_a3_expectedResidueFin, hi]

private lemma putnam_2007_a3_expectedResidueFin_of_notMem {k : ℕ}
    {S : Finset (Fin (3 * k + 1))} (hS : S.card = k)
    {i : Fin (3 * k + 1)} (hi : i ∉ S) :
    putnam_2007_a3_expectedResidueFin S hS i =
      putnam_2007_a3_rankResidue
        (putnam_2007_a3_nonzeroRank S hS i hi) := by
  classical
  simp [putnam_2007_a3_expectedResidueFin, hi]

private lemma putnam_2007_a3_expectedResidueFin_eq_zero_iff {k : ℕ}
    {S : Finset (Fin (3 * k + 1))} (hS : S.card = k)
    (i : Fin (3 * k + 1)) :
    putnam_2007_a3_expectedResidueFin S hS i = 0 ↔ i ∈ S := by
  classical
  by_cases hi : i ∈ S
  · simp [putnam_2007_a3_expectedResidueFin_of_mem hS hi, hi]
  · have hne := putnam_2007_a3_rankResidue_ne_zero
      (putnam_2007_a3_nonzeroRank S hS i hi)
    simp [putnam_2007_a3_expectedResidueFin_of_notMem hS hi, hi, hne]

private lemma putnam_2007_a3_expected_zero_card {k : ℕ}
    {S : Finset (Fin (3 * k + 1))} (hS : S.card = k) :
    Fintype.card
      {i : Fin (3 * k + 1) //
        putnam_2007_a3_expectedResidueFin S hS i = 0} = k := by
  calc
    Fintype.card
        {i : Fin (3 * k + 1) //
          putnam_2007_a3_expectedResidueFin S hS i = 0}
        = Fintype.card {i : Fin (3 * k + 1) // i ∈ S} :=
      Fintype.card_congr <|
        (Equiv.refl (Fin (3 * k + 1))).subtypeEquiv
          (fun i => putnam_2007_a3_expectedResidueFin_eq_zero_iff hS i)
    _ = k := by
      have hc : Fintype.card {i : Fin (3 * k + 1) // i ∈ S} = S.card := by
        simp
      exact hc.trans hS

private noncomputable def putnam_2007_a3_expectedOneEquiv {k : ℕ}
    {S : Finset (Fin (3 * k + 1))} (hS : S.card = k) :
    {i : Fin (3 * k + 1) //
      putnam_2007_a3_expectedResidueFin S hS i = 1} ≃
      {q : Fin (2 * k + 1) // putnam_2007_a3_rankOnePred q} where
  toFun i := by
    have hi_not : i.1 ∉ S := by
      intro hi
      have hzero := putnam_2007_a3_expectedResidueFin_of_mem hS hi
      rw [i.2] at hzero
      exact (by native_decide : ¬((1 : Fin 3) = 0)) hzero
    refine ⟨putnam_2007_a3_nonzeroRank S hS i.1 hi_not, ?_⟩
    exact (putnam_2007_a3_rankResidue_eq_one_iff _).mp
      (by
        simpa [putnam_2007_a3_expectedResidueFin_of_notMem hS hi_not]
          using i.2)
  invFun q := by
    let i := (putnam_2007_a3_nonzeroPositionsForZeros S).orderEmbOfFin
      (putnam_2007_a3_nonzeroPositionsForZeros_card hS) q.1
    refine ⟨i, ?_⟩
    have hi_not : i ∉ S := by
      dsimp [i]
      have hm := (putnam_2007_a3_nonzeroPositionsForZeros S).orderEmbOfFin_mem
        (putnam_2007_a3_nonzeroPositionsForZeros_card hS) q.1
      exact putnam_2007_a3_mem_nonzeroPositionsForZeros.mp hm
    rw [putnam_2007_a3_expectedResidueFin_of_notMem hS hi_not]
    rw [putnam_2007_a3_nonzeroRank_orderEmb]
    exact (putnam_2007_a3_rankResidue_eq_one_iff _).mpr q.2
  left_inv i := by
    apply Subtype.ext
    dsimp
    rw [putnam_2007_a3_orderEmb_nonzeroRank]
  right_inv q := by
    apply Subtype.ext
    dsimp
    rw [putnam_2007_a3_nonzeroRank_orderEmb]

private lemma putnam_2007_a3_expected_one_card {k : ℕ}
    {S : Finset (Fin (3 * k + 1))} (hS : S.card = k) :
    Fintype.card
      {i : Fin (3 * k + 1) //
        putnam_2007_a3_expectedResidueFin S hS i = 1} = k + 1 := by
  calc
    Fintype.card
        {i : Fin (3 * k + 1) //
          putnam_2007_a3_expectedResidueFin S hS i = 1}
        = Fintype.card
          {q : Fin (2 * k + 1) // putnam_2007_a3_rankOnePred q} :=
      Fintype.card_congr (putnam_2007_a3_expectedOneEquiv hS)
    _ = k + 1 := putnam_2007_a3_rankOne_card k

private noncomputable def putnam_2007_a3_expectedTwoEquiv {k : ℕ}
    {S : Finset (Fin (3 * k + 1))} (hS : S.card = k) :
    {i : Fin (3 * k + 1) //
      putnam_2007_a3_expectedResidueFin S hS i = 2} ≃
      {q : Fin (2 * k + 1) // putnam_2007_a3_rankTwoPred q} where
  toFun i := by
    have hi_not : i.1 ∉ S := by
      intro hi
      have hzero := putnam_2007_a3_expectedResidueFin_of_mem hS hi
      rw [i.2] at hzero
      exact (by native_decide : ¬((2 : Fin 3) = 0)) hzero
    refine ⟨putnam_2007_a3_nonzeroRank S hS i.1 hi_not, ?_⟩
    exact (putnam_2007_a3_rankResidue_eq_two_iff _).mp
      (by
        simpa [putnam_2007_a3_expectedResidueFin_of_notMem hS hi_not]
          using i.2)
  invFun q := by
    let i := (putnam_2007_a3_nonzeroPositionsForZeros S).orderEmbOfFin
      (putnam_2007_a3_nonzeroPositionsForZeros_card hS) q.1
    refine ⟨i, ?_⟩
    have hi_not : i ∉ S := by
      dsimp [i]
      have hm := (putnam_2007_a3_nonzeroPositionsForZeros S).orderEmbOfFin_mem
        (putnam_2007_a3_nonzeroPositionsForZeros_card hS) q.1
      exact putnam_2007_a3_mem_nonzeroPositionsForZeros.mp hm
    rw [putnam_2007_a3_expectedResidueFin_of_notMem hS hi_not]
    rw [putnam_2007_a3_nonzeroRank_orderEmb]
    exact (putnam_2007_a3_rankResidue_eq_two_iff _).mpr q.2
  left_inv i := by
    apply Subtype.ext
    dsimp
    rw [putnam_2007_a3_orderEmb_nonzeroRank]
  right_inv q := by
    apply Subtype.ext
    dsimp
    rw [putnam_2007_a3_nonzeroRank_orderEmb]

private lemma putnam_2007_a3_expected_two_card {k : ℕ}
    {S : Finset (Fin (3 * k + 1))} (hS : S.card = k) :
    Fintype.card
      {i : Fin (3 * k + 1) //
        putnam_2007_a3_expectedResidueFin S hS i = 2} = k := by
  calc
    Fintype.card
        {i : Fin (3 * k + 1) //
          putnam_2007_a3_expectedResidueFin S hS i = 2}
        = Fintype.card
          {q : Fin (2 * k + 1) // putnam_2007_a3_rankTwoPred q} :=
      Fintype.card_congr (putnam_2007_a3_expectedTwoEquiv hS)
    _ = k := putnam_2007_a3_rankTwo_card k

private lemma putnam_2007_a3_actualResidueFin_eq_iff {k : ℕ}
    (a : Fin (3 * k + 1)) (c : Fin 3) :
    putnam_2007_a3_actualResidueFin a = c ↔
      putnam_2007_a3_actualResidue a = c.val := by
  constructor
  · intro h
    exact congrArg Fin.val h
  · intro h
    apply Fin.ext
    simpa [putnam_2007_a3_actualResidueFin] using h

private lemma putnam_2007_a3_actualResidueFin_zero_card (k : ℕ) :
    Fintype.card
      {a : Fin (3 * k + 1) // putnam_2007_a3_actualResidueFin a = 0} =
      k := by
  calc
    Fintype.card
        {a : Fin (3 * k + 1) // putnam_2007_a3_actualResidueFin a = 0}
        = Fintype.card
          {a : Fin (3 * k + 1) // putnam_2007_a3_actualResidue a = 0} :=
      Fintype.card_congr <|
        (Equiv.refl (Fin (3 * k + 1))).subtypeEquiv
          (fun a => putnam_2007_a3_actualResidueFin_eq_iff a 0)
    _ = k := putnam_2007_a3_actualResidue_zero_card k

private lemma putnam_2007_a3_actualResidueFin_one_card (k : ℕ) :
    Fintype.card
      {a : Fin (3 * k + 1) // putnam_2007_a3_actualResidueFin a = 1} =
      k + 1 := by
  calc
    Fintype.card
        {a : Fin (3 * k + 1) // putnam_2007_a3_actualResidueFin a = 1}
        = Fintype.card
          {a : Fin (3 * k + 1) // putnam_2007_a3_actualResidue a = 1} :=
      Fintype.card_congr <|
        (Equiv.refl (Fin (3 * k + 1))).subtypeEquiv
          (fun a => putnam_2007_a3_actualResidueFin_eq_iff a 1)
    _ = k + 1 := putnam_2007_a3_actualResidue_one_card k

private lemma putnam_2007_a3_actualResidueFin_two_card (k : ℕ) :
    Fintype.card
      {a : Fin (3 * k + 1) // putnam_2007_a3_actualResidueFin a = 2} =
      k := by
  calc
    Fintype.card
        {a : Fin (3 * k + 1) // putnam_2007_a3_actualResidueFin a = 2}
        = Fintype.card
          {a : Fin (3 * k + 1) // putnam_2007_a3_actualResidue a = 2} :=
      Fintype.card_congr <|
        (Equiv.refl (Fin (3 * k + 1))).subtypeEquiv
          (fun a => putnam_2007_a3_actualResidueFin_eq_iff a 2)
    _ = k := putnam_2007_a3_actualResidue_two_card k

private lemma putnam_2007_a3_expectedResidueFiber_card {k : ℕ}
    {S : Finset (Fin (3 * k + 1))} (hS : S.card = k) :
    Fintype.card
      {p : Equiv.Perm (Fin (3 * k + 1)) //
        ∀ i : Fin (3 * k + 1),
          putnam_2007_a3_actualResidueFin (p i) =
            putnam_2007_a3_expectedResidueFin S hS i} =
      Nat.factorial (k + 1) * Nat.factorial k * Nat.factorial k := by
  let r : Fin (3 * k + 1) → Fin 3 :=
    putnam_2007_a3_expectedResidueFin S hS
  have h0 :
      Fintype.card
        ({i : Fin (3 * k + 1) // r i = 0} ≃
          {a : Fin (3 * k + 1) //
            putnam_2007_a3_actualResidueFin a = 0}) =
        Nat.factorial k := by
    let e :
        {i : Fin (3 * k + 1) // r i = 0} ≃
          {a : Fin (3 * k + 1) //
            putnam_2007_a3_actualResidueFin a = 0} :=
      Fintype.equivOfCardEq (by
        dsimp [r]
        rw [putnam_2007_a3_expected_zero_card hS,
          putnam_2007_a3_actualResidueFin_zero_card k])
    rw [Fintype.card_equiv e]
    dsimp [r]
    rw [putnam_2007_a3_expected_zero_card hS]
  have h1 :
      Fintype.card
        ({i : Fin (3 * k + 1) // r i = 1} ≃
          {a : Fin (3 * k + 1) //
            putnam_2007_a3_actualResidueFin a = 1}) =
        Nat.factorial (k + 1) := by
    let e :
        {i : Fin (3 * k + 1) // r i = 1} ≃
          {a : Fin (3 * k + 1) //
            putnam_2007_a3_actualResidueFin a = 1} :=
      Fintype.equivOfCardEq (by
        dsimp [r]
        rw [putnam_2007_a3_expected_one_card hS,
          putnam_2007_a3_actualResidueFin_one_card k])
    rw [Fintype.card_equiv e]
    dsimp [r]
    rw [putnam_2007_a3_expected_one_card hS]
  have h2 :
      Fintype.card
        ({i : Fin (3 * k + 1) // r i = 2} ≃
          {a : Fin (3 * k + 1) //
            putnam_2007_a3_actualResidueFin a = 2}) =
        Nat.factorial k := by
    let e :
        {i : Fin (3 * k + 1) // r i = 2} ≃
          {a : Fin (3 * k + 1) //
            putnam_2007_a3_actualResidueFin a = 2} :=
      Fintype.equivOfCardEq (by
        dsimp [r]
        rw [putnam_2007_a3_expected_two_card hS,
          putnam_2007_a3_actualResidueFin_two_card k])
    rw [Fintype.card_equiv e]
    dsimp [r]
    rw [putnam_2007_a3_expected_two_card hS]
  calc
    Fintype.card
        {p : Equiv.Perm (Fin (3 * k + 1)) //
          ∀ i : Fin (3 * k + 1),
            putnam_2007_a3_actualResidueFin (p i) =
              putnam_2007_a3_expectedResidueFin S hS i}
        = Fintype.card
          (∀ c : Fin 3,
            {i : Fin (3 * k + 1) // r i = c} ≃
              {a : Fin (3 * k + 1) //
                putnam_2007_a3_actualResidueFin a = c}) :=
      Fintype.card_congr (putnam_2007_a3_residueFiberEquiv r)
    _ = Nat.factorial (k + 1) * Nat.factorial k * Nat.factorial k := by
      rw [Fintype.card_pi]
      rw [Fin.prod_univ_three]
      simp [h0, h1, h2, mul_comm]

private lemma putnam_2007_a3_nonzeroCountUpTo_succ (k : ℕ)
    (p : Equiv.Perm (Fin (3 * k + 1))) (j : Fin (3 * k)) :
    putnam_2007_a3_nonzeroCountUpTo k p j.succ =
      putnam_2007_a3_nonzeroCountUpTo k p j.castSucc +
        if putnam_2007_a3_actualResidue (p j.succ) ≠ 0 then 1 else 0 := by
  simp only [putnam_2007_a3_nonzeroCountUpTo]
  rw [putnam_2007_a3_Iic_succ_eq_insert j]
  rw [Finset.filter_insert]
  by_cases hnew : putnam_2007_a3_actualResidue (p j.succ) ≠ 0
  · simp [hnew]
  · simp [hnew]

private lemma putnam_2007_a3_prefixState_succ (k : ℕ)
    (p : Equiv.Perm (Fin (3 * k + 1))) (j : Fin (3 * k)) :
    putnam_2007_a3_prefixState k p j.succ =
      putnam_2007_a3_prefixState k p j.castSucc +
        putnam_2007_a3_residueZ k p j.succ := by
  rw [putnam_2007_a3_prefixState]
  rw [Fin.partialSum_succ]
  rfl

private lemma putnam_2007_a3_nonzeroCountUpTo_orderEmb_zeroPositions
    (k : ℕ) (p : Equiv.Perm (Fin (3 * k + 1))) (q : Fin (2 * k + 1)) :
    let S := putnam_2007_a3_zeroPositions k p
    let hS : S.card = k := putnam_2007_a3_zeroPositions_card k p
    let pos := (putnam_2007_a3_nonzeroPositionsForZeros S).orderEmbOfFin
      (putnam_2007_a3_nonzeroPositionsForZeros_card hS) q
    putnam_2007_a3_nonzeroCountUpTo k p pos = q.val + 1 := by
  intro S hS pos
  have hset :
      ((Finset.Iic pos).filter fun i : Fin (3 * k + 1) =>
        putnam_2007_a3_actualResidue (p i) ≠ 0) =
        ((Finset.Iic pos).filter fun i : Fin (3 * k + 1) =>
          i ∈ putnam_2007_a3_nonzeroPositionsForZeros S) := by
    ext i
    simp [S, putnam_2007_a3_zeroPositions,
      putnam_2007_a3_nonzeroPositionsForZeros]
  calc
    putnam_2007_a3_nonzeroCountUpTo k p pos
        = ((Finset.Iic pos).filter fun i : Fin (3 * k + 1) =>
            i ∈ putnam_2007_a3_nonzeroPositionsForZeros S).card := by
          simp [putnam_2007_a3_nonzeroCountUpTo, hset]
    _ = q.val + 1 :=
      putnam_2007_a3_card_Iic_filter_mem_orderEmbOfFin
        (putnam_2007_a3_nonzeroPositionsForZeros S)
        (putnam_2007_a3_nonzeroPositionsForZeros_card hS) q

private lemma putnam_2007_a3_permGood_succ_actualResidueFin
    (k : ℕ) (p : Equiv.Perm (Fin (3 * k + 1)))
    (hp : putnam_2007_a3_permGood k p) (j : Fin (3 * k))
    (hnz : putnam_2007_a3_actualResidue (p j.succ) ≠ 0) :
    putnam_2007_a3_actualResidueFin (p j.succ) =
      if Even (putnam_2007_a3_nonzeroCountUpTo k p j.castSucc) then
        2
      else
        1 := by
  classical
  have hpar := putnam_2007_a3_prefixState_parity k p hp
  have hfirst := putnam_2007_a3_permGood_first_actualResidue_eq_one k p hp
  have hfirstZ : putnam_2007_a3_residueZ k p 0 = 1 := by
    simp [putnam_2007_a3_residueZ, hfirst]
  have hcount :
      putnam_2007_a3_nonzeroCountUpTo k p j.succ =
        putnam_2007_a3_nonzeroCountUpTo k p j.castSucc + 1 := by
    rw [putnam_2007_a3_nonzeroCountUpTo_succ]
    simp [hnz]
  have hsucc := putnam_2007_a3_prefixState_succ k p j
  have hprev := hpar j.castSucc
  have hcurr := hpar j.succ
  rw [hfirstZ] at hprev hcurr
  rw [hcount] at hcurr
  rcases putnam_2007_a3_actualResidue_eq_zero_or_one_or_two (p j.succ) with h0 | h1 | h2
  · exact False.elim (hnz h0)
  · by_cases heven : Even (putnam_2007_a3_nonzeroCountUpTo k p j.castSucc)
    · exfalso
      have hbad := hsucc
      rw [hprev, hcurr] at hbad
      simp [putnam_2007_a3_residueZ, h1, heven] at hbad
      have hodd : ¬Even (putnam_2007_a3_nonzeroCountUpTo k p j.castSucc + 1) := by
        simpa [Nat.even_add_one] using heven
      simp [hodd] at hbad
    · simp [heven]
      apply Fin.ext
      simp [putnam_2007_a3_actualResidueFin, h1]
  · by_cases heven : Even (putnam_2007_a3_nonzeroCountUpTo k p j.castSucc)
    · simp [heven]
      apply Fin.ext
      simp [putnam_2007_a3_actualResidueFin, h2]
    · exfalso
      have hbad := hsucc
      rw [hprev, hcurr] at hbad
      simp [putnam_2007_a3_residueZ, h2, heven] at hbad
      have heven' : Even (putnam_2007_a3_nonzeroCountUpTo k p j.castSucc + 1) := by
        simpa [Nat.even_add_one] using heven
      simp [heven'] at hbad
      exact (by native_decide : ¬((1 : ZMod 3) + 2 = -(1 : ZMod 3))) hbad.symm

private lemma putnam_2007_a3_permGood_actualResidueFin_orderEmb_zeroPositions
    (k : ℕ) (p : Equiv.Perm (Fin (3 * k + 1)))
    (hp : putnam_2007_a3_permGood k p) (q : Fin (2 * k + 1)) :
    let S := putnam_2007_a3_zeroPositions k p
    let hS : S.card = k := putnam_2007_a3_zeroPositions_card k p
    putnam_2007_a3_actualResidueFin
        (p ((putnam_2007_a3_nonzeroPositionsForZeros S).orderEmbOfFin
          (putnam_2007_a3_nonzeroPositionsForZeros_card hS) q)) =
      putnam_2007_a3_rankResidue q := by
  intro S hS
  let emb := (putnam_2007_a3_nonzeroPositionsForZeros S).orderEmbOfFin
    (putnam_2007_a3_nonzeroPositionsForZeros_card hS)
  have hfirst := putnam_2007_a3_permGood_first_actualResidue_eq_one k p hp
  have hzero_not : (0 : Fin (3 * k + 1)) ∉ S :=
    putnam_2007_a3_zero_not_mem_zeroPositions_of_good k p hp
  have hmem0 : (0 : Fin (3 * k + 1)) ∈
      putnam_2007_a3_nonzeroPositionsForZeros S := by
    exact putnam_2007_a3_mem_nonzeroPositionsForZeros.mpr hzero_not
  have hEmb0 : emb 0 = (0 : Fin (3 * k + 1)) := by
    have hz : 0 < 2 * k + 1 := by omega
    have hmin := Finset.orderEmbOfFin_zero
      (s := putnam_2007_a3_nonzeroPositionsForZeros S)
      (k := 2 * k + 1)
      (putnam_2007_a3_nonzeroPositionsForZeros_card hS) hz
    dsimp [emb]
    change ((putnam_2007_a3_nonzeroPositionsForZeros S).orderEmbOfFin
      (putnam_2007_a3_nonzeroPositionsForZeros_card hS) ⟨0, hz⟩) = 0
    rw [hmin]
    apply le_antisymm
    · exact (putnam_2007_a3_nonzeroPositionsForZeros S).min'_le 0 hmem0
    · exact Fin.zero_le _
  by_cases hq0 : q = 0
  · subst q
    rw [hEmb0]
    apply Fin.ext
    simp [putnam_2007_a3_actualResidueFin, hfirst,
      putnam_2007_a3_rankResidue, putnam_2007_a3_rankOnePred]
  · have hpos_ne_zero : emb q ≠ (0 : Fin (3 * k + 1)) := by
      intro hpos
      have hqpos : (0 : Fin (2 * k + 1)) < q := by
        rw [Fin.lt_def]
        have hqval : q.val ≠ 0 := by
          intro hval
          apply hq0
          apply Fin.ext
          simpa using hval
        exact Nat.pos_of_ne_zero hqval
      have hlt := emb.strictMono hqpos
      rw [hEmb0, hpos] at hlt
      exact (lt_irrefl (0 : Fin (3 * k + 1))) hlt
    rcases Fin.exists_succ_eq_of_ne_zero hpos_ne_zero with ⟨j, hj⟩
    have hcount :=
      putnam_2007_a3_nonzeroCountUpTo_orderEmb_zeroPositions k p q
    dsimp [S, hS, emb] at hcount
    have hnz_pos : putnam_2007_a3_actualResidue (p (emb q)) ≠ 0 := by
      have hm := (putnam_2007_a3_nonzeroPositionsForZeros S).orderEmbOfFin_mem
        (putnam_2007_a3_nonzeroPositionsForZeros_card hS) q
      have hnotS := putnam_2007_a3_mem_nonzeroPositionsForZeros.mp hm
      rw [putnam_2007_a3_mem_zeroPositions] at hnotS
      exact hnotS
    have hlocal := putnam_2007_a3_permGood_succ_actualResidueFin
      k p hp j (by simpa [hj] using hnz_pos)
    have hcount_succ := putnam_2007_a3_nonzeroCountUpTo_succ k p j
    have hprev_count :
        putnam_2007_a3_nonzeroCountUpTo k p j.castSucc = q.val := by
      have hcount' : putnam_2007_a3_nonzeroCountUpTo k p j.succ = q.val + 1 := by
        simpa [hj] using hcount
      have hsucc' :
          putnam_2007_a3_nonzeroCountUpTo k p j.succ =
            putnam_2007_a3_nonzeroCountUpTo k p j.castSucc + 1 := by
          have hnz_j : putnam_2007_a3_actualResidue (p j.succ) ≠ 0 := by
            simpa [hj] using hnz_pos
          rw [hcount_succ]
          simp [hnz_j]
      omega
    rw [← hj]
    rw [hlocal]
    rw [hprev_count]
    by_cases heven : Even q.val
    · have hrank :
          putnam_2007_a3_rankResidue q = 2 :=
        (putnam_2007_a3_rankResidue_eq_two_iff q).mpr ⟨hq0, heven⟩
      simp [heven, hrank]
    · have hodd : Odd q.val := Nat.not_even_iff_odd.mp heven
      have hrank :
          putnam_2007_a3_rankResidue q = 1 :=
        (putnam_2007_a3_rankResidue_eq_one_iff q).mpr (Or.inr hodd)
      simp [heven, hrank]

private lemma putnam_2007_a3_permGood_expectedResidueFin
    (k : ℕ) (p : Equiv.Perm (Fin (3 * k + 1)))
    (hp : putnam_2007_a3_permGood k p) :
    ∀ i : Fin (3 * k + 1),
      putnam_2007_a3_actualResidueFin (p i) =
        putnam_2007_a3_expectedResidueFin
          (putnam_2007_a3_zeroPositions k p)
          (putnam_2007_a3_zeroPositions_card k p) i := by
  intro i
  let S := putnam_2007_a3_zeroPositions k p
  let hS : S.card = k := putnam_2007_a3_zeroPositions_card k p
  by_cases hi : i ∈ S
  · have hzero : putnam_2007_a3_actualResidue (p i) = 0 := by
      simpa [S, putnam_2007_a3_mem_zeroPositions] using hi
    rw [putnam_2007_a3_expectedResidueFin_of_mem hS hi]
    apply Fin.ext
    simp [putnam_2007_a3_actualResidueFin, hzero]
  · let q := putnam_2007_a3_nonzeroRank S hS i hi
    have hpos := putnam_2007_a3_orderEmb_nonzeroRank S hS i hi
    have hrank :=
      putnam_2007_a3_permGood_actualResidueFin_orderEmb_zeroPositions
        k p hp q
    dsimp [S, hS, q] at hrank
    rw [hpos] at hrank
    rw [putnam_2007_a3_expectedResidueFin_of_notMem hS hi]
    exact hrank

private noncomputable def putnam_2007_a3_expectedResidueZ {k : ℕ}
    (S : Finset (Fin (3 * k + 1))) (hS : S.card = k)
    (i : Fin (3 * k + 1)) : ZMod 3 :=
  ((putnam_2007_a3_expectedResidueFin S hS i).val : ZMod 3)

private noncomputable def putnam_2007_a3_expectedPrefixState {k : ℕ}
    (S : Finset (Fin (3 * k + 1))) (hS : S.card = k)
    (j : Fin (3 * k + 1)) : ZMod 3 :=
  Fin.partialSum (putnam_2007_a3_expectedResidueZ S hS) j.succ

private noncomputable def putnam_2007_a3_expectedNonzeroCountUpTo {k : ℕ}
    (S : Finset (Fin (3 * k + 1))) (hS : S.card = k)
    (j : Fin (3 * k + 1)) : ℕ :=
  ((Finset.Iic j).filter fun i =>
    putnam_2007_a3_expectedResidueFin S hS i ≠ 0).card

private lemma putnam_2007_a3_expectedNonzeroCountUpTo_succ {k : ℕ}
    {S : Finset (Fin (3 * k + 1))} (hS : S.card = k) (j : Fin (3 * k)) :
    putnam_2007_a3_expectedNonzeroCountUpTo S hS j.succ =
      putnam_2007_a3_expectedNonzeroCountUpTo S hS j.castSucc +
        if putnam_2007_a3_expectedResidueFin S hS j.succ ≠ 0 then 1 else 0 := by
  simp only [putnam_2007_a3_expectedNonzeroCountUpTo]
  rw [putnam_2007_a3_Iic_succ_eq_insert j]
  rw [Finset.filter_insert]
  by_cases hnew : putnam_2007_a3_expectedResidueFin S hS j.succ ≠ 0
  · simp [hnew]
  · simp [hnew]

private lemma putnam_2007_a3_expectedPrefixState_succ {k : ℕ}
    {S : Finset (Fin (3 * k + 1))} (hS : S.card = k) (j : Fin (3 * k)) :
    putnam_2007_a3_expectedPrefixState S hS j.succ =
      putnam_2007_a3_expectedPrefixState S hS j.castSucc +
        putnam_2007_a3_expectedResidueZ S hS j.succ := by
  rw [putnam_2007_a3_expectedPrefixState]
  rw [Fin.partialSum_succ]
  rfl

private lemma putnam_2007_a3_expectedNonzeroCountUpTo_rank_add_one {k : ℕ}
    {S : Finset (Fin (3 * k + 1))} (hS : S.card = k)
    {i : Fin (3 * k + 1)} (hi : i ∉ S) :
    putnam_2007_a3_expectedNonzeroCountUpTo S hS i =
      (putnam_2007_a3_nonzeroRank S hS i hi).val + 1 := by
  let q := putnam_2007_a3_nonzeroRank S hS i hi
  have hpos := putnam_2007_a3_orderEmb_nonzeroRank S hS i hi
  have hset :
      ((Finset.Iic i).filter fun x : Fin (3 * k + 1) =>
        putnam_2007_a3_expectedResidueFin S hS x ≠ 0) =
        ((Finset.Iic i).filter fun x : Fin (3 * k + 1) =>
          x ∈ putnam_2007_a3_nonzeroPositionsForZeros S) := by
    ext x
    by_cases hx : x ∈ S
    · have hzero := putnam_2007_a3_expectedResidueFin_of_mem hS hx
      simp [putnam_2007_a3_nonzeroPositionsForZeros, hx, hzero]
    · have hnez : putnam_2007_a3_expectedResidueFin S hS x ≠ 0 := by
        rw [putnam_2007_a3_expectedResidueFin_of_notMem hS hx]
        exact putnam_2007_a3_rankResidue_ne_zero _
      simp [putnam_2007_a3_nonzeroPositionsForZeros, hx, hnez]
  calc
    putnam_2007_a3_expectedNonzeroCountUpTo S hS i
        = ((Finset.Iic i).filter fun x : Fin (3 * k + 1) =>
            x ∈ putnam_2007_a3_nonzeroPositionsForZeros S).card := by
          simp [putnam_2007_a3_expectedNonzeroCountUpTo, hset]
    _ = q.val + 1 := by
      rw [← hpos]
      exact putnam_2007_a3_card_Iic_filter_mem_orderEmbOfFin
        (putnam_2007_a3_nonzeroPositionsForZeros S)
        (putnam_2007_a3_nonzeroPositionsForZeros_card hS) q

private lemma putnam_2007_a3_expectedPrefixState_parity {k : ℕ}
    {S : Finset (Fin (3 * k + 1))} (hS : S.card = k)
    (h0S : (0 : Fin (3 * k + 1)) ∉ S) :
    ∀ j : Fin (3 * k + 1),
      putnam_2007_a3_expectedPrefixState S hS j =
        if Even (putnam_2007_a3_expectedNonzeroCountUpTo S hS j) then
          -(1 : ZMod 3)
        else
          1 := by
  intro j
  induction j using Fin.induction with
  | zero =>
      have hres0 :
          putnam_2007_a3_expectedResidueFin S hS 0 = 1 := by
        rw [putnam_2007_a3_expectedResidueFin_of_notMem hS h0S]
        have hrank0 :
            putnam_2007_a3_nonzeroRank S hS 0 h0S = 0 := by
          apply ((putnam_2007_a3_nonzeroPositionsForZeros S).orderEmbOfFin
            (putnam_2007_a3_nonzeroPositionsForZeros_card hS)).injective
          rw [putnam_2007_a3_orderEmb_nonzeroRank]
          have hmem0 : (0 : Fin (3 * k + 1)) ∈
              putnam_2007_a3_nonzeroPositionsForZeros S :=
            putnam_2007_a3_mem_nonzeroPositionsForZeros.mpr h0S
          have hz : 0 < 2 * k + 1 := by omega
          have hmin := Finset.orderEmbOfFin_zero
            (s := putnam_2007_a3_nonzeroPositionsForZeros S)
            (k := 2 * k + 1)
            (putnam_2007_a3_nonzeroPositionsForZeros_card hS) hz
          symm
          change ((putnam_2007_a3_nonzeroPositionsForZeros S).orderEmbOfFin
            (putnam_2007_a3_nonzeroPositionsForZeros_card hS) ⟨0, hz⟩) = 0
          rw [hmin]
          apply le_antisymm
          · exact (putnam_2007_a3_nonzeroPositionsForZeros S).min'_le 0 hmem0
          · exact Fin.zero_le _
        rw [hrank0]
        simp [putnam_2007_a3_rankResidue, putnam_2007_a3_rankOnePred]
      have hcount0 :
          putnam_2007_a3_expectedNonzeroCountUpTo S hS 0 = 1 := by
        have hIic : Finset.Iic (0 : Fin (3 * k + 1)) = {0} := by
          ext x
          simp [Finset.mem_Iic, Fin.le_def]
        have hfilter :
            ({i ∈ ({0} : Finset (Fin (3 * k + 1))) |
              putnam_2007_a3_expectedResidueFin S hS i ≠ 0}) = {0} := by
          ext x
          by_cases hx : x = 0
          · subst x
            simp [hres0]
          · simp [hx]
        simp [putnam_2007_a3_expectedNonzeroCountUpTo, hIic, hfilter]
      rw [putnam_2007_a3_expectedPrefixState, Fin.partialSum_succ]
      change Fin.partialSum (putnam_2007_a3_expectedResidueZ S hS)
          (0 : Fin (3 * k + 2)) +
            putnam_2007_a3_expectedResidueZ S hS 0 =
        if Even (putnam_2007_a3_expectedNonzeroCountUpTo S hS 0) then
          -(1 : ZMod 3)
        else
          1
      rw [Fin.partialSum_zero, hcount0]
      simp [putnam_2007_a3_expectedResidueZ, hres0]
  | succ j ih =>
      have hsucc := putnam_2007_a3_expectedPrefixState_succ hS j
      by_cases hz : putnam_2007_a3_expectedResidueFin S hS j.succ = 0
      · have hcount :
            putnam_2007_a3_expectedNonzeroCountUpTo S hS j.succ =
              putnam_2007_a3_expectedNonzeroCountUpTo S hS j.castSucc := by
          rw [putnam_2007_a3_expectedNonzeroCountUpTo_succ]
          simp [hz]
        rw [hsucc, ih, hcount]
        simp [putnam_2007_a3_expectedResidueZ, hz]
      · have hnotS : j.succ ∉ S := by
          intro hmem
          exact hz (putnam_2007_a3_expectedResidueFin_of_mem hS hmem)
        let q := putnam_2007_a3_nonzeroRank S hS j.succ hnotS
        have hcount_rank :=
          putnam_2007_a3_expectedNonzeroCountUpTo_rank_add_one hS hnotS
        have hcount_succ :
            putnam_2007_a3_expectedNonzeroCountUpTo S hS j.succ =
              putnam_2007_a3_expectedNonzeroCountUpTo S hS j.castSucc + 1 := by
          rw [putnam_2007_a3_expectedNonzeroCountUpTo_succ]
          simp [hz]
        have hprev_count :
            putnam_2007_a3_expectedNonzeroCountUpTo S hS j.castSucc = q.val := by
          omega
        rw [hsucc, ih, hprev_count]
        have hres :
            putnam_2007_a3_expectedResidueFin S hS j.succ =
              putnam_2007_a3_rankResidue q := by
          rw [putnam_2007_a3_expectedResidueFin_of_notMem hS hnotS]
        have hcount_curr :
            putnam_2007_a3_expectedNonzeroCountUpTo S hS j.succ = q.val + 1 := by
          exact hcount_rank
        rw [hcount_curr]
        by_cases heven : Even q.val
        · have hq0 : q ≠ 0 := by
            intro hq
            have hprev_zero : putnam_2007_a3_expectedNonzeroCountUpTo S hS j.castSucc = 0 := by
              rw [hprev_count, hq]
              rfl
            have hcount0 : 0 < putnam_2007_a3_expectedNonzeroCountUpTo S hS j.castSucc := by
              have hIic0 : (0 : Fin (3 * k + 1)) ∈ Finset.Iic j.castSucc := by
                simp [Finset.mem_Iic, Fin.le_def]
              have hres0_ne :
                  putnam_2007_a3_expectedResidueFin S hS 0 ≠ 0 := by
                rw [putnam_2007_a3_expectedResidueFin_of_notMem hS h0S]
                exact putnam_2007_a3_rankResidue_ne_zero _
              exact Finset.card_pos.mpr
                ⟨0, by
                  simp [hIic0, hres0_ne]⟩
            omega
          have hrank :
              putnam_2007_a3_rankResidue q = 2 :=
            (putnam_2007_a3_rankResidue_eq_two_iff q).mpr ⟨hq0, heven⟩
          have hodd : ¬Even (q.val + 1) := by
            simpa [Nat.even_add_one] using heven
          change (if Even q.val then -(1 : ZMod 3) else 1) +
              (((putnam_2007_a3_expectedResidueFin S hS j.succ).val : ℕ) : ZMod 3) =
            if Even (q.val + 1) then -(1 : ZMod 3) else 1
          rw [hres, hrank, if_pos heven, if_neg hodd]
          native_decide
        · have hoddq : Odd q.val := Nat.not_even_iff_odd.mp heven
          have hrank :
              putnam_2007_a3_rankResidue q = 1 :=
            (putnam_2007_a3_rankResidue_eq_one_iff q).mpr (Or.inr hoddq)
          have heven_succ : Even (q.val + 1) := by
            simpa [Nat.even_add_one] using heven
          change (if Even q.val then -(1 : ZMod 3) else 1) +
              (((putnam_2007_a3_expectedResidueFin S hS j.succ).val : ℕ) : ZMod 3) =
            if Even (q.val + 1) then -(1 : ZMod 3) else 1
          rw [hres, hrank, if_neg heven, if_pos heven_succ]
          native_decide

private lemma putnam_2007_a3_expectedResidue_permGood {k : ℕ}
    {S : Finset (Fin (3 * k + 1))} (hS : S.card = k)
    (h0S : (0 : Fin (3 * k + 1)) ∉ S)
    (p : Equiv.Perm (Fin (3 * k + 1)))
    (hp :
      ∀ i : Fin (3 * k + 1),
        putnam_2007_a3_actualResidueFin (p i) =
          putnam_2007_a3_expectedResidueFin S hS i) :
    putnam_2007_a3_permGood k p := by
  rw [putnam_2007_a3_permGood_iff_partialSum]
  intro j
  change Fin.partialSum (putnam_2007_a3_residueZ k p) j.succ ≠ 0
  have hprefix :
      Fin.partialSum (putnam_2007_a3_residueZ k p) j.succ =
        putnam_2007_a3_expectedPrefixState S hS j := by
    rw [← putnam_2007_a3_prefix_sum_eq_partialSum
      (putnam_2007_a3_residueZ k p) j]
    rw [putnam_2007_a3_expectedPrefixState]
    rw [← putnam_2007_a3_prefix_sum_eq_partialSum
      (putnam_2007_a3_expectedResidueZ S hS) j]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hij : i ≤ j
    · simp only [hij, ↓reduceIte]
      have hv := congrArg Fin.val (hp i)
      exact by
        simp [putnam_2007_a3_residueZ, putnam_2007_a3_expectedResidueZ,
          putnam_2007_a3_actualResidueFin] at hv ⊢
        exact congrArg (fun n : ℕ => (n : ZMod 3)) hv
    · simp [hij]
  rw [hprefix]
  have hpar := putnam_2007_a3_expectedPrefixState_parity hS h0S j
  rw [hpar]
  by_cases heven : Even (putnam_2007_a3_expectedNonzeroCountUpTo S hS j)
  · simp [heven]
  · simp [heven]

private def putnam_2007_a3_zeroChoice (k : ℕ) : Type :=
  {S : Finset (Fin (3 * k + 1)) // S.card = k ∧ (0 : Fin (3 * k + 1)) ∉ S}

private instance putnam_2007_a3_zeroChoice_fintype (k : ℕ) :
    Fintype (putnam_2007_a3_zeroChoice k) := by
  unfold putnam_2007_a3_zeroChoice
  infer_instance

private lemma putnam_2007_a3_zeroChoice_card (k : ℕ) :
    Fintype.card (putnam_2007_a3_zeroChoice k) = Nat.choose (3 * k) k := by
  classical
  have hsets :
      ({S : Finset (Fin (3 * k + 1)) |
        S.card = k ∧ (0 : Fin (3 * k + 1)) ∉ S} :
        Finset (Finset (Fin (3 * k + 1)))) =
        (Finset.univ.erase (0 : Fin (3 * k + 1))).powersetCard k := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_powersetCard]
    constructor
    · rintro ⟨hcard, h0⟩
      exact ⟨by
          intro x hx
          simp
          intro hx0
          exact h0 (by simpa [hx0] using hx),
        hcard⟩
    · rintro ⟨hsub, hcard⟩
      refine ⟨hcard, ?_⟩
      intro h0
      have := hsub h0
      simp at this
  unfold putnam_2007_a3_zeroChoice
  rw [Fintype.subtype_card
    ({S : Finset (Fin (3 * k + 1)) |
      S.card = k ∧ (0 : Fin (3 * k + 1)) ∉ S})
    (by intro S; simp)]
  rw [hsets, Finset.card_powersetCard]
  simp

private noncomputable def putnam_2007_a3_goodPermEquiv (k : ℕ) :
    {p : Equiv.Perm (Fin (3 * k + 1)) // putnam_2007_a3_permGood k p} ≃
      (Σ Z : putnam_2007_a3_zeroChoice k,
        {p : Equiv.Perm (Fin (3 * k + 1)) //
          ∀ i : Fin (3 * k + 1),
            putnam_2007_a3_actualResidueFin (p i) =
              putnam_2007_a3_expectedResidueFin Z.1 Z.2.1 i}) where
  toFun p :=
    ⟨⟨putnam_2007_a3_zeroPositions k p.1,
        putnam_2007_a3_zeroPositions_card k p.1,
        putnam_2007_a3_zero_not_mem_zeroPositions_of_good k p.1 p.2⟩,
      ⟨p.1, putnam_2007_a3_permGood_expectedResidueFin k p.1 p.2⟩⟩
  invFun Z :=
    ⟨Z.2.1,
      putnam_2007_a3_expectedResidue_permGood Z.1.2.1 Z.1.2.2 Z.2.1 Z.2.2⟩
  left_inv p := by
    apply Subtype.ext
    rfl
  right_inv Z := by
    rcases Z with ⟨⟨S, hS, h0S⟩, p, hp⟩
    have hZ :
        (⟨putnam_2007_a3_zeroPositions k p,
          putnam_2007_a3_zeroPositions_card k p,
          putnam_2007_a3_zero_not_mem_zeroPositions_of_good k p
            (putnam_2007_a3_expectedResidue_permGood hS h0S p hp)⟩ :
          putnam_2007_a3_zeroChoice k) = ⟨S, hS, h0S⟩ := by
      apply Subtype.ext
      ext i
      constructor
      · intro hi
        have hres : putnam_2007_a3_actualResidue (p i) = 0 := by
          simpa [putnam_2007_a3_mem_zeroPositions] using hi
        have hfin : putnam_2007_a3_actualResidueFin (p i) = 0 :=
          (putnam_2007_a3_actualResidueFin_eq_iff (p i) 0).mpr hres
        rw [hp i] at hfin
        exact (putnam_2007_a3_expectedResidueFin_eq_zero_iff hS i).mp hfin
      · intro hi
        have hfin :
            putnam_2007_a3_expectedResidueFin S hS i = 0 :=
          (putnam_2007_a3_expectedResidueFin_eq_zero_iff hS i).mpr hi
        rw [← hp i] at hfin
        have hres : putnam_2007_a3_actualResidue (p i) = 0 :=
          (putnam_2007_a3_actualResidueFin_eq_iff (p i) 0).mp hfin
        simpa [putnam_2007_a3_mem_zeroPositions] using hres
    cases hZ
    apply Sigma.ext rfl
    exact heq_of_eq (Subtype.ext rfl)

private lemma putnam_2007_a3_goodPerm_ncard (k : ℕ) :
    ({p : Equiv.Perm (Fin (3 * k + 1)) | putnam_2007_a3_permGood k p} :
      Set (Equiv.Perm (Fin (3 * k + 1)))).ncard =
      Nat.choose (3 * k) k * Nat.factorial (k + 1) *
        Nat.factorial k * Nat.factorial k := by
  classical
  rw [← Nat.card_coe_set_eq]
  change Nat.card
      {p : Equiv.Perm (Fin (3 * k + 1)) // putnam_2007_a3_permGood k p} =
    Nat.choose (3 * k) k * Nat.factorial (k + 1) *
      Nat.factorial k * Nat.factorial k
  rw [Nat.card_congr (putnam_2007_a3_goodPermEquiv k)]
  rw [Nat.card_eq_fintype_card]
  rw [Fintype.card_sigma]
  have hfiber :
      ∀ Z : putnam_2007_a3_zeroChoice k,
        Fintype.card
          {p : Equiv.Perm (Fin (3 * k + 1)) //
            ∀ i : Fin (3 * k + 1),
              putnam_2007_a3_actualResidueFin (p i) =
                putnam_2007_a3_expectedResidueFin Z.1 Z.2.1 i} =
          Nat.factorial (k + 1) * Nat.factorial k * Nat.factorial k := by
    intro Z
    exact putnam_2007_a3_expectedResidueFiber_card Z.2.1
  simp [hfiber, putnam_2007_a3_zeroChoice_card, mul_assoc]

private noncomputable def putnam_2007_a3_permFun (n : ℕ)
    (p : Equiv.Perm (Fin n)) : Fin n → ℤ :=
  (putnam_2007_a3_ofPerm n p).1

private lemma putnam_2007_a3_goodSet_eq_image_perm (k : ℕ) :
    ({f : Fin (3 * k + 1) → ℤ |
      (∀ y : ℕ, 1 ≤ y → y ≤ 3 * k + 1 → ∃! x : Fin (3 * k + 1), f x = (y : ℤ)) ∧
        ∀ j : Fin (3 * k + 1), ¬3 ∣ ∑ i : Fin (3 * k + 1), if i ≤ j then f i else 0} :
        Set (Fin (3 * k + 1) → ℤ)) =
      (putnam_2007_a3_permFun (3 * k + 1)) ''
        {p : Equiv.Perm (Fin (3 * k + 1)) | putnam_2007_a3_permGood k p} := by
  ext f
  constructor
  · rintro ⟨hperm, hgood⟩
    let fp : putnam_2007_a3_permSet (3 * k + 1) := ⟨f, hperm⟩
    let p := putnam_2007_a3_toPerm fp
    refine ⟨p, ?_, ?_⟩
    · intro j hdiv
      have hright := (putnam_2007_a3_permEquiv (3 * k + 1)).right_inv fp
      have hfun :
          (putnam_2007_a3_ofPerm (3 * k + 1) p).1 = f := by
        exact congrArg Subtype.val hright
      have hsum :
          (∑ i : Fin (3 * k + 1), if i ≤ j then f i else 0) =
            ∑ i : Fin (3 * k + 1),
              if i ≤ j then (((p i).val : ℤ) + 1) else 0 := by
        apply Finset.sum_congr rfl
        intro i _
        by_cases hij : i ≤ j
        · have hi := congrFun hfun i
          simp [hij, putnam_2007_a3_ofPerm] at hi ⊢
          exact hi.symm
        · simp [hij]
      exact hgood j (by simpa [hsum] using hdiv)
    · exact congrArg Subtype.val ((putnam_2007_a3_permEquiv (3 * k + 1)).right_inv fp)
  · rintro ⟨p, hgood, rfl⟩
    refine ⟨(putnam_2007_a3_ofPerm (3 * k + 1) p).2, ?_⟩
    intro j hdiv
    exact hgood j (by simpa [putnam_2007_a3_permFun, putnam_2007_a3_ofPerm] using hdiv)

private lemma putnam_2007_a3_goodSet_ncard_eq_goodPerm_ncard (k : ℕ) :
    ({f : Fin (3 * k + 1) → ℤ |
      (∀ y : ℕ, 1 ≤ y → y ≤ 3 * k + 1 → ∃! x : Fin (3 * k + 1), f x = (y : ℤ)) ∧
        ∀ j : Fin (3 * k + 1), ¬3 ∣ ∑ i : Fin (3 * k + 1), if i ≤ j then f i else 0} :
        Set (Fin (3 * k + 1) → ℤ)).ncard =
      ({p : Equiv.Perm (Fin (3 * k + 1)) | putnam_2007_a3_permGood k p} :
        Set (Equiv.Perm (Fin (3 * k + 1)))).ncard := by
  rw [putnam_2007_a3_goodSet_eq_image_perm]
  rw [Set.ncard_image_of_injective]
  intro p q hpq
  apply (putnam_2007_a3_permEquiv (3 * k + 1)).injective
  apply Subtype.ext
  exact hpq

abbrev putnam_2007_a3_solution : ℕ → ℚ :=
  fun k ↦ (Nat.factorial k * Nat.factorial (k + 1) : ℚ) /
    ((3 * k + 1) * Nat.factorial (2 * k))

private lemma putnam_2007_a3_probability_identity (k : ℕ) :
    ((Nat.choose (3 * k) k * Nat.factorial (k + 1) *
        Nat.factorial k * Nat.factorial k : ℕ) : ℚ) =
      (Nat.factorial (3 * k + 1) : ℚ) * putnam_2007_a3_solution k := by
  have hk_le : k ≤ 3 * k := by omega
  have hsub : 3 * k - k = 2 * k := by omega
  have hchoose_nat := Nat.choose_mul_factorial_mul_factorial hk_le
  rw [hsub] at hchoose_nat
  have hchoose_q :
      (Nat.choose (3 * k) k : ℚ) * (Nat.factorial k : ℚ) *
          (Nat.factorial (2 * k) : ℚ) = (Nat.factorial (3 * k) : ℚ) := by
    have hcast := congrArg (fun n : ℕ => (n : ℚ)) hchoose_nat
    simpa only [Nat.cast_mul] using hcast
  have hfact_q :
      (Nat.factorial (3 * k + 1) : ℚ) =
        (3 * k + 1 : ℚ) * (Nat.factorial (3 * k) : ℚ) := by
    rw [show 3 * k + 1 = (3 * k).succ by omega]
    simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat]
    ring
  have hden1 : (3 * k + 1 : ℚ) ≠ 0 := by positivity
  have hden2 : (Nat.factorial (2 * k) : ℚ) ≠ 0 := by positivity
  rw [putnam_2007_a3_solution, hfact_q]
  field_simp [hden1, hden2]
  rw [← hchoose_q]
  simp only [Nat.cast_mul]
  ring
-- fun k ↦ (k)! * (k + 1)! / ((3 * k + 1) * (2 * k)!)
/--
Let $k$ be a positive integer. Suppose that the integers $1, 2, 3, \dots, 3k+1$ are written down in random order. What is the probability that at no time during this process, the sum of the integers that have been written up to that time is a positive integer divisible by $3$? Your answer should be in closed form, but may include factorials.
-/
theorem putnam_2007_a3
(k : ℕ)
(kpos : k > 0)
(perms : Set (Fin (3 * k + 1) → ℤ))
(goodperms : Set (Fin (3 * k + 1) → ℤ))
(hgoodperms : goodperms = {f ∈ perms | ¬∃ j : Fin (3 * k + 1), 3 ∣ ∑ i : Fin (3 * k + 1), ite (i ≤ j) (f i) 0})
(hperms : perms = {f : Fin (3 * k + 1) → ℤ | ∀ y ∈ Icc 1 (3 * k + 1), ∃! x : Fin (3 * k + 1), f x = y})
: (goodperms.ncard = perms.ncard * (putnam_2007_a3_solution k)) :=
by
  classical
  have _hkpos : k > 0 := kpos
  subst goodperms
  subst perms
  simp only [Set.mem_setOf_eq, not_exists]
  simp
  rw [putnam_2007_a3_goodSet_ncard_eq_goodPerm_ncard k]
  change
    (({p : Equiv.Perm (Fin (3 * k + 1)) | putnam_2007_a3_permGood k p} :
        Set (Equiv.Perm (Fin (3 * k + 1)))).ncard : ℚ) =
      ((putnam_2007_a3_permSet (3 * k + 1)).ncard : ℚ) *
        putnam_2007_a3_solution k
  rw [putnam_2007_a3_permSet_ncard]
  simp [putnam_2007_a3_solution]
  suffices hnum :
      (({p : Equiv.Perm (Fin (3 * k + 1)) | putnam_2007_a3_permGood k p} :
          Set (Equiv.Perm (Fin (3 * k + 1)))).ncard : ℚ) =
        ((Nat.choose (3 * k) k * Nat.factorial (k + 1) *
            Nat.factorial k * Nat.factorial k : ℕ) : ℚ) by
    rw [hnum]
    exact putnam_2007_a3_probability_identity k
  exact_mod_cast putnam_2007_a3_goodPerm_ncard k
