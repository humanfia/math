import Mathlib

open Matrix Function Real Topology Filter

private lemma sign_eq_signAux_fin {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    Equiv.Perm.sign σ = Equiv.Perm.signAux σ := by
  refine σ.swap_induction_on ?base ?step
  · simp [Equiv.Perm.signAux_one]
  · intro tau i j hne h_eq
    rw [Equiv.Perm.signAux_mul, Equiv.Perm.sign_mul, h_eq,
      Equiv.Perm.sign_swap hne, Equiv.Perm.signAux_swap hne]

private def mul3Perm (m : ℕ) : Equiv.Perm (Fin (6 * m + 4)) where
  toFun i := ⟨(3 * i.val) % (6 * m + 4), Nat.mod_lt _ (by omega)⟩
  invFun i := ⟨((4 * m + 3) * i.val) % (6 * m + 4), Nat.mod_lt _ (by omega)⟩
  left_inv i := by
    apply Fin.ext
    simp only
    have hmod :
        ((4 * m + 3) * ((3 * i.val) % (6 * m + 4))) % (6 * m + 4)
          = i.val := by
      have hi : i.val < 6 * m + 4 := i.isLt
      have hcong :
          (4 * m + 3) * ((3 * i.val) % (6 * m + 4)) ≡ i.val [MOD 6 * m + 4] := by
        calc
          (4 * m + 3) * ((3 * i.val) % (6 * m + 4))
              ≡ (4 * m + 3) * (3 * i.val) [MOD 6 * m + 4] := by
                exact Nat.ModEq.mul_left _ (Nat.mod_modEq _ _)
          _ = (12 * m + 9) * i.val := by ring
          _ = (6 * m + 4) * (2 * i.val) + i.val := by ring
          _ ≡ i.val [MOD 6 * m + 4] := Nat.ModEq.modulus_mul_add
      exact Nat.mod_eq_of_modEq hcong hi
    exact hmod
  right_inv i := by
    apply Fin.ext
    simp only
    have hmod :
        (3 * (((4 * m + 3) * i.val) % (6 * m + 4))) % (6 * m + 4)
          = i.val := by
      have hi : i.val < 6 * m + 4 := i.isLt
      have hcong :
          3 * (((4 * m + 3) * i.val) % (6 * m + 4)) ≡ i.val [MOD 6 * m + 4] := by
        calc
          3 * (((4 * m + 3) * i.val) % (6 * m + 4))
              ≡ 3 * ((4 * m + 3) * i.val) [MOD 6 * m + 4] := by
                exact Nat.ModEq.mul_left _ (Nat.mod_modEq _ _)
          _ = (12 * m + 9) * i.val := by ring
          _ = (6 * m + 4) * (2 * i.val) + i.val := by ring
          _ ≡ i.val [MOD 6 * m + 4] := Nat.ModEq.modulus_mul_add
      exact Nat.mod_eq_of_modEq hcong hi
    exact hmod

private def invPairs {n : ℕ} (σ : Equiv.Perm (Fin n)) : Finset (Σ _ : Fin n, Fin n) :=
  ((Finset.univ : Finset (Fin n)).sigma fun j => Finset.Iio j).filter
    fun x => ¬ σ x.2 < σ x.1

private lemma mul3Perm_val_A (m : ℕ) {i : Fin (6 * m + 4)} (hi : i.val ≤ 2 * m + 1) :
    (mul3Perm m i).val = 3 * i.val := by
  change (3 * i.val) % (6 * m + 4) = 3 * i.val
  have hlt : 3 * i.val < 6 * m + 4 := by omega
  exact Nat.mod_eq_of_lt hlt

private lemma mul3Perm_val_B (m : ℕ) {i : Fin (6 * m + 4)}
    (hlo : 2 * m + 2 ≤ i.val) (hhi : i.val ≤ 4 * m + 2) :
    (mul3Perm m i).val = 3 * i.val - (6 * m + 4) := by
  change (3 * i.val) % (6 * m + 4) = 3 * i.val - (6 * m + 4)
  have hlt : 3 * i.val - (6 * m + 4) < 6 * m + 4 := by omega
  have hcong : 3 * i.val ≡ 3 * i.val - (6 * m + 4) [MOD 6 * m + 4] := by
    have hEq : 3 * i.val = (6 * m + 4) * 1 + (3 * i.val - (6 * m + 4)) := by
      omega
    conv_lhs => rw [hEq]
    exact Nat.ModEq.modulus_mul_add
  exact Nat.mod_eq_of_modEq hcong hlt

private lemma mul3Perm_val_C (m : ℕ) {i : Fin (6 * m + 4)}
    (hlo : 4 * m + 3 ≤ i.val) :
    (mul3Perm m i).val = 3 * i.val - 2 * (6 * m + 4) := by
  change (3 * i.val) % (6 * m + 4) = 3 * i.val - 2 * (6 * m + 4)
  have hlt : 3 * i.val - 2 * (6 * m + 4) < 6 * m + 4 := by
    have hi : i.val < 6 * m + 4 := i.isLt
    omega
  have hcong : 3 * i.val ≡ 3 * i.val - 2 * (6 * m + 4) [MOD 6 * m + 4] := by
    have hEq : 3 * i.val = (6 * m + 4) * 2 + (3 * i.val - 2 * (6 * m + 4)) := by
      omega
    conv_lhs => rw [hEq]
    exact Nat.ModEq.modulus_mul_add
  exact Nat.mod_eq_of_modEq hcong hlt

private lemma sign_eq_neg_one_pow_invPairs {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    Equiv.Perm.sign σ = (-1 : ℤˣ) ^ (invPairs σ).card := by
  rw [Equiv.Perm.sign_eq_prod_prod_Iio, Finset.prod_sigma']
  classical
  let D : Finset (Σ _ : Fin n, Fin n) :=
    (Finset.univ : Finset (Fin n)).sigma fun j => Finset.Iio j
  change (∏ x ∈ D, if σ x.2 < σ x.1 then (1 : ℤˣ) else -1) =
    (-1 : ℤˣ) ^ (D.filter fun x => ¬ σ x.2 < σ x.1).card
  rw [Finset.prod_ite]
  simp [Finset.prod_const]

private def invsAt (m : ℕ) (j : Fin (6 * m + 4)) : Finset (Fin (6 * m + 4)) :=
  (Finset.Iio j).filter fun i => ¬ mul3Perm m i < mul3Perm m j

private lemma invPairs_card_eq_sum_invsAt (m : ℕ) :
    (invPairs (mul3Perm m)).card = ∑ j : Fin (6 * m + 4), (invsAt m j).card := by
  classical
  change
    (((Finset.univ : Finset (Fin (6 * m + 4))).sigma fun j => Finset.Iio j).filter
      (fun x => ¬ (mul3Perm m) x.2 < (mul3Perm m) x.1)).card =
    ∑ j : Fin (6 * m + 4),
      ((Finset.Iio j).filter fun i => ¬ (mul3Perm m) i < (mul3Perm m) j).card
  rw [← Finset.card_sigma]
  congr 1
  ext x
  simp

private lemma invsAt_card_A (m : ℕ) {j : Fin (6 * m + 4)} (hj : j.val ≤ 2 * m + 1) :
    (invsAt m j).card = 0 := by
  apply Finset.card_eq_zero.mpr
  apply Finset.ext
  intro i
  constructor
  · intro hmem
    rw [invsAt, Finset.mem_filter, Finset.mem_Iio] at hmem
    rcases hmem with ⟨hij, hinv⟩
    have hiA : i.val ≤ 2 * m + 1 := by
      exact le_trans hij.le hj
    have hvali := mul3Perm_val_A m hiA
    have hvalj := mul3Perm_val_A m hj
    exfalso
    apply hinv
    rw [Fin.lt_def, hvali, hvalj]
    omega
  · intro hfalse
    simp at hfalse

private lemma invsAt_card_B (m : ℕ) {j : Fin (6 * m + 4)}
    (hjlo : 2 * m + 2 ≤ j.val) (hjhi : j.val ≤ 4 * m + 2) :
    (invsAt m j).card = 4 * m + 3 - j.val := by
  let lo : Fin (6 * m + 4) := ⟨j.val - (2 * m + 2) + 1, by omega⟩
  let hi : Fin (6 * m + 4) := ⟨2 * m + 1, by omega⟩
  have hset : invsAt m j = Finset.Icc lo hi := by
    ext i
    rw [invsAt, Finset.mem_filter, Finset.mem_Iio, Finset.mem_Icc]
    constructor
    · rintro ⟨hij, hinv⟩
      have hnotB_or_A : i.val ≤ 2 * m + 1 := by
        by_contra hgt
        have hiloB : 2 * m + 2 ≤ i.val := by omega
        have hihiB : i.val ≤ 4 * m + 2 := by omega
        have hvali := mul3Perm_val_B m hiloB hihiB
        have hvalj := mul3Perm_val_B m hjlo hjhi
        apply hinv
        rw [Fin.lt_def, hvali, hvalj]
        omega
      constructor
      · rw [Fin.le_def]
        have hloVal : (lo : Fin (6 * m + 4)).val = j.val - (2 * m + 2) + 1 := rfl
        rw [hloVal]
        have hvali := mul3Perm_val_A m hnotB_or_A
        have hvalj := mul3Perm_val_B m hjlo hjhi
        by_contra hltLower
        apply hinv
        rw [Fin.lt_def, hvali, hvalj]
        omega
      · rw [Fin.le_def]
        exact hnotB_or_A
    · rintro ⟨hloi, hhii⟩
      constructor
      · rw [Fin.lt_def]
        have hhiVal : (hi : Fin (6 * m + 4)).val = 2 * m + 1 := rfl
        have hhiiNat : i.val ≤ 2 * m + 1 := by
          rw [Fin.le_def] at hhii
          simpa [hhiVal] using hhii
        omega
      · intro hlt
        have hiA : i.val ≤ 2 * m + 1 := by
          simpa [hi, Fin.le_def] using hhii
        have hvali := mul3Perm_val_A m hiA
        have hvalj := mul3Perm_val_B m hjlo hjhi
        rw [Fin.lt_def, hvali, hvalj] at hlt
        have hloNat : j.val - (2 * m + 2) + 1 ≤ i.val := by
          simpa [lo, Fin.le_def] using hloi
        omega
  rw [hset, Fin.card_Icc]
  dsimp [lo, hi]
  omega

private lemma invsAt_card_C (m : ℕ) {j : Fin (6 * m + 4)}
    (hjlo : 4 * m + 3 ≤ j.val) :
    (invsAt m j).card = 2 * (6 * m + 4 - j.val) := by
  let loA : Fin (6 * m + 4) := ⟨j.val - (4 * m + 3) + 1, by omega⟩
  let hiA : Fin (6 * m + 4) := ⟨2 * m + 1, by omega⟩
  let loB : Fin (6 * m + 4) := ⟨j.val - (4 * m + 3) + (2 * m + 2), by omega⟩
  let hiB : Fin (6 * m + 4) := ⟨4 * m + 2, by omega⟩
  have hset : invsAt m j = Finset.Icc loA hiA ∪ Finset.Icc loB hiB := by
    ext i
    rw [invsAt, Finset.mem_filter, Finset.mem_Iio, Finset.mem_union, Finset.mem_Icc,
      Finset.mem_Icc]
    constructor
    · rintro ⟨hij, hinv⟩
      by_cases hiAblock : i.val ≤ 2 * m + 1
      · left
        constructor
        · rw [Fin.le_def]
          have hloVal : (loA : Fin (6 * m + 4)).val = j.val - (4 * m + 3) + 1 := rfl
          rw [hloVal]
          have hvali := mul3Perm_val_A m hiAblock
          have hvalj := mul3Perm_val_C m hjlo
          by_contra hltLower
          apply hinv
          rw [Fin.lt_def, hvali, hvalj]
          omega
        · rw [Fin.le_def]
          exact hiAblock
      · right
        have hiloB0 : 2 * m + 2 ≤ i.val := by omega
        have hihiB0 : i.val ≤ 4 * m + 2 := by
          by_contra hgt
          have hiC : 4 * m + 3 ≤ i.val := by omega
          have hvali := mul3Perm_val_C m hiC
          have hvalj := mul3Perm_val_C m hjlo
          apply hinv
          rw [Fin.lt_def, hvali, hvalj]
          omega
        constructor
        · rw [Fin.le_def]
          have hloVal : (loB : Fin (6 * m + 4)).val =
              j.val - (4 * m + 3) + (2 * m + 2) := rfl
          rw [hloVal]
          have hvali := mul3Perm_val_B m hiloB0 hihiB0
          have hvalj := mul3Perm_val_C m hjlo
          by_contra hltLower
          apply hinv
          rw [Fin.lt_def, hvali, hvalj]
          omega
        · rw [Fin.le_def]
          exact hihiB0
    · intro hmem
      rcases hmem with hA | hB
      · rcases hA with ⟨hloi, hhii⟩
        constructor
        · rw [Fin.lt_def]
          have hhiVal : (hiA : Fin (6 * m + 4)).val = 2 * m + 1 := rfl
          have hiAblock : i.val ≤ 2 * m + 1 := by
            rw [Fin.le_def] at hhii
            simpa [hhiVal] using hhii
          omega
        · intro hlt
          have hhiVal : (hiA : Fin (6 * m + 4)).val = 2 * m + 1 := rfl
          have hiAblock : i.val ≤ 2 * m + 1 := by
            rw [Fin.le_def] at hhii
            simpa [hhiVal] using hhii
          have hvali := mul3Perm_val_A m hiAblock
          have hvalj := mul3Perm_val_C m hjlo
          have hloNat : j.val - (4 * m + 3) + 1 ≤ i.val := by
            simpa [loA, Fin.le_def] using hloi
          rw [Fin.lt_def, hvali, hvalj] at hlt
          omega
      · rcases hB with ⟨hloi, hhii⟩
        constructor
        · rw [Fin.lt_def]
          have hhiVal : (hiB : Fin (6 * m + 4)).val = 4 * m + 2 := rfl
          have hiBhi : i.val ≤ 4 * m + 2 := by
            rw [Fin.le_def] at hhii
            simpa [hhiVal] using hhii
          omega
        · intro hlt
          have hhiVal : (hiB : Fin (6 * m + 4)).val = 4 * m + 2 := rfl
          have hiBhi : i.val ≤ 4 * m + 2 := by
            rw [Fin.le_def] at hhii
            simpa [hhiVal] using hhii
          have hloVal : (loB : Fin (6 * m + 4)).val =
              j.val - (4 * m + 3) + (2 * m + 2) := rfl
          have hiBlo : 2 * m + 2 ≤ i.val := by
            rw [Fin.le_def] at hloi
            rw [hloVal] at hloi
            omega
          have hvali := mul3Perm_val_B m hiBlo hiBhi
          have hvalj := mul3Perm_val_C m hjlo
          have hloNat : j.val - (4 * m + 3) + (2 * m + 2) ≤ i.val := by
            simpa [loB, Fin.le_def] using hloi
          rw [Fin.lt_def, hvali, hvalj] at hlt
          omega
  have hdisj : Disjoint (Finset.Icc loA hiA) (Finset.Icc loB hiB) := by
    rw [Finset.disjoint_left]
    intro i hiAin hiBin
    rw [Finset.mem_Icc] at hiAin hiBin
    have hhiAVal : (hiA : Fin (6 * m + 4)).val = 2 * m + 1 := rfl
    have hloBVal : (loB : Fin (6 * m + 4)).val =
        j.val - (4 * m + 3) + (2 * m + 2) := rfl
    have h1 : i.val ≤ 2 * m + 1 := by
      have h := hiAin.2
      rw [Fin.le_def, hhiAVal] at h
      exact h
    have h2 : j.val - (4 * m + 3) + (2 * m + 2) ≤ i.val := by
      rw [Fin.le_def] at hiBin
      simpa [hloBVal] using hiBin.1
    omega
  rw [hset, Finset.card_union_of_disjoint hdisj, Fin.card_Icc, Fin.card_Icc]
  dsimp [loA, hiA, loB, hiB]
  omega

private lemma sum_range_descending_odd (m : ℕ) :
    (∑ r ∈ Finset.range (2 * m + 1), (2 * m + 1 - r)) =
      (2 * m + 1) * (m + 1) := by
  have h := (Finset.sum_range_reflect (fun r : ℕ => r + 1) (2 * m + 1)).symm
  calc
    (∑ r ∈ Finset.range (2 * m + 1), (2 * m + 1 - r))
        = ∑ r ∈ Finset.range (2 * m + 1), (r + 1) := by
          rw [h]
          apply Finset.sum_congr rfl
          intro r hr
          have hrlt : r < 2 * m + 1 := Finset.mem_range.mp hr
          omega
    _ = (2 * m + 1) * (m + 1) := by
          rw [Finset.sum_add_distrib, Finset.sum_range_id]
          simp [Finset.sum_const, Finset.card_range]
          have hdiv : (2 * m + 1) * (2 * m) / 2 = (2 * m + 1) * m := by
            rw [show (2 * m + 1) * (2 * m) = 2 * ((2 * m + 1) * m) by ring]
            exact Nat.mul_div_right _ (by norm_num : 0 < 2)
          rw [hdiv]
          ring

private lemma invPairs_card_mul3Perm (m : ℕ) :
    (invPairs (mul3Perm m)).card = 3 * (2 * m + 1) * (m + 1) := by
  rw [invPairs_card_eq_sum_invsAt]
  let n : ℕ := 6 * m + 4
  let f : ℕ → ℕ := fun k =>
    if hk : k < n then
      (invsAt m ⟨k, by simpa [n] using hk⟩).card
    else
      0
  have hfin :
      (∑ j : Fin (6 * m + 4), (invsAt m j).card) =
        ∑ k ∈ Finset.range n, f k := by
    rw [Finset.sum_range (f := f)]
    apply Finset.sum_congr rfl
    intro j hj
    simp [f, n]
  rw [hfin]
  have hA : (∑ k ∈ Finset.range (2 * m + 2), f k) = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    have hklt : k < n := by
      have hk' : k < 2 * m + 2 := Finset.mem_range.mp hk
      omega
    have hkA : k ≤ 2 * m + 1 := by
      have hk' : k < 2 * m + 2 := Finset.mem_range.mp hk
      omega
    let j : Fin (6 * m + 4) := ⟨k, by simpa [n] using hklt⟩
    have hcard : (invsAt m j).card = 0 := invsAt_card_A m (j := j) (by
      dsimp [j]
      exact hkA)
    simp [f, n, hklt, j, hcard]
  have hB :
      (∑ k ∈ Finset.Ico (2 * m + 2) (4 * m + 3), f k) =
        (2 * m + 1) * (m + 1) := by
    rw [Finset.sum_Ico_eq_sum_range]
    calc
      (∑ k ∈ Finset.range (4 * m + 3 - (2 * m + 2)), f (2 * m + 2 + k))
          = ∑ r ∈ Finset.range (2 * m + 1), (2 * m + 1 - r) := by
            apply Finset.sum_congr
            · congr 1
              omega
            · intro r hr
              have hrlt : r < 2 * m + 1 := by
                simpa using Finset.mem_range.mp hr
              have hklt : 2 * m + 2 + r < n := by omega
              have hklo : 2 * m + 2 ≤ 2 * m + 2 + r := by omega
              have hkhi : 2 * m + 2 + r ≤ 4 * m + 2 := by omega
              let j : Fin (6 * m + 4) := ⟨2 * m + 2 + r, by simpa [n] using hklt⟩
              have hcard : (invsAt m j).card = 4 * m + 3 - j.val :=
                invsAt_card_B m (j := j) (by
                  dsimp [j]
                  exact hklo) (by
                  dsimp [j]
                  exact hkhi)
              simp [f, n, hklt, j, hcard]
              omega
      _ = (2 * m + 1) * (m + 1) := sum_range_descending_odd m
  have hC :
      (∑ k ∈ Finset.Ico (4 * m + 3) n, f k) =
        2 * ((2 * m + 1) * (m + 1)) := by
    rw [Finset.sum_Ico_eq_sum_range]
    calc
      (∑ k ∈ Finset.range (n - (4 * m + 3)), f (4 * m + 3 + k))
          = ∑ r ∈ Finset.range (2 * m + 1), 2 * (2 * m + 1 - r) := by
            apply Finset.sum_congr
            · congr 1
              omega
            · intro r hr
              have hrlt : r < 2 * m + 1 := by
                simpa using Finset.mem_range.mp hr
              have hklt : 4 * m + 3 + r < n := by omega
              have hklo : 4 * m + 3 ≤ 4 * m + 3 + r := by omega
              let j : Fin (6 * m + 4) := ⟨4 * m + 3 + r, by simpa [n] using hklt⟩
              have hcard : (invsAt m j).card = 2 * (6 * m + 4 - j.val) :=
                invsAt_card_C m (j := j) (by
                  dsimp [j]
                  exact hklo)
              simp [f, n, hklt, j, hcard]
              omega
      _ = 2 * ((2 * m + 1) * (m + 1)) := by
            rw [← Finset.mul_sum]
            rw [sum_range_descending_odd]
  have hsplit1 :
      (∑ k ∈ Finset.range n, f k) =
        (∑ k ∈ Finset.range (2 * m + 2), f k) +
          ∑ k ∈ Finset.Ico (2 * m + 2) n, f k := by
    exact (Finset.sum_range_add_sum_Ico (f := f) (m := 2 * m + 2) (n := n)
      (by omega)).symm
  have hsplit2 :
      (∑ k ∈ Finset.Ico (2 * m + 2) n, f k) =
        (∑ k ∈ Finset.Ico (2 * m + 2) (4 * m + 3), f k) +
          ∑ k ∈ Finset.Ico (4 * m + 3) n, f k := by
    exact (Finset.sum_Ico_consecutive (f := f) (m := 2 * m + 2) (n := 4 * m + 3)
      (k := n) (by omega) (by omega)).symm
  rw [hsplit1, hsplit2, hA, hB, hC]
  ring

private lemma odd_factor_parity (m : ℕ) :
    (3 * (2 * m + 1) * (m + 1)) % 2 = (m + 1) % 2 := by
  have hodd : (3 * (2 * m + 1)) % 2 = 1 := by omega
  calc
    (3 * (2 * m + 1) * (m + 1)) % 2
        = ((3 * (2 * m + 1)) % 2 * ((m + 1) % 2)) % 2 := by
            rw [Nat.mul_mod]
    _ = (m + 1) % 2 := by
            rw [hodd]
            have hsmall : (m + 1) % 2 < 2 := Nat.mod_lt _ (by norm_num)
            omega

private lemma neg_one_units_pow_eq_one_iff_even (n : ℕ) :
    ((-1 : ℤˣ) ^ n = 1) ↔ Even n := by
  rw [Int.units_pow_eq_pow_mod_two]
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · rw [h]
    simp [Nat.even_iff, h]
  · rw [h]
    simp [Nat.even_iff, h]

private lemma mul3Perm_sign (m : ℕ) :
    Equiv.Perm.sign (mul3Perm m) = (-1 : ℤˣ) ^ (m + 1) := by
  rw [sign_eq_neg_one_pow_invPairs, invPairs_card_mul3Perm]
  rw [Int.units_pow_eq_pow_mod_two (-1) (3 * (2 * m + 1) * (m + 1))]
  rw [Int.units_pow_eq_pow_mod_two (-1) (m + 1)]
  rw [odd_factor_parity]

private lemma mul3Perm_sign_eq_one_iff_mod4 (m : ℕ) :
    Equiv.Perm.sign (mul3Perm m) = 1 ↔ (6 * m + 5 ≡ 3 [MOD 4]) := by
  rw [mul3Perm_sign, neg_one_units_pow_eq_one_iff_even, Nat.even_iff]
  constructor
  · intro h
    unfold Nat.ModEq
    omega
  · intro h
    unfold Nat.ModEq at h
    omega

private lemma exists_six_mul_add_five (p : ℕ) (hpodd : Odd p) (hpmod3 : p ≡ 2 [MOD 3]) :
    ∃ m : ℕ, p = 6 * m + 5 := by
  have hp2 : p % 2 = 1 := Nat.odd_iff.mp hpodd
  have hp3 : p % 3 = 2 := by
    unfold Nat.ModEq at hpmod3
    norm_num at hpmod3
    exact hpmod3
  have hp6 : p % 6 = 5 := by omega
  refine ⟨p / 6, ?_⟩
  have h := Nat.mod_add_div p 6
  omega

private lemma multiplicative_zmod_card (n : ℕ) [NeZero n] :
    Nat.card (Multiplicative (ZMod n)) = n := by
  rw [Nat.card_eq_fintype_card]
  simp [ZMod.card n]

private lemma coprime_three_six_mul_add_four (m : ℕ) : Nat.Coprime (6 * m + 4) 3 := by
  rw [Nat.coprime_comm]
  exact Nat.prime_three.coprime_iff_not_dvd.mpr (by omega)

private lemma zmod_cube_ne_zero_iff {p : ℕ} [Fact p.Prime] (x : ZMod p) :
    x ^ 3 ≠ 0 ↔ x ≠ 0 := by
  constructor
  · intro hxpow hx
    subst x
    simp at hxpow
  · intro hx
    exact pow_ne_zero 3 hx

private lemma sign_zmod_cube_to_units {p : ℕ} [Fact p.Prime]
    (Q : Equiv.Perm (ZMod p)) (hQ : ∀ x : ZMod p, Q x = x ^ 3)
    (hcopU : (Nat.card (ZMod p)ˣ).Coprime 3) :
    Equiv.Perm.sign Q =
      Equiv.Perm.sign (powCoprime (G := (ZMod p)ˣ) (n := 3) hcopU) := by
  have hnonzero : ∀ x : ZMod p, Q x ≠ 0 ↔ x ≠ 0 := by
    intro x
    rw [hQ x]
    exact zmod_cube_ne_zero_iff x
  let Qnz : Equiv.Perm {x : ZMod p // x ≠ 0} :=
    Q.subtypePerm (p := fun x : ZMod p => x ≠ 0) hnonzero
  have hsub : Equiv.Perm.sign Q = Equiv.Perm.sign Qnz := by
    exact (Equiv.Perm.sign_subtypePerm Q (p := fun x : ZMod p => x ≠ 0) hnonzero (by
      intro x hxmove
      by_contra hxzero
      apply hxmove
      rw [hQ x, hxzero]
      simp)).symm
  rw [hsub]
  exact Equiv.Perm.sign_eq_sign_of_equiv Qnz
    (powCoprime (G := (ZMod p)ˣ) (n := 3) hcopU) unitsEquivNeZero.symm (by
      intro x
      apply Units.ext
      simp [Qnz, powCoprime, hQ x.1])

private lemma sign_units_pow3_eq_multiplicative_zmod_pow3
    (p m : ℕ) [Fact p.Prime] (hp_eq : p = 6 * m + 5)
    (hcopU : (Nat.card (ZMod p)ˣ).Coprime 3)
    (hcopM : (Nat.card (Multiplicative (ZMod (6 * m + 4)))).Coprime 3) :
    Equiv.Perm.sign (powCoprime (G := (ZMod p)ˣ) (n := 3) hcopU) =
      Equiv.Perm.sign
        (powCoprime (G := Multiplicative (ZMod (6 * m + 4))) (n := 3) hcopM) := by
  let Upow : Equiv.Perm (ZMod p)ˣ := powCoprime (G := (ZMod p)ˣ) (n := 3) hcopU
  let R : Equiv.Perm (Multiplicative (ZMod (6 * m + 4))) :=
    powCoprime (G := Multiplicative (ZMod (6 * m + 4))) (n := 3) hcopM
  change Equiv.Perm.sign Upow = Equiv.Perm.sign R
  have hcardU : Nat.card (ZMod p)ˣ = 6 * m + 4 := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units]
    omega
  let eCard : Multiplicative (ZMod (6 * m + 4)) ≃*
      Multiplicative (ZMod (Nat.card (ZMod p)ˣ)) :=
    AddEquiv.toMultiplicative ((ZMod.ringEquivCongr hcardU.symm).toAddEquiv)
  let eCyc : Multiplicative (ZMod (Nat.card (ZMod p)ˣ)) ≃* (ZMod p)ˣ :=
    zmodCyclicMulEquiv (ZMod.isCyclic_units_prime (Fact.out : Nat.Prime p))
  let e : Multiplicative (ZMod (6 * m + 4)) ≃ (ZMod p)ˣ := (eCard.trans eCyc).toEquiv
  exact (Equiv.Perm.sign_eq_sign_of_equiv R Upow e (by
    intro x
    change (eCard.trans eCyc) (R x) = Upow ((eCard.trans eCyc) x)
    simp [R, Upow, powCoprime, map_pow])).symm

private lemma sign_multiplicative_zmod_pow3_eq_mul3Perm (m : ℕ)
    (hcopM : (Nat.card (Multiplicative (ZMod (6 * m + 4)))).Coprime 3) :
    Equiv.Perm.sign
        (powCoprime (G := Multiplicative (ZMod (6 * m + 4))) (n := 3) hcopM) =
      Equiv.Perm.sign (mul3Perm m) := by
  let R : Equiv.Perm (Multiplicative (ZMod (6 * m + 4))) :=
    powCoprime (G := Multiplicative (ZMod (6 * m + 4))) (n := 3) hcopM
  let e : Fin (6 * m + 4) ≃ Multiplicative (ZMod (6 * m + 4)) :=
    (ZMod.finEquiv (6 * m + 4)).toEquiv.trans Multiplicative.ofAdd
  exact (Equiv.Perm.sign_eq_sign_of_equiv (mul3Perm m) R e (by
    intro i
    change Multiplicative.ofAdd ((ZMod.finEquiv (6 * m + 4)) (mul3Perm m i)) =
      R (Multiplicative.ofAdd ((ZMod.finEquiv (6 * m + 4)) i))
    apply Multiplicative.toAdd.injective
    simp [R, powCoprime, mul3Perm, ZMod.finEquiv, pow_succ]
    calc
      (⟨(3 * i.val) % (6 * m + 4), Nat.mod_lt _ (by omega)⟩ : Fin (6 * m + 4)) =
          (3 : Fin (6 * m + 4)) * i := by
        apply Fin.ext
        simp [Fin.val_mul]
      _ = i + i + i := by
        apply Fin.ext
        simp [Fin.val_mul, Fin.val_add]
        rw [show 3 * i.val = i.val + i.val + i.val by ring])).symm

private lemma cubic_perm_sign_eq_mul3Perm
    (p m : ℕ) (hpprime : Nat.Prime p) (hp_eq : p = 6 * m + 5)
    (P : Equiv.Perm (Fin p)) (hP : ∀ i : Fin p, P i = (i * i * i)) :
    Equiv.Perm.sign P = Equiv.Perm.sign (mul3Perm m) := by
  haveI : Fact p.Prime := ⟨hpprime⟩
  haveI : NeZero p := ⟨hpprime.ne_zero⟩
  let eFinZ : Fin p ≃ ZMod p := ZMod.finEquiv p
  let Q : Equiv.Perm (ZMod p) := (eFinZ.symm.trans P).trans eFinZ
  have hPQ : Equiv.Perm.sign P = Equiv.Perm.sign Q :=
    Equiv.Perm.sign_eq_sign_of_equiv P Q eFinZ (by
      intro x
      simp [Q])
  have hQ : ∀ x : ZMod p, Q x = x ^ 3 := by
    intro x
    change eFinZ (P (eFinZ.symm x)) = x ^ 3
    rw [hP]
    simp [pow_succ, eFinZ]
  let hcopU : (Nat.card (ZMod p)ˣ).Coprime 3 := by
    have hcardU : Nat.card (ZMod p)ˣ = 6 * m + 4 := by
      rw [Nat.card_eq_fintype_card, ZMod.card_units]
      omega
    rw [hcardU]
    exact coprime_three_six_mul_add_four m
  let hcopM : (Nat.card (Multiplicative (ZMod (6 * m + 4)))).Coprime 3 := by
    rw [multiplicative_zmod_card (6 * m + 4)]
    exact coprime_three_six_mul_add_four m
  calc
    Equiv.Perm.sign P = Equiv.Perm.sign Q := hPQ
    _ = Equiv.Perm.sign (powCoprime (G := (ZMod p)ˣ) (n := 3) hcopU) :=
      sign_zmod_cube_to_units Q hQ hcopU
    _ = Equiv.Perm.sign
        (powCoprime (G := Multiplicative (ZMod (6 * m + 4))) (n := 3) hcopM) :=
      sign_units_pow3_eq_multiplicative_zmod_pow3 p m hp_eq hcopU hcopM
    _ = Equiv.Perm.sign (mul3Perm m) :=
      sign_multiplicative_zmod_pow3_eq_mul3Perm m hcopM

/--
Let $p$ be an odd prime number such that $p \equiv 2 \pmod{3}$. Define a permutation $\pi$ of the residue classes modulo $p$ by $\pi(x) \equiv x^3 \pmod{p}$. Show that $\pi$ is an even permutation if and only if $p \equiv 3 \pmod{4}$.
-/
theorem putnam_2012_b6
(p : ℕ)
(hpodd : Odd p)
(hpprime : Nat.Prime p)
(hpmod3 : p ≡ 2 [MOD 3])
(P : Equiv.Perm (Fin p))
(hP : ∀ i : Fin p, P i = (i * i * i))
: Equiv.Perm.signAux P = 1 ↔ (p ≡ 3 [MOD 4]) := by
  obtain ⟨m, hp_eq⟩ := exists_six_mul_add_five p hpodd hpmod3
  rw [← sign_eq_signAux_fin P]
  have hsign : Equiv.Perm.sign P = Equiv.Perm.sign (mul3Perm m) :=
    cubic_perm_sign_eq_mul3Perm p m hpprime hp_eq P hP
  rw [hsign, hp_eq]
  exact mul3Perm_sign_eq_one_iff_mod4 m
