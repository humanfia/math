import Mathlib

private def putnam_1978_a1_class (k : ℤ) : Fin 18 :=
  if k ≤ 52 then
    ⟨Int.toNat ((k - 1) / 3) % 18, Nat.mod_lt _ (by norm_num)⟩
  else
    ⟨Int.toNat ((103 - k) / 3) % 18, Nat.mod_lt _ (by norm_num)⟩

private lemma putnam_1978_a1_class_low (j : ℤ) (hj0 : 0 ≤ j) (hj17 : j ≤ 17) :
    (putnam_1978_a1_class (3 * j + 1)).val = Int.toNat j := by
  have hle : 3 * j + 1 ≤ 52 := by omega
  simp only [putnam_1978_a1_class, hle, ↓reduceIte]
  have hdiv : (3 * j + 1 - 1) / 3 = j := by
    rw [show 3 * j + 1 - 1 = 3 * j by ring]
    exact Int.mul_ediv_cancel_left j (by norm_num : (3 : ℤ) ≠ 0)
  rw [hdiv]
  have hjnatlt : Int.toNat j < 18 := by omega
  exact Nat.mod_eq_of_lt hjnatlt

private lemma putnam_1978_a1_class_high (j : ℤ) (hj18 : 18 ≤ j) (hj33 : j ≤ 33) :
    (putnam_1978_a1_class (3 * j + 1)).val = Int.toNat (34 - j) := by
  have hnle : ¬ 3 * j + 1 ≤ 52 := by omega
  simp only [putnam_1978_a1_class, hnle, ↓reduceIte]
  have hdiv : (103 - (3 * j + 1)) / 3 = 34 - j := by
    rw [show 103 - (3 * j + 1) = 3 * (34 - j) by ring]
    exact Int.mul_ediv_cancel_left (34 - j) (by norm_num : (3 : ℤ) ≠ 0)
  rw [hdiv]
  have hnatlt : Int.toNat (34 - j) < 18 := by omega
  exact Nat.mod_eq_of_lt hnatlt

private lemma putnam_1978_a1_class_eq_indices {j l : ℤ}
    (hj0 : 0 ≤ j) (hj33 : j ≤ 33) (hl0 : 0 ≤ l) (hl33 : l ≤ 33)
    (hcls : putnam_1978_a1_class (3 * j + 1) = putnam_1978_a1_class (3 * l + 1)) :
    j = l ∨ j + l = 34 := by
  have hval : (putnam_1978_a1_class (3 * j + 1)).val =
      (putnam_1978_a1_class (3 * l + 1)).val := congrArg Fin.val hcls
  by_cases hj17 : j ≤ 17
  · have hjv := putnam_1978_a1_class_low j hj0 hj17
    by_cases hl17 : l ≤ 17
    · have hlv := putnam_1978_a1_class_low l hl0 hl17
      rw [hjv, hlv] at hval
      left
      omega
    · have hl18 : 18 ≤ l := by omega
      have hlv := putnam_1978_a1_class_high l hl18 hl33
      rw [hjv, hlv] at hval
      right
      omega
  · have hj18 : 18 ≤ j := by omega
    have hjv := putnam_1978_a1_class_high j hj18 hj33
    by_cases hl17 : l ≤ 17
    · have hlv := putnam_1978_a1_class_low l hl0 hl17
      rw [hjv, hlv] at hval
      right
      omega
    · have hl18 : 18 ≤ l := by omega
      have hlv := putnam_1978_a1_class_high l hl18 hl33
      rw [hjv, hlv] at hval
      left
      omega

/--
Let $S = \{1, 4, 7, 10, 13, 16, \dots , 100\}$. Let $T$ be a subset of $20$ elements of $S$. Show that we can find two distinct elements of $T$ with sum $104$.
-/
theorem putnam_1978_a1
(S T : Set ℤ)
(hS : S = {k | ∃ j : ℤ, 0 ≤ j ∧ j ≤ 33 ∧ k = 3 * j + 1})
(hT : T ⊆ S ∧ T.ncard = 20)
: (∃ m ∈ T, ∃ n ∈ T, m ≠ n ∧ m + n = 104) :=
by
  classical
  by_contra hnone
  have hinj : Set.InjOn putnam_1978_a1_class T := by
    intro a ha b hb hcls
    have haS : a ∈ S := hT.1 ha
    have hbS : b ∈ S := hT.1 hb
    rw [hS] at haS hbS
    rcases haS with ⟨j, hj0, hj33, rfl⟩
    rcases hbS with ⟨l, hl0, hl33, rfl⟩
    rcases putnam_1978_a1_class_eq_indices hj0 hj33 hl0 hl33 hcls with hjl | hsum
    · omega
    · by_contra hne
      exact hnone ⟨3 * j + 1, ha, 3 * l + 1, hb, hne, by omega⟩
  have hle : T.ncard ≤ (Set.univ : Set (Fin 18)).ncard :=
    Set.ncard_le_ncard_of_injOn putnam_1978_a1_class (by intro a _ha; trivial) hinj
  have hle18 : T.ncard ≤ 18 := by
    simpa using hle
  omega
