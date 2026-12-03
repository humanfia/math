import Mathlib

open Nat

-- Needed to make the `ite` below work; one *less* than the default!
-- https://leanprover.zulipchat.com/#narrow/channel/270676-lean4/topic/Success.20is.20not.20monotone.20in.20.60synthInstance.2EmaxSize.60/near/491823649
set_option synthInstance.maxSize 127

private def putnam_1989_a6_goodFin (l : List ℕ) : Prop :=
  ∀ i j : Fin l.length, i < j → l.get i = 1 → l.get j = 1 →
    (∀ k : Fin l.length, i < k → k < j → l.get k = 0) →
      Even ((j : ℕ) - (i : ℕ) - 1)

private def putnam_1989_a6_goodN (l : List ℕ) : Prop :=
  ∀ i j : ℕ, i < j → l[i]? = some 1 → l[j]? = some 1 →
    (∀ k : ℕ, i < k → k < j → l[k]? = some 0) → Even (j - i - 1)

private def putnam_1989_a6_good (n : ℕ) : Prop :=
  putnam_1989_a6_goodFin ([1] ++ digits 2 n ++ [1])

private instance putnam_1989_a6_goodDecidable (n : ℕ) :
    Decidable (putnam_1989_a6_good n) := by
  unfold putnam_1989_a6_good putnam_1989_a6_goodFin
  infer_instance

private lemma putnam_1989_a6_goodFin_iff_goodN (l : List ℕ) :
    putnam_1989_a6_goodFin l ↔ putnam_1989_a6_goodN l := by
  constructor
  · intro h i j hij hi hj hzero
    rw [List.getElem?_eq_some_iff] at hi hj
    rcases hi with ⟨hiLen, hiVal⟩
    rcases hj with ⟨hjLen, hjVal⟩
    let ii : Fin l.length := ⟨i, hiLen⟩
    let jj : Fin l.length := ⟨j, hjLen⟩
    have hz : ∀ k : Fin l.length, ii < k → k < jj → l.get k = 0 := by
      intro k hik hkj
      have hk := hzero k.val (by simpa [ii] using hik) (by simpa [jj] using hkj)
      rw [List.getElem?_eq_some_iff] at hk
      rcases hk with ⟨_, hkVal⟩
      simpa [List.get_eq_getElem] using hkVal
    have hEven := h ii jj (by simpa [ii, jj] using hij)
      (by simpa [ii, List.get_eq_getElem] using hiVal)
      (by simpa [jj, List.get_eq_getElem] using hjVal) hz
    simpa [ii, jj] using hEven
  · intro h i j hij hi hj hzero
    apply h i.val j.val (by simpa using hij)
    · rw [List.getElem?_eq_getElem i.2]
      simpa [List.get_eq_getElem] using hi
    · rw [List.getElem?_eq_getElem j.2]
      simpa [List.get_eq_getElem] using hj
    · intro k hik hkj
      have hkLen : k < l.length := lt_of_lt_of_le hkj (le_of_lt j.2)
      rw [List.getElem?_eq_getElem hkLen]
      have hz := hzero ⟨k, hkLen⟩ (by simpa using hik) (by simpa using hkj)
      simpa [List.get_eq_getElem] using hz

private lemma putnam_1989_a6_even_add_two_iff (n : ℕ) : Even (n + 2) ↔ Even n := by
  constructor
  · intro h
    have hiff := (Nat.even_add (m := n) (n := 2)).1 h
    exact hiff.mpr (by norm_num)
  · intro h
    simpa [Nat.add_assoc] using h.add (show Even (2 : ℕ) by norm_num)

private lemma putnam_1989_a6_goodN_11 (l : List ℕ) :
    putnam_1989_a6_goodN (1 :: 1 :: l) ↔ putnam_1989_a6_goodN (1 :: l) := by
  constructor
  · intro h i j hij hi hj hzero
    cases i with
    | zero =>
        cases j with
        | zero => omega
        | succ j' =>
            have hz : ∀ k : ℕ, 1 < k → k < j' + 2 → (1 :: 1 :: l)[k]? = some 0 := by
              intro k hk1 hkj
              cases k with
              | zero => omega
              | succ k' =>
                  cases k' with
                  | zero => omega
                  | succ k'' =>
                      have := hzero (k'' + 1) (by omega) (by omega)
                      simpa [Nat.add_assoc] using this
            have hEven := h 1 (j' + 2) (by omega) (by simp)
              (by simpa [Nat.add_assoc] using hj) hz
            simpa using hEven
    | succ i' =>
        cases j with
        | zero => omega
        | succ j' =>
            have hz : ∀ k : ℕ, i' + 2 < k → k < j' + 2 → (1 :: 1 :: l)[k]? = some 0 := by
              intro k hki hkj
              cases k with
              | zero => omega
              | succ k' =>
                  cases k' with
                  | zero => omega
                  | succ k'' =>
                      have := hzero (k'' + 1) (by omega) (by omega)
                      simpa [Nat.add_assoc] using this
            have hEven := h (i' + 2) (j' + 2) (by omega)
              (by simpa [Nat.add_assoc] using hi) (by simpa [Nat.add_assoc] using hj) hz
            simpa using hEven
  · intro h i j hij hi hj hzero
    cases i with
    | zero =>
        cases j with
        | zero => omega
        | succ j' =>
            cases j' with
            | zero => norm_num
            | succ _ =>
                have hz1 := hzero 1 (by omega) (by omega)
                simp at hz1
    | succ i' =>
        cases i' with
        | zero =>
            cases j with
            | zero => omega
            | succ j' =>
                cases j' with
                | zero => omega
                | succ j'' =>
                    have hz : ∀ k : ℕ, 0 < k → k < j'' + 1 → (1 :: l)[k]? = some 0 := by
                      intro k hk0 hkj
                      cases k with
                      | zero => omega
                      | succ k' =>
                          have := hzero (k' + 2) (by omega) (by omega)
                          simpa [Nat.add_assoc] using this
                    have hEven := h 0 (j'' + 1) (by omega) (by simp)
                      (by simpa [Nat.add_assoc] using hj) hz
                    simpa using hEven
        | succ i'' =>
            cases j with
            | zero => omega
            | succ j' =>
                cases j' with
                | zero => omega
                | succ j'' =>
                    have hz : ∀ k : ℕ, i'' + 1 < k → k < j'' + 1 → (1 :: l)[k]? = some 0 := by
                      intro k hki hkj
                      cases k with
                      | zero => omega
                      | succ k' =>
                          have := hzero (k' + 2) (by omega) (by omega)
                          simpa [Nat.add_assoc] using this
                    have hEven := h (i'' + 1) (j'' + 1) (by omega)
                      (by simpa [Nat.add_assoc] using hi) (by simpa [Nat.add_assoc] using hj) hz
                    simpa using hEven

private lemma putnam_1989_a6_goodN_100 (l : List ℕ) :
    putnam_1989_a6_goodN (1 :: 0 :: 0 :: l) ↔ putnam_1989_a6_goodN (1 :: l) := by
  constructor
  · intro h i j hij hi hj hzero
    cases i with
    | zero =>
        cases j with
        | zero => omega
        | succ j' =>
            have hz : ∀ k : ℕ, 0 < k → k < j' + 3 → (1 :: 0 :: 0 :: l)[k]? = some 0 := by
              intro k hk0 hkj
              cases k with
              | zero => omega
              | succ k' =>
                  cases k' with
                  | zero => simp
                  | succ k'' =>
                      cases k'' with
                      | zero => simp
                      | succ k''' =>
                          have := hzero (k''' + 1) (by omega) (by omega)
                          simpa [Nat.add_assoc] using this
            have hEven := h 0 (j' + 3) (by omega) (by simp)
              (by simpa [Nat.add_assoc] using hj) hz
            have hcalc : j' + 3 - 0 - 1 = (j' + 1 - 0 - 1) + 2 := by omega
            rw [hcalc] at hEven
            exact (putnam_1989_a6_even_add_two_iff _).1 hEven
    | succ i' =>
        cases j with
        | zero => omega
        | succ j' =>
            have hz : ∀ k : ℕ, i' + 3 < k → k < j' + 3 → (1 :: 0 :: 0 :: l)[k]? = some 0 := by
              intro k hki hkj
              cases k with
              | zero => omega
              | succ k' =>
                  cases k' with
                  | zero => omega
                  | succ k'' =>
                      cases k'' with
                      | zero => omega
                      | succ k''' =>
                          have := hzero (k''' + 1) (by omega) (by omega)
                          simpa [Nat.add_assoc] using this
            have hEven := h (i' + 3) (j' + 3) (by omega)
              (by simpa [Nat.add_assoc] using hi) (by simpa [Nat.add_assoc] using hj) hz
            simpa using hEven
  · intro h i j hij hi hj hzero
    cases i with
    | zero =>
        cases j with
        | zero => omega
        | succ j' =>
            cases j' with
            | zero => simp at hj
            | succ j'' =>
                cases j'' with
                | zero => simp at hj
                | succ j''' =>
                    have hz : ∀ k : ℕ, 0 < k → k < j''' + 1 → (1 :: l)[k]? = some 0 := by
                      intro k hk0 hkj
                      cases k with
                      | zero => omega
                      | succ k' =>
                          have := hzero (k' + 3) (by omega) (by omega)
                          simpa [Nat.add_assoc] using this
                    have hEven := h 0 (j''' + 1) (by omega) (by simp)
                      (by simpa [Nat.add_assoc] using hj) hz
                    have hcalc : j''' + 3 - 0 - 1 = (j''' + 1 - 0 - 1) + 2 := by omega
                    rw [hcalc]
                    exact (putnam_1989_a6_even_add_two_iff _).2 hEven
    | succ i' =>
        cases i' with
        | zero => simp at hi
        | succ i'' =>
            cases i'' with
            | zero => simp at hi
            | succ i''' =>
                cases j with
                | zero => omega
                | succ j' =>
                    cases j' with
                    | zero => omega
                    | succ j'' =>
                        cases j'' with
                        | zero => omega
                        | succ j''' =>
                            have hz : ∀ k : ℕ, i''' + 1 < k → k < j''' + 1 → (1 :: l)[k]? = some 0 := by
                              intro k hki hkj
                              cases k with
                              | zero => omega
                              | succ k' =>
                                  have := hzero (k' + 3) (by omega) (by omega)
                                  simpa [Nat.add_assoc] using this
                            have hEven := h (i''' + 1) (j''' + 1) (by omega)
                              (by simpa [Nat.add_assoc] using hi) (by simpa [Nat.add_assoc] using hj) hz
                            simpa using hEven

private lemma putnam_1989_a6_not_goodN_101 (l : List ℕ) :
    ¬ putnam_1989_a6_goodN (1 :: 0 :: 1 :: l) := by
  intro h
  have hEven := h 0 2 (by omega) (by simp) (by simp) (by
    intro k hk0 hk2
    interval_cases k; simp_all)
  norm_num at hEven

private lemma putnam_1989_a6_digits_two_mul_odd (n : ℕ) :
    digits 2 (2 * n + 1) = 1 :: digits 2 n := by
  rw [show 2 * n + 1 = 1 + 2 * n by omega]
  exact Nat.digits_add 2 (by norm_num : 1 < 2) 1 n (by norm_num : 1 < 2)
    (Or.inl (by decide : 1 ≠ 0))

private lemma putnam_1989_a6_digits_four_mul_of_pos {n : ℕ} (hn : 0 < n) :
    digits 2 (4 * n) = 0 :: 0 :: digits 2 n := by
  have h := Nat.digits_base_pow_mul (b := 2) (k := 2) (m := n)
    (by norm_num : 1 < 2) hn
  simpa using h

private lemma putnam_1989_a6_digits_four_mul_add_two (n : ℕ) :
    digits 2 (4 * n + 2) = 0 :: 1 :: digits 2 n := by
  have h1 : digits 2 (2 * (2 * n + 1)) = 0 :: digits 2 (2 * n + 1) := by
    rw [show 2 * (2 * n + 1) = 0 + 2 * (2 * n + 1) by omega]
    exact Nat.digits_add 2 (by norm_num : 1 < 2) 0 (2 * n + 1)
      (by norm_num : 0 < 2) (Or.inr (by omega))
  rw [show 4 * n + 2 = 2 * (2 * n + 1) by omega, h1,
    putnam_1989_a6_digits_two_mul_odd n]

private lemma putnam_1989_a6_good_odd (n : ℕ) :
    putnam_1989_a6_good (2 * n + 1) ↔ putnam_1989_a6_good n := by
  have hd := putnam_1989_a6_digits_two_mul_odd n
  unfold putnam_1989_a6_good
  rw [putnam_1989_a6_goodFin_iff_goodN, putnam_1989_a6_goodFin_iff_goodN, hd]
  simpa [List.singleton_append, List.cons_append, List.append_assoc] using
    (putnam_1989_a6_goodN_11 ((digits 2 n) ++ [1]))

private lemma putnam_1989_a6_good_four_mul (n : ℕ) :
    putnam_1989_a6_good (4 * n) ↔ putnam_1989_a6_good n := by
  by_cases hn : n = 0
  · simp [hn]
  · have hd := putnam_1989_a6_digits_four_mul_of_pos (Nat.pos_of_ne_zero hn)
    unfold putnam_1989_a6_good
    rw [putnam_1989_a6_goodFin_iff_goodN, putnam_1989_a6_goodFin_iff_goodN, hd]
    simpa [List.singleton_append, List.cons_append, List.append_assoc] using
      (putnam_1989_a6_goodN_100 ((digits 2 n) ++ [1]))

private lemma putnam_1989_a6_not_good_four_mul_add_two (n : ℕ) :
    ¬ putnam_1989_a6_good (4 * n + 2) := by
  have hd := putnam_1989_a6_digits_four_mul_add_two n
  unfold putnam_1989_a6_good
  rw [putnam_1989_a6_goodFin_iff_goodN, hd]
  simpa [List.singleton_append, List.cons_append, List.append_assoc] using
    (putnam_1989_a6_not_goodN_101 ((digits 2 n) ++ [1]))

private lemma putnam_1989_a6_add_self_eq_zero_of_char_two
    (F : Type*) [Ring F] [CharP F 2] (x : F) : x + x = 0 := by
  rw [← two_mul]
  rw [show (2 : F) = 0 by exact CharP.cast_eq_zero F 2]
  simp

private lemma putnam_1989_a6_eq_zero_or_one_of_card_two
    (F : Type*) [Field F] [Fintype F] (hF : Fintype.card F = 2) (x : F) :
    x = 0 ∨ x = 1 := by
  classical
  by_contra h
  have hx0 : x ≠ 0 := by
    intro hx
    exact h (Or.inl hx)
  have hx1 : x ≠ 1 := by
    intro hx
    exact h (Or.inr hx)
  have hcard_sub : ({(0 : F), (1 : F), x} : Finset F).card ≤ Fintype.card F :=
    Finset.card_le_card (Finset.subset_univ _)
  have hcard_three : ({(0 : F), (1 : F), x} : Finset F).card = 3 := by
    exact Finset.card_eq_three.mpr ⟨(0 : F), (1 : F), x, zero_ne_one,
      (fun hx : (0 : F) = x => hx0 hx.symm),
      (fun hx : (1 : F) = x => hx1 hx.symm), rfl⟩
  omega

private lemma putnam_1989_a6_expand_recurrence
    (F : Type*) [Field F] [CharP F 2] (α : PowerSeries F)
    (hcoeff : ∀ n, PowerSeries.coeff n α =
      if putnam_1989_a6_good n then (1 : F) else 0) :
    α.expand 4 (by norm_num : (4 : ℕ) ≠ 0) +
      PowerSeries.X * α.expand 2 (by norm_num : (2 : ℕ) ≠ 0) + α = 0 := by
  ext n
  cases n with
  | zero =>
      simp only [map_add, map_zero]
      rw [PowerSeries.coeff_zero_X_mul]
      simp [PowerSeries.coeff_expand]
      exact putnam_1989_a6_add_self_eq_zero_of_char_two F _
  | succ k =>
      let m := k / 4
      have hkmodlt : k % 4 < 4 := Nat.mod_lt k (by norm_num)
      interval_cases hmod : k % 4
      · have hk : k = 4 * m := by
          dsimp [m]
          omega
        rw [hk]
        simp only [map_add, map_zero]
        rw [PowerSeries.coeff_succ_X_mul]
        have hnot4 : ¬ 4 ∣ 4 * m + 1 := by omega
        have hdiv2 : 2 ∣ 4 * m := by omega
        simp [PowerSeries.coeff_expand, hnot4, hdiv2]
        rw [show 4 * m / 2 = 2 * m by omega]
        rw [hcoeff (2 * m), hcoeff (4 * m + 1)]
        have hg : putnam_1989_a6_good (4 * m + 1) = putnam_1989_a6_good (2 * m) := by
          apply propext
          simpa [show 4 * m + 1 = 2 * (2 * m) + 1 by omega] using
            putnam_1989_a6_good_odd (2 * m)
        simpa [hg] using
          putnam_1989_a6_add_self_eq_zero_of_char_two F
            (if putnam_1989_a6_good (2 * m) then (1 : F) else 0)
      · have hk : k = 4 * m + 1 := by
          dsimp [m]
          omega
        rw [hk]
        simp only [map_add, map_zero]
        rw [PowerSeries.coeff_succ_X_mul]
        have hnot4 : ¬ 4 ∣ 4 * m + 2 := by omega
        have hnot2 : ¬ 2 ∣ 4 * m + 1 := by omega
        simp [PowerSeries.coeff_expand, hnot4, hnot2]
        rw [hcoeff (4 * m + 2)]
        have hg : putnam_1989_a6_good (4 * m + 2) = False :=
          propext ⟨fun h => (putnam_1989_a6_not_good_four_mul_add_two m h).elim,
            False.elim⟩
        simp [hg]
      · have hk : k = 4 * m + 2 := by
          dsimp [m]
          omega
        rw [hk]
        simp only [map_add, map_zero]
        rw [PowerSeries.coeff_succ_X_mul]
        have hnot4 : ¬ 4 ∣ 4 * m + 3 := by omega
        have hdiv2base : 2 ∣ 4 * m := by omega
        simp [PowerSeries.coeff_expand, hnot4, hdiv2base]
        rw [show 4 * m / 2 + 1 = 2 * m + 1 by omega]
        rw [show 4 * m + 2 + 1 = 4 * m + 3 by omega]
        rw [hcoeff (2 * m + 1), hcoeff (4 * m + 3)]
        have hg : putnam_1989_a6_good (4 * m + 3) = putnam_1989_a6_good (2 * m + 1) := by
          apply propext
          simpa [show 4 * m + 3 = 2 * (2 * m + 1) + 1 by omega] using
            putnam_1989_a6_good_odd (2 * m + 1)
        simpa [hg] using
          putnam_1989_a6_add_self_eq_zero_of_char_two F
            (if putnam_1989_a6_good (2 * m + 1) then (1 : F) else 0)
      · have hk : k = 4 * m + 3 := by
          dsimp [m]
          omega
        rw [hk]
        simp only [map_add, map_zero]
        rw [PowerSeries.coeff_succ_X_mul]
        have hnot2 : ¬ 2 ∣ 4 * m + 3 := by omega
        simp [PowerSeries.coeff_expand, hnot2]
        rw [show 4 * m + 3 + 1 = 4 * (m + 1) by omega]
        rw [show 4 * (m + 1) / 4 = m + 1 by omega]
        rw [hcoeff (m + 1), hcoeff (4 * (m + 1))]
        have hg := propext (putnam_1989_a6_good_four_mul (m + 1))
        simpa [hg] using
          putnam_1989_a6_add_self_eq_zero_of_char_two F
            (if putnam_1989_a6_good (m + 1) then (1 : F) else 0)

/--
Let $\alpha=1+a_1x+a_2x^2+\cdots$ be a formal power series with coefficients in the field of two elements. Let
\[
a_n =
\begin{cases}
1 & \parbox{2in}{if every block of zeros in the binary expansion of $n$ has an even number of zeros in the block} \\[.3in]
0 & \text{otherwise.}
\end{cases}
\]
(For example, $a_{36}=1$ because $36=100100_2$ and $a_{20}=0$ because $20=10100_2.$) Prove that $\alpha^3+x\alpha+1=0.$
-/
theorem putnam_1989_a6
(F : Type*) [Field F] [Fintype F]
(hF : Fintype.card F = 2)
(α : PowerSeries F)
(hα : ∀ n : ℕ, let bin := [1] ++ (digits 2 n) ++ [1]; PowerSeries.coeff n α = ite (∀ i j : Fin bin.length, i < j → bin.get i = 1 → bin.get j = 1 → (∀ k, i < k → k < j → bin.get k = 0) → Even ((j : ℕ) - (i : ℕ) - 1)) 1 0)
: (α ^ 3 + PowerSeries.X * α + 1 = 0) :=
by
  haveI : CharP F 2 := charP_of_card_eq_prime hF
  letI : ExpChar F 2 := inferInstance
  have hfrob : frobenius F 2 = RingHom.id F := by
    ext x
    rw [frobenius_def]
    rcases putnam_1989_a6_eq_zero_or_one_of_card_two F hF x with rfl | rfl <;> simp
  have hcoeff : ∀ n, PowerSeries.coeff n α =
      if putnam_1989_a6_good n then (1 : F) else 0 := by
    intro n
    simpa [putnam_1989_a6_good, putnam_1989_a6_goodFin] using hα n
  have pow_two_eq_expand (f : PowerSeries F) :
      f ^ 2 = f.expand 2 (by norm_num : (2 : ℕ) ≠ 0) := by
    have h := MvPowerSeries.map_frobenius_expand
      (p := 2) (hp := (by norm_num : (2 : ℕ) ≠ 0)) (f := f)
    rw [hfrob] at h
    simpa [PowerSeries.expand] using h.symm
  have hpow4 : α ^ 4 = α.expand 4 (by norm_num : (4 : ℕ) ≠ 0) := by
    rw [show α ^ 4 = (α ^ 2) ^ 2 by ring]
    rw [pow_two_eq_expand α]
    rw [pow_two_eq_expand (α.expand 2 (by norm_num : (2 : ℕ) ≠ 0))]
    rw [← PowerSeries.expand_mul]
  have hrecPow : α ^ 4 + PowerSeries.X * α ^ 2 + α = 0 := by
    rw [hpow4, pow_two_eq_expand α]
    exact putnam_1989_a6_expand_recurrence F α hcoeff
  have hmul : α * (α ^ 3 + PowerSeries.X * α + 1) = 0 := by
    calc
      α * (α ^ 3 + PowerSeries.X * α + 1) =
          α ^ 4 + PowerSeries.X * α ^ 2 + α := by ring
      _ = 0 := hrecPow
  have hgood0 : putnam_1989_a6_good 0 := by
    native_decide
  have hcoeff0 : PowerSeries.coeff 0 α = 1 := by
    rw [hcoeff 0, if_pos hgood0]
  have hαne : α ≠ 0 := by
    intro hzero
    have hcoeff_zero := congrArg (PowerSeries.coeff 0) hzero
    rw [hcoeff0] at hcoeff_zero
    simp at hcoeff_zero
  rcases mul_eq_zero.mp hmul with hzero | htarget
  · exact (hαne hzero).elim
  · exact htarget
