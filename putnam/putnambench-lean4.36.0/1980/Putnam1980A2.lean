import Mathlib

abbrev putnam_1980_a2_solution : ℕ → ℕ → ℕ :=
  fun r s : ℕ => (1 + 4 * r + 6 * r ^ 2) * (1 + 4 * s + 6 * s ^ 2)
-- (fun r s : ℕ => (1 + 4 * r + 6 * r ^ 2) * (1 + 4 * s + 6 * s ^ 2))

private abbrev Putnam1980A2Exp4 (n : ℕ) :=
  Fin (n + 1) × Fin (n + 1) × Fin (n + 1) × Fin (n + 1)

private abbrev Putnam1980A2FourFin (n : ℕ) := Fin n × Fin n × Fin n × Fin n

private abbrev Putnam1980A2TripleFin (n : ℕ) := Fin n × Fin n × Fin n

private abbrev Putnam1980A2OneTopData (n : ℕ) :=
  Putnam1980A2TripleFin n ⊕ Putnam1980A2TripleFin n ⊕
    Putnam1980A2TripleFin n ⊕ Putnam1980A2TripleFin n

private abbrev Putnam1980A2BadData (n : ℕ) :=
  Putnam1980A2FourFin n ⊕ Putnam1980A2OneTopData n

private def putnam_1980_a2_top (n : ℕ) : Fin (n + 1) :=
  ⟨n, Nat.lt_succ_self n⟩

private def putnam_1980_a2_expGood (n : ℕ) (q : Putnam1980A2Exp4 n) : Prop :=
  (q.1 = putnam_1980_a2_top n ∧ q.2.1 = putnam_1980_a2_top n) ∨
  (q.1 = putnam_1980_a2_top n ∧ q.2.2.1 = putnam_1980_a2_top n) ∨
  (q.1 = putnam_1980_a2_top n ∧ q.2.2.2 = putnam_1980_a2_top n) ∨
  (q.2.1 = putnam_1980_a2_top n ∧ q.2.2.1 = putnam_1980_a2_top n) ∨
  (q.2.1 = putnam_1980_a2_top n ∧ q.2.2.2 = putnam_1980_a2_top n) ∨
  (q.2.2.1 = putnam_1980_a2_top n ∧ q.2.2.2 = putnam_1980_a2_top n)

private def putnam_1980_a2_notTopEquiv (n : ℕ) :
    Fin n ≃ {x : Fin (n + 1) // x ≠ putnam_1980_a2_top n} where
  toFun i := ⟨Fin.castSucc i, by
    intro h
    have hv : (i : ℕ) = n := by
      simpa [putnam_1980_a2_top, Fin.ext_iff] using congrArg Fin.val h
    exact Nat.ne_of_lt i.isLt hv⟩
  invFun x := Fin.castLT x.1 (by
    have hxne : (x.1 : ℕ) ≠ n := by
      intro hv
      exact x.2 (Fin.ext hv)
    omega)
  left_inv i := by
    ext
    simp [Fin.castLT, Fin.castSucc]
  right_inv x := by
    ext
    simp [Fin.castLT]

private def putnam_1980_a2_badToData (n : ℕ)
    (q : {q : Putnam1980A2Exp4 n // ¬ putnam_1980_a2_expGood n q}) :
    Putnam1980A2BadData n := by
  by_cases h0 : q.1.1 = putnam_1980_a2_top n <;>
  by_cases h1 : q.1.2.1 = putnam_1980_a2_top n <;>
  by_cases h2 : q.1.2.2.1 = putnam_1980_a2_top n <;>
  by_cases h3 : q.1.2.2.2 = putnam_1980_a2_top n
  · exfalso
    exact q.2 (by simp [putnam_1980_a2_expGood, h0, h1, h2, h3])
  · exfalso
    exact q.2 (by simp [putnam_1980_a2_expGood, h0, h1, h2, h3])
  · exfalso
    exact q.2 (by simp [putnam_1980_a2_expGood, h0, h1, h2, h3])
  · exfalso
    exact q.2 (by simp [putnam_1980_a2_expGood, h0, h1, h2, h3])
  · exfalso
    exact q.2 (by simp [putnam_1980_a2_expGood, h0, h1, h2, h3])
  · exfalso
    exact q.2 (by simp [putnam_1980_a2_expGood, h0, h1, h2, h3])
  · exfalso
    exact q.2 (by simp [putnam_1980_a2_expGood, h0, h1, h2, h3])
  · let t : Putnam1980A2TripleFin n :=
      ((putnam_1980_a2_notTopEquiv n).symm ⟨q.1.2.1, h1⟩,
       (putnam_1980_a2_notTopEquiv n).symm ⟨q.1.2.2.1, h2⟩,
       (putnam_1980_a2_notTopEquiv n).symm ⟨q.1.2.2.2, h3⟩)
    exact Sum.inr (Sum.inl t)
  · exfalso
    exact q.2 (by simp [putnam_1980_a2_expGood, h0, h1, h2, h3])
  · exfalso
    exact q.2 (by simp [putnam_1980_a2_expGood, h0, h1, h2, h3])
  · exfalso
    exact q.2 (by simp [putnam_1980_a2_expGood, h0, h1, h2, h3])
  · let t : Putnam1980A2TripleFin n :=
      ((putnam_1980_a2_notTopEquiv n).symm ⟨q.1.1, h0⟩,
       (putnam_1980_a2_notTopEquiv n).symm ⟨q.1.2.2.1, h2⟩,
       (putnam_1980_a2_notTopEquiv n).symm ⟨q.1.2.2.2, h3⟩)
    exact Sum.inr (Sum.inr (Sum.inl t))
  · exfalso
    exact q.2 (by simp [putnam_1980_a2_expGood, h0, h1, h2, h3])
  · let t : Putnam1980A2TripleFin n :=
      ((putnam_1980_a2_notTopEquiv n).symm ⟨q.1.1, h0⟩,
       (putnam_1980_a2_notTopEquiv n).symm ⟨q.1.2.1, h1⟩,
       (putnam_1980_a2_notTopEquiv n).symm ⟨q.1.2.2.2, h3⟩)
    exact Sum.inr (Sum.inr (Sum.inr (Sum.inl t)))
  · let t : Putnam1980A2TripleFin n :=
      ((putnam_1980_a2_notTopEquiv n).symm ⟨q.1.1, h0⟩,
       (putnam_1980_a2_notTopEquiv n).symm ⟨q.1.2.1, h1⟩,
       (putnam_1980_a2_notTopEquiv n).symm ⟨q.1.2.2.1, h2⟩)
    exact Sum.inr (Sum.inr (Sum.inr (Sum.inr t)))
  · let t : Putnam1980A2FourFin n :=
      ((putnam_1980_a2_notTopEquiv n).symm ⟨q.1.1, h0⟩,
       (putnam_1980_a2_notTopEquiv n).symm ⟨q.1.2.1, h1⟩,
       (putnam_1980_a2_notTopEquiv n).symm ⟨q.1.2.2.1, h2⟩,
       (putnam_1980_a2_notTopEquiv n).symm ⟨q.1.2.2.2, h3⟩)
    exact Sum.inl t

private def putnam_1980_a2_dataToBad (n : ℕ) :
    Putnam1980A2BadData n →
      {q : Putnam1980A2Exp4 n // ¬ putnam_1980_a2_expGood n q}
  | Sum.inl t =>
      ⟨(((putnam_1980_a2_notTopEquiv n) t.1).1,
        ((putnam_1980_a2_notTopEquiv n) t.2.1).1,
        ((putnam_1980_a2_notTopEquiv n) t.2.2.1).1,
        ((putnam_1980_a2_notTopEquiv n) t.2.2.2).1), by
          simp [putnam_1980_a2_expGood, ((putnam_1980_a2_notTopEquiv n) t.1).2,
            ((putnam_1980_a2_notTopEquiv n) t.2.1).2,
            ((putnam_1980_a2_notTopEquiv n) t.2.2.1).2,
            ((putnam_1980_a2_notTopEquiv n) t.2.2.2).2]⟩
  | Sum.inr (Sum.inl t) =>
      ⟨(putnam_1980_a2_top n,
        ((putnam_1980_a2_notTopEquiv n) t.1).1,
        ((putnam_1980_a2_notTopEquiv n) t.2.1).1,
        ((putnam_1980_a2_notTopEquiv n) t.2.2).1), by
          simp [putnam_1980_a2_expGood, ((putnam_1980_a2_notTopEquiv n) t.1).2,
            ((putnam_1980_a2_notTopEquiv n) t.2.1).2,
            ((putnam_1980_a2_notTopEquiv n) t.2.2).2]⟩
  | Sum.inr (Sum.inr (Sum.inl t)) =>
      ⟨(((putnam_1980_a2_notTopEquiv n) t.1).1,
        putnam_1980_a2_top n,
        ((putnam_1980_a2_notTopEquiv n) t.2.1).1,
        ((putnam_1980_a2_notTopEquiv n) t.2.2).1), by
          simp [putnam_1980_a2_expGood, ((putnam_1980_a2_notTopEquiv n) t.1).2,
            ((putnam_1980_a2_notTopEquiv n) t.2.1).2,
            ((putnam_1980_a2_notTopEquiv n) t.2.2).2]⟩
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl t))) =>
      ⟨(((putnam_1980_a2_notTopEquiv n) t.1).1,
        ((putnam_1980_a2_notTopEquiv n) t.2.1).1,
        putnam_1980_a2_top n,
        ((putnam_1980_a2_notTopEquiv n) t.2.2).1), by
          simp [putnam_1980_a2_expGood, ((putnam_1980_a2_notTopEquiv n) t.1).2,
            ((putnam_1980_a2_notTopEquiv n) t.2.1).2,
            ((putnam_1980_a2_notTopEquiv n) t.2.2).2]⟩
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr t))) =>
      ⟨(((putnam_1980_a2_notTopEquiv n) t.1).1,
        ((putnam_1980_a2_notTopEquiv n) t.2.1).1,
        ((putnam_1980_a2_notTopEquiv n) t.2.2).1,
        putnam_1980_a2_top n), by
          simp [putnam_1980_a2_expGood, ((putnam_1980_a2_notTopEquiv n) t.1).2,
            ((putnam_1980_a2_notTopEquiv n) t.2.1).2,
            ((putnam_1980_a2_notTopEquiv n) t.2.2).2]⟩

private def putnam_1980_a2_badEquiv (n : ℕ) :
    {q : Putnam1980A2Exp4 n // ¬ putnam_1980_a2_expGood n q} ≃
      Putnam1980A2BadData n where
  toFun := putnam_1980_a2_badToData n
  invFun := putnam_1980_a2_dataToBad n
  left_inv q := by
    grind [putnam_1980_a2_badToData, putnam_1980_a2_dataToBad,
      putnam_1980_a2_expGood]
  right_inv d := by
    grind [putnam_1980_a2_badToData, putnam_1980_a2_dataToBad,
      putnam_1980_a2_expGood]

private lemma putnam_1980_a2_exp4_natCard (n : ℕ) :
    Nat.card (Putnam1980A2Exp4 n) = (n + 1) ^ 4 := by
  simp [Putnam1980A2Exp4]
  ring

private lemma putnam_1980_a2_badData_natCard (n : ℕ) :
    Nat.card (Putnam1980A2BadData n) = n ^ 4 + 4 * n ^ 3 := by
  simp [Putnam1980A2BadData, Putnam1980A2OneTopData, Putnam1980A2FourFin,
    Putnam1980A2TripleFin]
  ring

private lemma putnam_1980_a2_goodExp_natCard (n : ℕ) :
    Nat.card {q : Putnam1980A2Exp4 n // putnam_1980_a2_expGood n q} =
      1 + 4 * n + 6 * n ^ 2 := by
  classical
  have hsplit := Nat.card_congr (Equiv.sumCompl (putnam_1980_a2_expGood n))
  rw [Nat.card_sum] at hsplit
  have hbad :
      Nat.card {q : Putnam1980A2Exp4 n // ¬ putnam_1980_a2_expGood n q} =
        n ^ 4 + 4 * n ^ 3 := by
    exact (Nat.card_congr (putnam_1980_a2_badEquiv n)).trans
      (putnam_1980_a2_badData_natCard n)
  rw [hbad, putnam_1980_a2_exp4_natCard n] at hsplit
  apply Nat.add_right_cancel (m := n ^ 4 + 4 * n ^ 3)
  calc
    Nat.card {q : Putnam1980A2Exp4 n // putnam_1980_a2_expGood n q} +
        (n ^ 4 + 4 * n ^ 3) = (n + 1) ^ 4 := hsplit
    _ = (1 + 4 * n + 6 * n ^ 2) + (n ^ 4 + 4 * n ^ 3) := by ring

private lemma putnam_1980_a2_prime_factorization_ne {p q : ℕ}
    (hq : Nat.Prime q) (hpq : p ≠ q) :
    (Nat.factorization q) p = 0 := by
  rw [Nat.factorization_eq_zero_iff]
  by_cases hp : Nat.Prime p
  · right; left
    intro hdiv
    have hcases := (Nat.dvd_prime hq).mp hdiv
    rcases hcases with hp1 | hpqeq
    · exact hp.ne_one hp1
    · exact hpq hpqeq
  · exact Or.inl hp

private lemma putnam_1980_a2_factorization_num_three (i j : ℕ) :
    (3 ^ i * 7 ^ j).factorization 3 = i := by
  rw [Nat.factorization_mul]
  · rw [Nat.factorization_pow, Nat.factorization_pow]
    simp [Nat.prime_three.factorization_self,
      Nat.factorization_eq_zero_of_not_dvd (by norm_num : ¬ 3 ∣ 7)]
  · positivity
  · positivity

private lemma putnam_1980_a2_factorization_num_seven (i j : ℕ) :
    (3 ^ i * 7 ^ j).factorization 7 = j := by
  rw [Nat.factorization_mul]
  · rw [Nat.factorization_pow, Nat.factorization_pow]
    simp [Nat.prime_seven.factorization_self,
      Nat.factorization_eq_zero_of_not_dvd (by norm_num : ¬ 7 ∣ 3)]
  · positivity
  · positivity

private lemma putnam_1980_a2_factorization_three_le_of_dvd {r s a : ℕ}
    (ha : a ≠ 0) (hdvd : a ∣ 3 ^ r * 7 ^ s) :
    a.factorization 3 ≤ r := by
  have hle := (Nat.factorization_le_iff_dvd ha (by positivity)).2 hdvd
  have hle3 := hle 3
  rw [putnam_1980_a2_factorization_num_three] at hle3
  exact hle3

private lemma putnam_1980_a2_factorization_seven_le_of_dvd {r s a : ℕ}
    (ha : a ≠ 0) (hdvd : a ∣ 3 ^ r * 7 ^ s) :
    a.factorization 7 ≤ s := by
  have hle := (Nat.factorization_le_iff_dvd ha (by positivity)).2 hdvd
  have hle7 := hle 7
  rw [putnam_1980_a2_factorization_num_seven] at hle7
  exact hle7

private lemma putnam_1980_a2_factorization_num_other {i j p : ℕ}
    (hp3 : p ≠ 3) (hp7 : p ≠ 7) :
    (3 ^ i * 7 ^ j).factorization p = 0 := by
  rw [Nat.factorization_mul]
  · rw [Nat.factorization_pow, Nat.factorization_pow]
    simp [putnam_1980_a2_prime_factorization_ne Nat.prime_three hp3,
      putnam_1980_a2_prime_factorization_ne Nat.prime_seven hp7]
  · positivity
  · positivity

private lemma putnam_1980_a2_factorization_lcm3
    (a b c p : ℕ) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    (Nat.lcm (Nat.lcm a b) c).factorization p =
      max (max (a.factorization p) (b.factorization p)) (c.factorization p) := by
  rw [Nat.factorization_lcm]
  · rw [Nat.factorization_lcm]
    · simp [Finsupp.sup_apply]
    · exact ha
    · exact hb
  · exact Nat.lcm_ne_zero ha hb
  · exact hc

private lemma putnam_1980_a2_lcm_factorization_three_eq {r s a b c : ℕ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (h : 3 ^ r * 7 ^ s = Nat.lcm (Nat.lcm a b) c) :
    max (max (a.factorization 3) (b.factorization 3)) (c.factorization 3) = r := by
  have hf := congrArg (fun n : ℕ => n.factorization 3) h
  try dsimp only at hf
  rw [putnam_1980_a2_factorization_num_three,
    putnam_1980_a2_factorization_lcm3 a b c 3 ha hb hc] at hf
  exact hf.symm

private lemma putnam_1980_a2_lcm_factorization_seven_eq {r s a b c : ℕ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (h : 3 ^ r * 7 ^ s = Nat.lcm (Nat.lcm a b) c) :
    max (max (a.factorization 7) (b.factorization 7)) (c.factorization 7) = s := by
  have hf := congrArg (fun n : ℕ => n.factorization 7) h
  try dsimp only at hf
  rw [putnam_1980_a2_factorization_num_seven,
    putnam_1980_a2_factorization_lcm3 a b c 7 ha hb hc] at hf
  exact hf.symm

private lemma putnam_1980_a2_lcm_num_eq {r s i1 i2 i3 j1 j2 j3 : ℕ}
    (hmax3 : max (max i1 i2) i3 = r)
    (hmax7 : max (max j1 j2) j3 = s) :
    Nat.lcm (Nat.lcm (3 ^ i1 * 7 ^ j1) (3 ^ i2 * 7 ^ j2))
        (3 ^ i3 * 7 ^ j3) =
      3 ^ r * 7 ^ s := by
  apply Nat.eq_of_factorization_eq
  · exact Nat.lcm_ne_zero (Nat.lcm_ne_zero (by positivity) (by positivity)) (by positivity)
  · positivity
  intro p
  by_cases hp3 : p = 3
  · subst p
    rw [putnam_1980_a2_factorization_lcm3]
    · simp [Nat.factorization_mul, Nat.factorization_pow,
        Nat.prime_three.factorization_self,
        Nat.factorization_eq_zero_of_not_dvd (by norm_num : ¬ 3 ∣ 7), hmax3]
    · positivity
    · positivity
    · positivity
  · by_cases hp7 : p = 7
    · subst p
      rw [putnam_1980_a2_factorization_lcm3]
      · simp [Nat.factorization_mul, Nat.factorization_pow,
          Nat.prime_seven.factorization_self,
          Nat.factorization_eq_zero_of_not_dvd (by norm_num : ¬ 7 ∣ 3), hmax7]
      · positivity
      · positivity
      · positivity
    · rw [putnam_1980_a2_factorization_lcm3]
      · simp [Nat.factorization_mul, Nat.factorization_pow,
          putnam_1980_a2_prime_factorization_ne Nat.prime_three hp3,
          putnam_1980_a2_prime_factorization_ne Nat.prime_seven hp7]
      · positivity
      · positivity
      · positivity

private lemma putnam_1980_a2_good_of_max {r x1 x2 x3 x4 : ℕ}
    (h1 : x1 ≤ r) (h2 : x2 ≤ r) (h3 : x3 ≤ r) (h4 : x4 ≤ r)
    (h123 : max (max x1 x2) x3 = r)
    (h124 : max (max x1 x2) x4 = r)
    (h134 : max (max x1 x3) x4 = r)
    (h234 : max (max x2 x3) x4 = r) :
    putnam_1980_a2_expGood r
      (⟨x1, Nat.lt_succ_of_le h1⟩, ⟨x2, Nat.lt_succ_of_le h2⟩,
       ⟨x3, Nat.lt_succ_of_le h3⟩, ⟨x4, Nat.lt_succ_of_le h4⟩) := by
  by_cases hx1 : x1 = r <;> by_cases hx2 : x2 = r <;>
  by_cases hx3 : x3 = r <;> by_cases hx4 : x4 = r
  all_goals
    simp [putnam_1980_a2_expGood, putnam_1980_a2_top, Fin.ext_iff,
      hx1, hx2, hx3, hx4]
  all_goals
    try have hx1lt : x1 < r := lt_of_le_of_ne h1 hx1
    try have hx2lt : x2 < r := lt_of_le_of_ne h2 hx2
    try have hx3lt : x3 < r := lt_of_le_of_ne h3 hx3
    try have hx4lt : x4 < r := lt_of_le_of_ne h4 hx4
    first
    | have : max (max x1 x2) x3 < r := by simp [hx1lt, hx2lt, hx3lt]
      omega
    | have : max (max x1 x2) x4 < r := by simp [hx1lt, hx2lt, hx4lt]
      omega
    | have : max (max x1 x3) x4 < r := by simp [hx1lt, hx3lt, hx4lt]
      omega
    | have : max (max x2 x3) x4 < r := by simp [hx2lt, hx3lt, hx4lt]
      omega

private lemma putnam_1980_a2_maxes_of_good {r : ℕ} {q : Putnam1980A2Exp4 r}
    (h : putnam_1980_a2_expGood r q) :
    max (max q.1.1 q.2.1.1) q.2.2.1.1 = r ∧
    max (max q.1.1 q.2.1.1) q.2.2.2.1 = r ∧
    max (max q.1.1 q.2.2.1.1) q.2.2.2.1 = r ∧
    max (max q.2.1.1 q.2.2.1.1) q.2.2.2.1 = r := by
  have b1 : q.1.1 ≤ r := Nat.le_of_lt_succ q.1.2
  have b2 : q.2.1.1 ≤ r := Nat.le_of_lt_succ q.2.1.2
  have b3 : q.2.2.1.1 ≤ r := Nat.le_of_lt_succ q.2.2.1.2
  have b4 : q.2.2.2.1 ≤ r := Nat.le_of_lt_succ q.2.2.2.2
  rcases h with h | h | h | h | h | h <;>
    rcases h with ⟨ha, hb⟩ <;>
    simp [putnam_1980_a2_top, Fin.ext_iff] at ha hb <;>
    simp [ha, hb, b1, b2, b3, b4]

private lemma putnam_1980_a2_eq_num_of_dvd_target {r s a : ℕ}
    (ha : a ≠ 0) (hdvd : a ∣ 3 ^ r * 7 ^ s) :
    a = 3 ^ (a.factorization 3) * 7 ^ (a.factorization 7) := by
  apply Nat.eq_of_factorization_eq ha (by positivity)
  intro p
  by_cases hp3 : p = 3
  · subst p
    simp [Nat.factorization_mul, Nat.factorization_pow, Nat.prime_three.factorization_self,
      Nat.factorization_eq_zero_of_not_dvd (by norm_num : ¬ 3 ∣ 7)]
  · by_cases hp7 : p = 7
    · subst p
      simp [Nat.factorization_mul, Nat.factorization_pow, Nat.prime_seven.factorization_self,
        Nat.factorization_eq_zero_of_not_dvd (by norm_num : ¬ 7 ∣ 3)]
    · have hle : a.factorization ≤ (3 ^ r * 7 ^ s).factorization :=
        (Nat.factorization_le_iff_dvd ha (by positivity)).2 hdvd
      have htarget : (3 ^ r * 7 ^ s).factorization p = 0 :=
        putnam_1980_a2_factorization_num_other hp3 hp7
      have ha0 : a.factorization p = 0 := by
        have := hle p
        omega
      simp [Nat.factorization_mul, Nat.factorization_pow,
        putnam_1980_a2_prime_factorization_ne Nat.prime_three hp3,
        putnam_1980_a2_prime_factorization_ne Nat.prime_seven hp7, ha0]
/--
Let $r$ and $s$ be positive integers. Derive a formula for the number of ordered quadruples $(a,b,c,d)$ of positive integers such that $3^r \cdot 7^s=\text{lcm}[a,b,c]=\text{lcm}[a,b,d]=\text{lcm}[a,c,d]=\text{lcm}[b,c,d]$. The answer should be a function of $r$ and $s$. (Note that $\text{lcm}[x,y,z]$ denotes the least common multiple of $x,y,z$.)
-/
theorem putnam_1980_a2
    (r s : ℕ)
    (abcdlcm : ℕ → ℕ → ℕ → ℕ → Prop)
    (rspos : r > 0 ∧ s > 0)
    (habcdlcm : ∀ a b c d : ℕ, abcdlcm a b c d ↔
      (a > 0 ∧ b > 0 ∧ c > 0 ∧ d > 0 ∧
      (3 ^ r * 7 ^ s = Nat.lcm (Nat.lcm a b) c) ∧
      (3 ^ r * 7 ^ s = Nat.lcm (Nat.lcm a b) d) ∧
      (3 ^ r * 7 ^ s = Nat.lcm (Nat.lcm a c) d) ∧
      (3 ^ r * 7 ^ s = Nat.lcm (Nat.lcm b c) d))) :
    {(a, b, c, d) : ℕ × ℕ × ℕ × ℕ | abcdlcm a b c d}.encard = putnam_1980_a2_solution r s :=
  by
    classical
    have _ := rspos
    let N : ℕ := 3 ^ r * 7 ^ s
    let S : Set (ℕ × ℕ × ℕ × ℕ) :=
      {(a, b, c, d) : ℕ × ℕ × ℕ × ℕ | abcdlcm a b c d}
    let T : Set (ℕ × ℕ × ℕ × ℕ) :=
      {(a, b, c, d) : ℕ × ℕ × ℕ × ℕ |
        a > 0 ∧ b > 0 ∧ c > 0 ∧ d > 0 ∧
        (3 ^ r * 7 ^ s = Nat.lcm (Nat.lcm a b) c) ∧
        (3 ^ r * 7 ^ s = Nat.lcm (Nat.lcm a b) d) ∧
        (3 ^ r * 7 ^ s = Nat.lcm (Nat.lcm a c) d) ∧
        (3 ^ r * 7 ^ s = Nat.lcm (Nat.lcm b c) d)}
    let Good (n : ℕ) := {q : Putnam1980A2Exp4 n // putnam_1980_a2_expGood n q}
    have hST : S = T := by
      ext x
      rcases x with ⟨a, b, c, d⟩
      exact habcdlcm a b c d
    let toGood : T → Good r × Good s := fun x => by
      rcases x with ⟨⟨a, b, c, d⟩, hx⟩
      rcases hx with
        ⟨ha_pos, hb_pos, hc_pos, hd_pos, hABC, hABD, hACD, hBCD⟩
      have ha_ne : a ≠ 0 := Nat.ne_of_gt ha_pos
      have hb_ne : b ≠ 0 := Nat.ne_of_gt hb_pos
      have hc_ne : c ≠ 0 := Nat.ne_of_gt hc_pos
      have hd_ne : d ≠ 0 := Nat.ne_of_gt hd_pos
      have ha_dvd : a ∣ N := by
        change a ∣ 3 ^ r * 7 ^ s
        rw [hABC]
        exact dvd_trans (Nat.dvd_lcm_left a b) (Nat.dvd_lcm_left (Nat.lcm a b) c)
      have hb_dvd : b ∣ N := by
        change b ∣ 3 ^ r * 7 ^ s
        rw [hABC]
        exact dvd_trans (Nat.dvd_lcm_right a b) (Nat.dvd_lcm_left (Nat.lcm a b) c)
      have hc_dvd : c ∣ N := by
        change c ∣ 3 ^ r * 7 ^ s
        rw [hABC]
        exact Nat.dvd_lcm_right (Nat.lcm a b) c
      have hd_dvd : d ∣ N := by
        change d ∣ 3 ^ r * 7 ^ s
        rw [hABD]
        exact Nat.dvd_lcm_right (Nat.lcm a b) d
      have a3_le :=
        putnam_1980_a2_factorization_three_le_of_dvd ha_ne (by simpa [N] using ha_dvd)
      have b3_le :=
        putnam_1980_a2_factorization_three_le_of_dvd hb_ne (by simpa [N] using hb_dvd)
      have c3_le :=
        putnam_1980_a2_factorization_three_le_of_dvd hc_ne (by simpa [N] using hc_dvd)
      have d3_le :=
        putnam_1980_a2_factorization_three_le_of_dvd hd_ne (by simpa [N] using hd_dvd)
      have a7_le :=
        putnam_1980_a2_factorization_seven_le_of_dvd ha_ne (by simpa [N] using ha_dvd)
      have b7_le :=
        putnam_1980_a2_factorization_seven_le_of_dvd hb_ne (by simpa [N] using hb_dvd)
      have c7_le :=
        putnam_1980_a2_factorization_seven_le_of_dvd hc_ne (by simpa [N] using hc_dvd)
      have d7_le :=
        putnam_1980_a2_factorization_seven_le_of_dvd hd_ne (by simpa [N] using hd_dvd)
      have hABC3 := putnam_1980_a2_lcm_factorization_three_eq ha_ne hb_ne hc_ne hABC
      have hABD3 := putnam_1980_a2_lcm_factorization_three_eq ha_ne hb_ne hd_ne hABD
      have hACD3 := putnam_1980_a2_lcm_factorization_three_eq ha_ne hc_ne hd_ne hACD
      have hBCD3 := putnam_1980_a2_lcm_factorization_three_eq hb_ne hc_ne hd_ne hBCD
      have hABC7 := putnam_1980_a2_lcm_factorization_seven_eq ha_ne hb_ne hc_ne hABC
      have hABD7 := putnam_1980_a2_lcm_factorization_seven_eq ha_ne hb_ne hd_ne hABD
      have hACD7 := putnam_1980_a2_lcm_factorization_seven_eq ha_ne hc_ne hd_ne hACD
      have hBCD7 := putnam_1980_a2_lcm_factorization_seven_eq hb_ne hc_ne hd_ne hBCD
      let er : Putnam1980A2Exp4 r :=
        (⟨a.factorization 3, Nat.lt_succ_of_le a3_le⟩,
         ⟨b.factorization 3, Nat.lt_succ_of_le b3_le⟩,
         ⟨c.factorization 3, Nat.lt_succ_of_le c3_le⟩,
         ⟨d.factorization 3, Nat.lt_succ_of_le d3_le⟩)
      let es : Putnam1980A2Exp4 s :=
        (⟨a.factorization 7, Nat.lt_succ_of_le a7_le⟩,
         ⟨b.factorization 7, Nat.lt_succ_of_le b7_le⟩,
         ⟨c.factorization 7, Nat.lt_succ_of_le c7_le⟩,
         ⟨d.factorization 7, Nat.lt_succ_of_le d7_le⟩)
      have her : putnam_1980_a2_expGood r er :=
        putnam_1980_a2_good_of_max a3_le b3_le c3_le d3_le hABC3 hABD3 hACD3 hBCD3
      have hes : putnam_1980_a2_expGood s es :=
        putnam_1980_a2_good_of_max a7_le b7_le c7_le d7_le hABC7 hABD7 hACD7 hBCD7
      exact ⟨⟨er, her⟩, ⟨es, hes⟩⟩
    let fromGood : Good r × Good s → T := fun y => by
      rcases y with ⟨⟨er, her⟩, ⟨es, hes⟩⟩
      let a := 3 ^ er.1.1 * 7 ^ es.1.1
      let b := 3 ^ er.2.1.1 * 7 ^ es.2.1.1
      let c := 3 ^ er.2.2.1.1 * 7 ^ es.2.2.1.1
      let d := 3 ^ er.2.2.2.1 * 7 ^ es.2.2.2.1
      have hr := putnam_1980_a2_maxes_of_good her
      have hs := putnam_1980_a2_maxes_of_good hes
      refine ⟨(a, b, c, d), ?_⟩
      exact ⟨by positivity, by positivity, by positivity, by positivity,
        (putnam_1980_a2_lcm_num_eq hr.1 hs.1).symm,
        (putnam_1980_a2_lcm_num_eq hr.2.1 hs.2.1).symm,
        (putnam_1980_a2_lcm_num_eq hr.2.2.1 hs.2.2.1).symm,
        (putnam_1980_a2_lcm_num_eq hr.2.2.2 hs.2.2.2).symm⟩
    have e : T ≃ Good r × Good s := {
      toFun := toGood
      invFun := fromGood
      left_inv x := by
        rcases x with ⟨⟨a, b, c, d⟩, hx⟩
        apply Subtype.ext
        rcases hx with
          ⟨ha_pos, hb_pos, hc_pos, hd_pos, hABC, hABD, hACD, hBCD⟩
        have ha_ne : a ≠ 0 := Nat.ne_of_gt ha_pos
        have hb_ne : b ≠ 0 := Nat.ne_of_gt hb_pos
        have hc_ne : c ≠ 0 := Nat.ne_of_gt hc_pos
        have hd_ne : d ≠ 0 := Nat.ne_of_gt hd_pos
        have ha_dvd : a ∣ N := by
          change a ∣ 3 ^ r * 7 ^ s
          rw [hABC]
          exact dvd_trans (Nat.dvd_lcm_left a b) (Nat.dvd_lcm_left (Nat.lcm a b) c)
        have hb_dvd : b ∣ N := by
          change b ∣ 3 ^ r * 7 ^ s
          rw [hABC]
          exact dvd_trans (Nat.dvd_lcm_right a b) (Nat.dvd_lcm_left (Nat.lcm a b) c)
        have hc_dvd : c ∣ N := by
          change c ∣ 3 ^ r * 7 ^ s
          rw [hABC]
          exact Nat.dvd_lcm_right (Nat.lcm a b) c
        have hd_dvd : d ∣ N := by
          change d ∣ 3 ^ r * 7 ^ s
          rw [hABD]
          exact Nat.dvd_lcm_right (Nat.lcm a b) d
        have ea := putnam_1980_a2_eq_num_of_dvd_target ha_ne (by simpa [N] using ha_dvd)
        have eb := putnam_1980_a2_eq_num_of_dvd_target hb_ne (by simpa [N] using hb_dvd)
        have ec := putnam_1980_a2_eq_num_of_dvd_target hc_ne (by simpa [N] using hc_dvd)
        have ed := putnam_1980_a2_eq_num_of_dvd_target hd_ne (by simpa [N] using hd_dvd)
        change
          (3 ^ (a.factorization 3) * 7 ^ (a.factorization 7),
            3 ^ (b.factorization 3) * 7 ^ (b.factorization 7),
            3 ^ (c.factorization 3) * 7 ^ (c.factorization 7),
            3 ^ (d.factorization 3) * 7 ^ (d.factorization 7)) =
              (a, b, c, d)
        simp [← ea, ← eb, ← ec, ← ed]
      right_inv y := by
        rcases y with ⟨⟨er, her⟩, ⟨es, hes⟩⟩
        apply Prod.ext
        · apply Subtype.ext
          ext <;>
            simp [toGood, fromGood, Nat.prime_three.factorization_self,
              Nat.factorization_eq_zero_of_not_dvd (by norm_num : ¬ 3 ∣ 7)]
        · apply Subtype.ext
          ext <;>
            simp [toGood, fromGood, Nat.prime_seven.factorization_self,
              Nat.factorization_eq_zero_of_not_dvd (by norm_num : ¬ 7 ∣ 3)]
    }
    change S.encard = putnam_1980_a2_solution r s
    rw [hST]
    calc
      T.encard = ENat.card (Good r × Good s) := by
        rw [Set.encard, ENat.card_congr e]
      _ = Nat.card (Good r × Good s) := by
        rw [ENat.card_eq_coe_natCard]
      _ = putnam_1980_a2_solution r s := by
        have hcardR : Nat.card (Good r) = 1 + 4 * r + 6 * r ^ 2 := by
          change Nat.card {q : Putnam1980A2Exp4 r // putnam_1980_a2_expGood r q} =
            1 + 4 * r + 6 * r ^ 2
          exact putnam_1980_a2_goodExp_natCard r
        have hcardS : Nat.card (Good s) = 1 + 4 * s + 6 * s ^ 2 := by
          change Nat.card {q : Putnam1980A2Exp4 s // putnam_1980_a2_expGood s q} =
            1 + 4 * s + 6 * s ^ 2
          exact putnam_1980_a2_goodExp_natCard s
        have hcardProd : Nat.card (Good r × Good s) =
            (1 + 4 * r + 6 * r ^ 2) * (1 + 4 * s + 6 * s ^ 2) := by
          rw [Nat.card_prod, hcardR, hcardS]
        exact_mod_cast hcardProd
