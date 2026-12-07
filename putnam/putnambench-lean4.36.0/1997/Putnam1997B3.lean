import Mathlib

open Filter Topology Bornology Set

private def putnam_1997_b3_H (n : ℕ) : ℚ :=
  ∑ m ∈ Finset.Icc (1 : ℕ) n, (1 / (m : ℚ) : ℚ)

private def putnam_1997_b3_good (q : ℚ) : Prop :=
  ¬ (5 : ℕ) ∣ q.den

private def putnam_1997_b3_A (n : ℕ) : ℚ :=
  ∑ m ∈ (Finset.Icc (1 : ℕ) n).filter (fun m => ¬ (5 : ℕ) ∣ m),
    (1 / (m : ℚ) : ℚ)

private def putnam_1997_b3_ans : Set ℕ :=
  {n | (1 ≤ n ∧ n ≤ 4) ∨ (20 ≤ n ∧ n ≤ 24) ∨
    (100 ≤ n ∧ n ≤ 104) ∨ (120 ≤ n ∧ n ≤ 124)}

private lemma putnam_1997_b3_good_of_num_dvd_five {q : ℚ}
    (h : (5 : ℤ) ∣ q.num) : putnam_1997_b3_good q := by
  intro hden
  have hnumNat : (5 : ℕ) ∣ q.num.natAbs := by
    exact (Int.natAbs_dvd_natAbs (a := (5 : ℤ)) (b := q.num)).2 h
  exact (Nat.not_coprime_of_dvd_of_dvd (by norm_num : 1 < (5 : ℕ)) hnumNat hden)
    q.reduced

private lemma putnam_1997_b3_good_div_five_of_num_dvd {q : ℚ}
    (h : (5 : ℤ) ∣ q.num) : putnam_1997_b3_good (q / (5 : ℚ)) := by
  rcases h with ⟨k, hk⟩
  have hrepr : q / (5 : ℚ) = Rat.divInt k q.den := by
    calc
      q / (5 : ℚ) = ((q.num : ℚ) / (q.den : ℚ)) / (5 : ℚ) := by
        rw [Rat.num_div_den]
      _ = (((5 * k : ℤ) : ℚ) / (q.den : ℚ)) / (5 : ℚ) := by
        rw [hk]
      _ = (k : ℚ) / (q.den : ℚ) := by
        have hd : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_ne_zero
        field_simp [hd]
        norm_num [Int.cast_mul, mul_comm, mul_left_comm, mul_assoc]
      _ = mkRat k q.den := by
        rw [Rat.mkRat_eq_div]
      _ = Rat.divInt k q.den := by
        rw [Rat.mkRat_eq_divInt]
  rw [hrepr]
  intro hden
  have hdvdInt : ((Rat.divInt k (q.den : ℤ)).den : ℤ) ∣ (q.den : ℤ) :=
    Rat.den_dvd k (q.den : ℤ)
  have hdvdNat : (Rat.divInt k (q.den : ℤ)).den ∣ q.den := by
    exact (Int.natCast_dvd_natCast).1 hdvdInt
  exact putnam_1997_b3_good_of_num_dvd_five (q := q) ⟨k, hk⟩
    (dvd_trans hden hdvdNat)

private lemma putnam_1997_b3_good_add {q r : ℚ}
    (hq : putnam_1997_b3_good q) (hr : putnam_1997_b3_good r) :
    putnam_1997_b3_good (q + r) := by
  intro hden
  have hprod : (5 : ℕ) ∣ q.den * r.den := dvd_trans hden (Rat.add_den_dvd q r)
  rcases (show Nat.Prime (5 : ℕ) by norm_num).dvd_mul.mp hprod with hq5 | hr5
  · exact hq hq5
  · exact hr hr5

private lemma putnam_1997_b3_good_sub {q r : ℚ}
    (hq : putnam_1997_b3_good q) (hr : putnam_1997_b3_good r) :
    putnam_1997_b3_good (q - r) := by
  intro hden
  have hprod : (5 : ℕ) ∣ q.den * r.den := dvd_trans hden (Rat.sub_den_dvd q r)
  rcases (show Nat.Prime (5 : ℕ) by norm_num).dvd_mul.mp hprod with hq5 | hr5
  · exact hq hq5
  · exact hr hr5

private lemma putnam_1997_b3_num_dvd_five_of_five_mul_good {q : ℚ}
    (hq : putnam_1997_b3_good q) :
    (5 : ℤ) ∣ ((5 : ℚ) * q).num := by
  have h5cop : (5 : ℕ).Coprime q.den := by
    exact ((show Nat.Prime (5 : ℕ) by norm_num).coprime_iff_not_dvd).2 hq
  have hcopNat : ((5 : ℕ) * q.num.natAbs).Coprime q.den := by
    exact h5cop.mul_left q.reduced
  have hcop : (((5 : ℤ) * q.num).natAbs).Coprime ((q.den : ℤ).natAbs) := by
    simpa [Int.natAbs_mul, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using hcopNat
  have hdenpos : (0 : ℤ) < (q.den : ℤ) := by exact_mod_cast q.den_pos
  have hrepr : (5 : ℚ) * q =
      (((5 : ℤ) * q.num : ℤ) : ℚ) / (((q.den : ℤ) : ℚ)) := by
    calc
      (5 : ℚ) * q = (5 : ℚ) * ((q.num : ℚ) / (((q.den : ℤ) : ℚ))) := by
        norm_num [Rat.num_div_den]
      _ = (((5 : ℤ) * q.num : ℤ) : ℚ) / (((q.den : ℤ) : ℚ)) := by
        have hd : (((q.den : ℤ) : ℚ)) ≠ 0 := by exact_mod_cast q.den_ne_zero
        field_simp [hd]
        norm_num [Int.cast_mul, mul_comm, mul_left_comm, mul_assoc]
  rw [hrepr]
  have hnum := Rat.num_div_eq_of_coprime (a := (5 : ℤ) * q.num)
    (b := (q.den : ℤ)) hdenpos hcop
  rw [hnum]
  exact dvd_mul_right (5 : ℤ) q.num

private lemma putnam_1997_b3_num_dvd_five_of_eq_five_mul_good {x q : ℚ}
    (hq : putnam_1997_b3_good q) (hx : x = (5 : ℚ) * q) :
    (5 : ℤ) ∣ x.num := by
  rw [hx]
  exact putnam_1997_b3_num_dvd_five_of_five_mul_good hq

private lemma putnam_1997_b3_good_div_five_add_iff_num {x a : ℚ}
    (ha : putnam_1997_b3_good a) :
    putnam_1997_b3_good (x / (5 : ℚ) + a) ↔ (5 : ℤ) ∣ x.num := by
  constructor
  · intro hy
    have hq : putnam_1997_b3_good ((x / (5 : ℚ) + a) - a) :=
      putnam_1997_b3_good_sub hy ha
    refine putnam_1997_b3_num_dvd_five_of_eq_five_mul_good hq ?_
    ring
  · intro hx
    exact putnam_1997_b3_good_add (putnam_1997_b3_good_div_five_of_num_dvd hx) ha

private lemma putnam_1997_b3_good_inv_nat {m : ℕ} (hm : ¬ (5 : ℕ) ∣ m) :
    putnam_1997_b3_good (1 / (m : ℚ) : ℚ) := by
  have hrepr : (1 / (m : ℚ) : ℚ) = Rat.divInt 1 (m : ℤ) := by
    rw [Rat.divInt_eq_div]
    norm_num
  rw [hrepr]
  intro hden
  have hdvdInt : ((Rat.divInt 1 (m : ℤ)).den : ℤ) ∣ (m : ℤ) :=
    Rat.den_dvd 1 (m : ℤ)
  have hdvdNat : (Rat.divInt 1 (m : ℤ)).den ∣ m := by
    exact (Int.natCast_dvd_natCast).1 hdvdInt
  exact hm (dvd_trans hden hdvdNat)

private lemma putnam_1997_b3_good_sum {α : Type*} {s : Finset α} {f : α → ℚ}
    (h : ∀ x ∈ s, putnam_1997_b3_good (f x)) :
    putnam_1997_b3_good (∑ x ∈ s, f x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp [putnam_1997_b3_good]
  | insert a s has ih =>
      rw [Finset.sum_insert has]
      exact putnam_1997_b3_good_add
        (h a (by simp))
        (ih (fun x hx => h x (by simp [hx])))

private lemma putnam_1997_b3_good_A (n : ℕ) : putnam_1997_b3_good (putnam_1997_b3_A n) := by
  unfold putnam_1997_b3_A
  refine putnam_1997_b3_good_sum ?_
  intro m hm
  exact putnam_1997_b3_good_inv_nat ((Finset.mem_filter.mp hm).2)

private lemma putnam_1997_b3_inv_nat_multiple_five {m : ℕ}
    (hmpos : 1 ≤ m) (hdiv : (5 : ℕ) ∣ m) :
    (1 / (m : ℚ) : ℚ) = (1 / ((m / 5 : ℕ) : ℚ) : ℚ) / (5 : ℚ) := by
  have hm : m = 5 * (m / 5) := (Nat.mul_div_cancel' hdiv).symm
  have hkpos : 0 < m / 5 := by
    rcases hdiv with ⟨k, hk⟩
    rw [hk]
    rw [Nat.mul_div_right _ (by norm_num : 0 < 5)]
    omega
  rw [hm]
  simp
  have hkq : (((m / 5 : ℕ) : ℚ)) ≠ 0 := by exact_mod_cast hkpos.ne'
  field_simp [hkq]

private lemma putnam_1997_b3_multiples_sum_eq (n : ℕ) :
    (∑ m ∈ (Finset.Icc (1 : ℕ) n).filter (fun m => (5 : ℕ) ∣ m),
      (1 / (m : ℚ) : ℚ)) = putnam_1997_b3_H (n / 5) / (5 : ℚ) := by
  unfold putnam_1997_b3_H
  rw [Finset.sum_div]
  refine Finset.sum_bij (fun m _hm => m / 5) ?hi ?hinj ?hsurj ?hval
  · intro m hmraw
    rw [Finset.mem_filter] at hmraw
    rw [Finset.mem_Icc]
    rw [Finset.mem_Icc] at hmraw
    constructor
    · change 1 ≤ m / 5
      rcases hmraw.2 with ⟨k, hk⟩
      rw [hk]
      rw [Nat.mul_div_right _ (by norm_num : 0 < 5)]
      omega
    · change m / 5 ≤ n / 5
      exact Nat.div_le_div_right hmraw.1.2
  · intro m1 hm1raw m2 hm2raw hEq
    rw [Finset.mem_filter] at hm1raw hm2raw
    change m1 / 5 = m2 / 5 at hEq
    have hdiv1 : (5 : ℕ) ∣ m1 := hm1raw.2
    have hdiv2 : (5 : ℕ) ∣ m2 := hm2raw.2
    calc
      m1 = 5 * (m1 / 5) := (Nat.mul_div_cancel' hdiv1).symm
      _ = 5 * (m2 / 5) := by rw [hEq]
      _ = m2 := Nat.mul_div_cancel' hdiv2
  · intro k hk
    rw [Finset.mem_Icc] at hk
    refine ⟨5 * k, ?_, ?_⟩
    · rw [Finset.mem_filter]
      constructor
      · rw [Finset.mem_Icc]
        constructor
        · omega
        · have hle : k * 5 ≤ n :=
            (Nat.le_div_iff_mul_le (by norm_num : 0 < 5)).mp hk.2
          omega
      · exact dvd_mul_right 5 k
    · change (5 * k) / 5 = k
      rw [Nat.mul_div_right _ (by norm_num : 0 < 5)]
  · intro m hmraw
    rw [Finset.mem_filter] at hmraw
    rw [Finset.mem_Icc] at hmraw
    exact putnam_1997_b3_inv_nat_multiple_five hmraw.1.1 hmraw.2

private lemma putnam_1997_b3_harmonic_decomp (n : ℕ) :
    putnam_1997_b3_H n =
      putnam_1997_b3_H (n / 5) / (5 : ℚ) + putnam_1997_b3_A n := by
  unfold putnam_1997_b3_H putnam_1997_b3_A
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.Icc (1 : ℕ) n)
    (fun m => (5 : ℕ) ∣ m) (fun m => (1 / (m : ℚ) : ℚ))
  rw [← hsplit]
  rw [putnam_1997_b3_multiples_sum_eq]
  simp [putnam_1997_b3_H]

private lemma putnam_1997_b3_good_harmonic_iff_num (n : ℕ) :
    putnam_1997_b3_good (putnam_1997_b3_H n) ↔
      (5 : ℤ) ∣ (putnam_1997_b3_H (n / 5)).num := by
  rw [putnam_1997_b3_harmonic_decomp n]
  exact putnam_1997_b3_good_div_five_add_iff_num (putnam_1997_b3_good_A n)

private lemma putnam_1997_b3_zero_floor_of_answer {n : ℕ}
    (hn : n ∈ putnam_1997_b3_ans) :
    (5 : ℤ) ∣ (putnam_1997_b3_H (n / 5)).num := by
  unfold putnam_1997_b3_ans at hn
  rcases hn with h | h | h | h
  · rcases h with ⟨hlo, hhi⟩
    interval_cases n <;> norm_num [putnam_1997_b3_H, Finset.sum_Icc_succ_top]
  · rcases h with ⟨hlo, hhi⟩
    interval_cases n <;> norm_num [putnam_1997_b3_H, Finset.sum_Icc_succ_top]
  · rcases h with ⟨hlo, hhi⟩
    interval_cases n <;> norm_num [putnam_1997_b3_H, Finset.sum_Icc_succ_top]
  · rcases h with ⟨hlo, hhi⟩
    interval_cases n <;> norm_num [putnam_1997_b3_H, Finset.sum_Icc_succ_top]

private lemma putnam_1997_b3_zero_on_answer {t : ℕ}
    (ht : t ∈ putnam_1997_b3_ans)
    (hz : (5 : ℤ) ∣ (putnam_1997_b3_H t).num) :
    t = 4 ∨ t = 20 ∨ t = 24 := by
  unfold putnam_1997_b3_ans at ht
  rcases ht with h | h | h | h
  · rcases h with ⟨hlo, hhi⟩
    interval_cases t
    · exfalso; norm_num [putnam_1997_b3_H, Finset.sum_Icc_succ_top] at hz
    · exfalso; norm_num [putnam_1997_b3_H, Finset.sum_Icc_succ_top] at hz
    · exfalso; norm_num [putnam_1997_b3_H, Finset.sum_Icc_succ_top] at hz
    · norm_num
  · rcases h with ⟨hlo, hhi⟩
    interval_cases t
    · norm_num
    · exfalso; norm_num [putnam_1997_b3_H, Finset.sum_Icc_succ_top] at hz
    · exfalso; norm_num [putnam_1997_b3_H, Finset.sum_Icc_succ_top] at hz
    · exfalso; norm_num [putnam_1997_b3_H, Finset.sum_Icc_succ_top] at hz
    · norm_num
  · rcases h with ⟨hlo, hhi⟩
    interval_cases t
    · exfalso; norm_num [putnam_1997_b3_H, Finset.sum_Icc_succ_top] at hz
    · exfalso; norm_num [putnam_1997_b3_H, Finset.sum_Icc_succ_top] at hz
    · exfalso; norm_num [putnam_1997_b3_H, Finset.sum_Icc_succ_top] at hz
    · exfalso; norm_num [putnam_1997_b3_H, Finset.sum_Icc_succ_top] at hz
    · exfalso; norm_num [putnam_1997_b3_H, Finset.sum_Icc_succ_top] at hz
  · rcases h with ⟨hlo, hhi⟩
    interval_cases t
    · exfalso; norm_num [putnam_1997_b3_H, Finset.sum_Icc_succ_top] at hz
    · exfalso; norm_num [putnam_1997_b3_H, Finset.sum_Icc_succ_top] at hz
    · exfalso; norm_num [putnam_1997_b3_H, Finset.sum_Icc_succ_top] at hz
    · exfalso; norm_num [putnam_1997_b3_H, Finset.sum_Icc_succ_top] at hz
    · exfalso; norm_num [putnam_1997_b3_H, Finset.sum_Icc_succ_top] at hz

private lemma putnam_1997_b3_aux (n : ℕ) (hn : 0 < n) :
    n ∈ putnam_1997_b3_ans ↔ putnam_1997_b3_good (putnam_1997_b3_H n) := by
  revert hn
  exact Nat.strong_induction_on n (fun n ih hn => by
    constructor
    · intro hnAns
      rw [putnam_1997_b3_good_harmonic_iff_num]
      exact putnam_1997_b3_zero_floor_of_answer hnAns
    · intro hgood
      have hz : (5 : ℤ) ∣ (putnam_1997_b3_H (n / 5)).num :=
        (putnam_1997_b3_good_harmonic_iff_num n).mp hgood
      by_cases hzero : n / 5 = 0
      · unfold putnam_1997_b3_ans
        left
        omega
      · have htpos : 0 < n / 5 := Nat.pos_of_ne_zero hzero
        have hlt : n / 5 < n := Nat.div_lt_self hn (by norm_num : 1 < 5)
        have htgood : putnam_1997_b3_good (putnam_1997_b3_H (n / 5)) :=
          putnam_1997_b3_good_of_num_dvd_five hz
        have htans : n / 5 ∈ putnam_1997_b3_ans := (ih (n / 5) hlt htpos).mpr htgood
        have hcases := putnam_1997_b3_zero_on_answer htans hz
        unfold putnam_1997_b3_ans
        rcases hcases with h4 | h20 | h24
        · right; left; omega
        · right; right; left; omega
        · right; right; right; omega)

-- {n | (1 ≤ n ∧ n ≤ 4) ∨ (20 ≤ n ∧ n ≤ 24) ∨ (100 ≤ n ∧ n ≤ 104) ∨ (120 ≤ n ∧ n ≤ 124)}
/--
For each positive integer $n$, write the sum $\sum_{m=1}^n 1/m$ in the form $p_n/q_n$, where $p_n$ and $q_n$ are relatively prime positive integers.  Determine all $n$ such that 5 does not divide $q_n$.
-/
theorem putnam_1997_b3
(n : ℕ)
(hn : n > 0)
: n ∈ (({n | (1 ≤ n ∧ n ≤ 4) ∨ (20 ≤ n ∧ n ≤ 24) ∨ (100 ≤ n ∧ n ≤ 104) ∨ (120 ≤ n ∧ n ≤ 124)}) : Set ℕ ) ↔ ¬5 ∣ (∑ m ∈ Finset.Icc 1 n, 1/m : ℚ).den := by
  change n ∈ putnam_1997_b3_ans ↔ putnam_1997_b3_good (putnam_1997_b3_H n)
  exact putnam_1997_b3_aux n hn
