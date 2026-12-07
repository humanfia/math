import Mathlib

open Topology Filter Polynomial Set

private lemma dvd_2002_of_eq (a : ℤ) (n : ℕ)
    (h : a ^ (n + 1) - (a + 1) ^ n = 2001) : a ∣ 2002 := by
  have h0 : a ≡ 0 [ZMOD a] := by
    rw [Int.modEq_iff_dvd]
    use -1
    ring
  have h1 : a + 1 ≡ 1 [ZMOD a] := by
    rw [Int.modEq_iff_dvd]
    use -1
    ring
  have hp0 : a ^ (n + 1) ≡ 0 [ZMOD a] := by
    simpa [pow_succ] using h0.pow (n + 1)
  have hp1 : (a + 1) ^ n ≡ 1 [ZMOD a] := by
    simpa using h1.pow n
  have hc : a ^ (n + 1) - (a + 1) ^ n + 1 ≡ 0 [ZMOD a] := by
    simpa using (hp0.sub hp1).add (Int.ModEq.refl (n := a) 1)
  have hdvd := hc.dvd
  rw [h] at hdvd
  norm_num at hdvd
  exact hdvd

private lemma succ_dvd_of_eq (a : ℤ) (n : ℕ) (hn : n > 0)
    (h : a ^ (n + 1) - (a + 1) ^ n = 2001) :
    (a + 1) ∣ (-1 : ℤ) ^ (n + 1) - 2001 := by
  have ha : a ≡ -1 [ZMOD a + 1] := by
    rw [Int.modEq_iff_dvd]
    use -1
    ring
  have h0 : a + 1 ≡ 0 [ZMOD a + 1] := by
    rw [Int.modEq_iff_dvd]
    use -1
    ring
  have hpowa : a ^ (n + 1) ≡ (-1 : ℤ) ^ (n + 1) [ZMOD a + 1] := by
    exact ha.pow (n + 1)
  have hpow0 : (a + 1) ^ n ≡ 0 [ZMOD a + 1] := by
    rcases n with _ | k
    · omega
    · simpa [pow_succ] using h0.pow (k + 1)
  have hc : a ^ (n + 1) - (a + 1) ^ n ≡ (-1 : ℤ) ^ (n + 1) - 0 [ZMOD a + 1] := by
    exact hpowa.sub hpow0
  rw [h] at hc
  simpa using hc.dvd

private lemma one_add_pow_mod_sq (a : ℤ) :
    ∀ n : ℕ, (1 + a) ^ n ≡ 1 + (n : ℤ) * a [ZMOD a ^ 2] := by
  intro n
  induction n with
  | zero =>
      simp
  | succ k ih =>
      have hmul : (1 + a) ^ k * (1 + a) ≡ (1 + (k : ℤ) * a) * (1 + a) [ZMOD a ^ 2] := by
        exact ih.mul (Int.ModEq.refl (n := a ^ 2) (1 + a))
      have hstep : (1 + (k : ℤ) * a) * (1 + a) ≡ 1 + ((k + 1 : ℕ) : ℤ) * a [ZMOD a ^ 2] := by
        rw [Int.modEq_iff_dvd]
        use -(k : ℤ)
        push_cast
        ring_nf
      have hmul' : (1 + a) ^ (k + 1) ≡ (1 + (k : ℤ) * a) * (1 + a) [ZMOD a ^ 2] := by
        simpa [pow_succ] using hmul
      exact hmul'.trans hstep

private lemma sq_dvd_of_eq (a : ℤ) (n : ℕ) (hn : n > 0)
    (h : a ^ (n + 1) - (a + 1) ^ n = 2001) :
    a ^ 2 ∣ 2002 + (n : ℤ) * a := by
  have hpowa : a ^ (n + 1) ≡ 0 [ZMOD a ^ 2] := by
    rcases n with _ | k
    · omega
    · rw [Int.modEq_iff_dvd]
      use -(a ^ k)
      ring
  have hpow1 : (a + 1) ^ n ≡ 1 + (n : ℤ) * a [ZMOD a ^ 2] := by
    simpa [add_comm] using one_add_pow_mod_sq a n
  have hc : a ^ (n + 1) - (a + 1) ^ n ≡ 0 - (1 + (n : ℤ) * a) [ZMOD a ^ 2] := by
    exact hpowa.sub hpow1
  rw [h] at hc
  have hdvd := hc.dvd
  have hneg : a ^ 2 ∣ -(2002 + (n : ℤ) * a) := by
    simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using hdvd
  exact dvd_neg.mp hneg

private lemma pow_dominate_from {a b n0 n : ℕ} (hab : a ≤ b) (hbpos : 0 < b)
    (hbase : a ^ (n0 + 1) < b ^ n0) (hn : n0 ≤ n) :
    a ^ (n + 1) < b ^ n := by
  refine Nat.le_induction hbase ?_ n hn
  intro m _hm0 hm
  calc
    a ^ (m + 1 + 1) = a * a ^ (m + 1) := by
      rw [pow_succ]
      ring
    _ ≤ b * a ^ (m + 1) := Nat.mul_le_mul_right _ hab
    _ < b * b ^ m := (Nat.mul_lt_mul_left hbpos).2 hm
    _ = b ^ (m + 1) := by
      rw [pow_succ]
      ring

private lemma seven_pow_lt_eight_pow (n : ℕ) (hn : 15 ≤ n) :
    (7 : ℕ) ^ (n + 1) < 8 ^ n := by
  exact pow_dominate_from (a := 7) (b := 8) (n0 := 15) (n := n) (by norm_num)
    (by norm_num) (by norm_num) hn

private lemma thirteen_pow_lt_fourteen_pow (n : ℕ) (hn : 35 ≤ n) :
    (13 : ℕ) ^ (n + 1) < 14 ^ n := by
  exact pow_dominate_from (a := 13) (b := 14) (n0 := 35) (n := n) (by norm_num)
    (by norm_num) (by norm_num) hn

private lemma thirteen_pow_mod_196_of_even (n : ℕ) (he : Even n) :
    (13 : ℤ) ^ (n + 1) ≡ -1 + ((n + 1 : ℕ) : ℤ) * 14 [ZMOD 196] := by
  have hbase := one_add_pow_mod_sq (-14 : ℤ) (n + 1)
  have hmul : (-1 : ℤ) * (1 + (-14 : ℤ)) ^ (n + 1) ≡
      (-1 : ℤ) * (1 + ((n + 1 : ℕ) : ℤ) * (-14 : ℤ)) [ZMOD (-14 : ℤ) ^ 2] := by
    exact (Int.ModEq.refl (n := (-14 : ℤ) ^ 2) (-1)).mul hbase
  have hodd : Odd (n + 1) := Even.add_one he
  have hright : (-1 : ℤ) * (1 + ((n + 1 : ℕ) : ℤ) * (-14 : ℤ)) =
      -1 + ((n + 1 : ℕ) : ℤ) * 14 := by
    ring
  rw [show (1 + (-14 : ℤ)) = -13 by norm_num] at hmul
  rw [Odd.neg_pow hodd (13 : ℤ)] at hmul
  rw [hright] at hmul
  simpa [add_comm] using hmul

private lemma neg_one_pow_succ_of_even {n : ℕ} (he : Even n) :
    (-1 : ℤ) ^ (n + 1) = -1 :=
  Odd.neg_one_pow (Even.add_one he)

private lemma neg_one_pow_succ_of_odd {n : ℕ} (ho : Odd n) :
    (-1 : ℤ) ^ (n + 1) = 1 :=
  Even.neg_one_pow (Odd.add_one ho)

private lemma a_candidate (a : ℤ) (n : ℕ) (ha : a > 0) (hn : n > 0)
    (h : a ^ (n + 1) - (a + 1) ^ n = 2001) :
    a = 1 ∨ a = 7 ∨ a = 13 := by
  have hadiv : a.natAbs ∣ 2002 := by
    exact (Int.natAbs_dvd_natAbs).2 (dvd_2002_of_eq a n h)
  have hmem : a.natAbs ∈ Nat.divisors 2002 := by
    exact Nat.mem_divisors.mpr ⟨hadiv, by norm_num⟩
  rw [show Nat.divisors 2002 = {1, 2, 7, 11, 13, 14, 22, 26, 77, 91, 143, 154, 182, 286, 1001, 2002} by native_decide] at hmem
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  have hcast : (a.natAbs : ℤ) = a := Int.natAbs_of_nonneg (by omega)
  have hacases :
      a = 1 ∨ a = 2 ∨ a = 7 ∨ a = 11 ∨ a = 13 ∨ a = 14 ∨ a = 22 ∨
        a = 26 ∨ a = 77 ∨ a = 91 ∨ a = 143 ∨ a = 154 ∨ a = 182 ∨
          a = 286 ∨ a = 1001 ∨ a = 2002 := by
    omega
  have hsucc := succ_dvd_of_eq a n hn h
  rcases hacases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  ·
    rcases Nat.even_or_odd n with he | ho
    · rw [neg_one_pow_succ_of_even he] at hsucc
      norm_num at hsucc
    · rw [neg_one_pow_succ_of_odd ho] at hsucc
      norm_num at hsucc
  · exact Or.inr (Or.inl rfl)
  ·
    rcases Nat.even_or_odd n with he | ho
    · rw [neg_one_pow_succ_of_even he] at hsucc
      norm_num at hsucc
    · rw [neg_one_pow_succ_of_odd ho] at hsucc
      norm_num at hsucc
  · exact Or.inr (Or.inr rfl)
  all_goals
    rcases Nat.even_or_odd n with he | ho
    · rw [neg_one_pow_succ_of_even he] at hsucc
      norm_num at hsucc
    · rw [neg_one_pow_succ_of_odd ho] at hsucc
      norm_num at hsucc

private lemma odd_of_seven_eq (n : ℕ) (hn : n > 0)
    (h : (7 : ℤ) ^ (n + 1) - (7 + 1 : ℤ) ^ n = 2001) : Odd n := by
  have hsucc := succ_dvd_of_eq (7 : ℤ) n hn h
  rcases Nat.even_or_odd n with he | ho
  · rw [neg_one_pow_succ_of_even he] at hsucc
    norm_num at hsucc
  · exact ho

private lemma even_of_thirteen_eq (n : ℕ) (hn : n > 0)
    (h : (13 : ℤ) ^ (n + 1) - (13 + 1 : ℤ) ^ n = 2001) : Even n := by
  have hsucc := succ_dvd_of_eq (13 : ℤ) n hn h
  rcases Nat.even_or_odd n with he | ho
  · exact he
  · rw [neg_one_pow_succ_of_odd ho] at hsucc
    norm_num at hsucc

private lemma seven_dvd_n_sub_one (n : ℕ) (hn : n > 0)
    (h : (7 : ℤ) ^ (n + 1) - (7 + 1 : ℤ) ^ n = 2001) :
    (7 : ℤ) ∣ (n : ℤ) - 1 := by
  have hsq := sq_dvd_of_eq (7 : ℤ) n hn h
  rcases hsq with ⟨k, hk⟩
  use k - 41
  norm_num at hk ⊢
  omega

private lemma thirteen_dvd_n_sub_two (n : ℕ) (hn : n > 0)
    (h : (13 : ℤ) ^ (n + 1) - (13 + 1 : ℤ) ^ n = 2001) :
    (13 : ℤ) ∣ (n : ℤ) - 2 := by
  have hsq := sq_dvd_of_eq (13 : ℤ) n hn h
  rcases hsq with ⟨k, hk⟩
  use k - 12
  norm_num at hk ⊢
  omega

private lemma two_le_of_pos_even {n : ℕ} (hn : n > 0) (he : Even n) : 2 ≤ n := by
  rcases he with ⟨k, rfl⟩
  cases k with
  | zero => omega
  | succ k => omega

private lemma fourteen_dvd_n_sub_two_of_thirteen (n : ℕ) (hn : n > 0) (he : Even n)
    (h : (13 : ℤ) ^ (n + 1) - (13 + 1 : ℤ) ^ n = 2001) :
    (14 : ℤ) ∣ (n : ℤ) - 2 := by
  have hn2 : 2 ≤ n := two_le_of_pos_even hn he
  have hzero : (14 : ℤ) ^ n ≡ 0 [ZMOD 196] := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn2
    rw [Int.modEq_iff_dvd]
    use -((14 : ℤ) ^ k)
    norm_num
    ring
  have hmod := (thirteen_pow_mod_196_of_even n he).sub hzero
  have h' : (13 : ℤ) ^ (n + 1) - 14 ^ n = 2001 := by
    simpa using h
  rw [h'] at hmod
  have hdvd := hmod.dvd
  rcases hdvd with ⟨k, hk⟩
  use k + 10
  norm_num at hk ⊢
  omega

private lemma no_seven_solution (n : ℕ) (hn : n > 0)
    (h : (7 : ℤ) ^ (n + 1) - (7 + 1 : ℤ) ^ n = 2001) : False := by
  have hodd := odd_of_seven_eq n hn h
  have hmod := seven_dvd_n_sub_one n hn h
  have hn_cases : n = 1 ∨ 15 ≤ n := by
    by_cases hn1 : n = 1
    · exact Or.inl hn1
    · right
      rcases hodd with ⟨r, hr⟩
      rcases hmod with ⟨s, hs⟩
      omega
  rcases hn_cases with rfl | hn15
  · norm_num at h
  · have hlt_nat := seven_pow_lt_eight_pow n hn15
    have hlt_int : (7 : ℤ) ^ (n + 1) < (8 : ℤ) ^ n := by
      exact_mod_cast hlt_nat
    have h' : (7 : ℤ) ^ (n + 1) - 8 ^ n = 2001 := by
      simpa using h
    nlinarith

private lemma n_eq_two_of_thirteen_solution (n : ℕ) (hn : n > 0)
    (h : (13 : ℤ) ^ (n + 1) - (13 + 1 : ℤ) ^ n = 2001) : n = 2 := by
  have he := even_of_thirteen_eq n hn h
  have hn2 : 2 ≤ n := two_le_of_pos_even hn he
  have hmod13 := thirteen_dvd_n_sub_two n hn h
  have hmod14 := fourteen_dvd_n_sub_two_of_thirteen n hn he h
  by_cases hn_eq : n = 2
  · exact hn_eq
  · have hn184 : 184 ≤ n := by
      rcases hmod13 with ⟨u, hu⟩
      rcases hmod14 with ⟨v, hv⟩
      omega
    have hlt_nat := thirteen_pow_lt_fourteen_pow n (by omega)
    have hlt_int : (13 : ℤ) ^ (n + 1) < (14 : ℤ) ^ n := by
      exact_mod_cast hlt_nat
    have h' : (13 : ℤ) ^ (n + 1) - 14 ^ n = 2001 := by
      simpa using h
    nlinarith

/--
Prove that there are unique positive integers $a$, $n$ such that $a^{n+1}-(a+1)^n=2001$.
-/
theorem putnam_2001_a5
: ∃! an : ℤ × ℕ, let (a, n) := an; a > 0 ∧ n > 0 ∧ a^(n+1) - (a+1)^n = 2001 :=
by
  refine ⟨(13, 2), ?_, ?_⟩
  · norm_num
  · intro an han
    rcases an with ⟨a, n⟩
    dsimp at han ⊢
    rcases han with ⟨ha, hn, h⟩
    have hcases := a_candidate a n ha hn h
    rcases hcases with rfl | rfl | rfl
    · norm_num at h
      have hpos : (0 : ℤ) < 2 ^ n := pow_pos (by norm_num) n
      omega
    · exact (no_seven_solution n hn h).elim
    · have hn2 := n_eq_two_of_thirteen_solution n hn h
      subst n
      rfl
