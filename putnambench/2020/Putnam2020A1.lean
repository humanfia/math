import Mathlib

set_option maxRecDepth 10000

private def putnam_2020_a1_ones (m : ℕ) : ℕ :=
  ∑ i ∈ Finset.range m, 10 ^ i

private def putnam_2020_a1_num (m l : ℕ) : ℕ :=
  10 ^ l * putnam_2020_a1_ones m

private lemma putnam_2020_a1_sum_eq_num (m l : ℕ) :
    (∑ i ∈ Finset.range m, 10 ^ (i + l)) = putnam_2020_a1_num m l := by
  unfold putnam_2020_a1_num putnam_2020_a1_ones
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _hi
  rw [← pow_add, Nat.add_comm]

private lemma putnam_2020_a1_ones_succ (m : ℕ) :
    putnam_2020_a1_ones (m + 1) = putnam_2020_a1_ones m + 10 ^ m := by
  unfold putnam_2020_a1_ones
  rw [Finset.sum_range_succ]

private lemma putnam_2020_a1_ones_upper (m : ℕ) :
    putnam_2020_a1_ones m < 10 ^ m := by
  induction m with
  | zero => simp [putnam_2020_a1_ones]
  | succ m ih =>
      rw [putnam_2020_a1_ones_succ]
      calc
        putnam_2020_a1_ones m + 10 ^ m < 10 ^ m + 10 ^ m :=
          Nat.add_lt_add_right ih _
        _ ≤ 10 * 10 ^ m := by
          nlinarith [show (0 : ℕ) ≤ 10 ^ m by exact Nat.zero_le _]
        _ = 10 ^ (m + 1) := by simp [pow_succ']

private lemma putnam_2020_a1_ones_lower {m : ℕ} (hm : 0 < m) :
    10 ^ (m - 1) ≤ putnam_2020_a1_ones m := by
  unfold putnam_2020_a1_ones
  have hmem : m - 1 ∈ Finset.range m := by
    simpa using Nat.sub_one_lt (Nat.ne_of_gt hm)
  have hle := Finset.single_le_sum (s := Finset.range m)
    (f := fun i => 10 ^ i) (by intro i hi; exact Nat.zero_le _) hmem
  simpa using hle

private lemma putnam_2020_a1_num_log {m l : ℕ} (hm : 0 < m) :
    Nat.log 10 (putnam_2020_a1_num m l) = m + l - 1 := by
  have hlower_ones := putnam_2020_a1_ones_lower hm
  have hupper_ones := putnam_2020_a1_ones_upper m
  have hpowpos : 0 < 10 ^ l := pow_pos (by norm_num) l
  have hlower : 10 ^ (m + l - 1) ≤ putnam_2020_a1_num m l := by
    unfold putnam_2020_a1_num
    rw [show m + l - 1 = l + (m - 1) by omega, pow_add]
    exact Nat.mul_le_mul_left (10 ^ l) hlower_ones
  have hupper : putnam_2020_a1_num m l < 10 ^ ((m + l - 1) + 1) := by
    have hmul : putnam_2020_a1_num m l < 10 ^ l * 10 ^ m := by
      unfold putnam_2020_a1_num
      exact Nat.mul_lt_mul_of_pos_left hupper_ones hpowpos
    calc
      putnam_2020_a1_num m l < 10 ^ l * 10 ^ m := hmul
      _ = 10 ^ (l + m) := by rw [pow_add]
      _ = 10 ^ ((m + l - 1) + 1) := by congr 1; omega
  have hposnum : 0 < putnam_2020_a1_num m l :=
    lt_of_lt_of_le (pow_pos (by norm_num) (m + l - 1)) hlower
  exact (Nat.log_eq_iff (b := 10) (m := m + l - 1)
    (n := putnam_2020_a1_num m l)
    (Or.inr ⟨by norm_num, ne_of_gt hposnum⟩)).mpr ⟨hlower, hupper⟩

private lemma putnam_2020_a1_ones_zmod_of_ten_eq_zero {n m : ℕ}
    (hm : 0 < m) (h10 : ((10 : ℕ) : ZMod n) = 0) :
    ((putnam_2020_a1_ones m : ℕ) : ZMod n) = 1 := by
  unfold putnam_2020_a1_ones
  rw [Nat.cast_sum]
  rw [Finset.sum_eq_single (a := 0)]
  · simp
  · intro i _hi hne
    cases i with
    | zero => exact (hne rfl).elim
    | succ j =>
        rw [Nat.cast_pow, h10]
        simp
  · intro hnot
    exact (hnot (by simpa using hm)).elim

private lemma putnam_2020_a1_not_two_dvd_ones {m : ℕ} (hm : 0 < m) :
    ¬ 2 ∣ putnam_2020_a1_ones m := by
  intro h
  have hcast0 : ((putnam_2020_a1_ones m : ℕ) : ZMod 2) = 0 := by
    change ((putnam_2020_a1_ones m : ℕ) : ZMod 2) = ((0 : ℕ) : ZMod 2)
    rw [ZMod.natCast_eq_natCast_iff']
    exact Nat.mod_eq_zero_of_dvd h
  have hcast1 :=
    putnam_2020_a1_ones_zmod_of_ten_eq_zero (n := 2) hm (by decide)
  exact (show (0 : ZMod 2) ≠ 1 by decide) (hcast0.symm.trans hcast1)

private lemma putnam_2020_a1_not_ten_dvd_ones {m : ℕ} (hm : 0 < m) :
    ¬ 10 ∣ putnam_2020_a1_ones m := by
  intro h
  have hcast0 : ((putnam_2020_a1_ones m : ℕ) : ZMod 10) = 0 := by
    change ((putnam_2020_a1_ones m : ℕ) : ZMod 10) = ((0 : ℕ) : ZMod 10)
    rw [ZMod.natCast_eq_natCast_iff']
    exact Nat.mod_eq_zero_of_dvd h
  have hcast1 :=
    putnam_2020_a1_ones_zmod_of_ten_eq_zero (n := 10) hm (ZMod.natCast_self 10)
  exact (show (0 : ZMod 10) ≠ 1 by decide) (hcast0.symm.trans hcast1)

private lemma putnam_2020_a1_not_pow10_succ_dvd_num {m l : ℕ} (hm : 0 < m) :
    ¬ 10 ^ (l + 1) ∣ putnam_2020_a1_num m l := by
  intro h
  have h' : 10 ^ l * 10 ∣ 10 ^ l * putnam_2020_a1_ones m := by
    simpa [putnam_2020_a1_num, pow_succ] using h
  have h10 : 10 ∣ putnam_2020_a1_ones m :=
    (Nat.mul_dvd_mul_iff_left (pow_pos (by norm_num) l)).mp h'
  exact putnam_2020_a1_not_ten_dvd_ones hm h10

private lemma putnam_2020_a1_pow10_succ_dvd_num_of_lt {m l j : ℕ} (hlj : l < j) :
    10 ^ (l + 1) ∣ putnam_2020_a1_num m j := by
  unfold putnam_2020_a1_num
  exact dvd_mul_of_dvd_left (pow_dvd_pow 10 (Nat.succ_le_of_lt hlj))
    (putnam_2020_a1_ones m)

private lemma putnam_2020_a1_num_injective {m n l j : ℕ} (hm : 0 < m) (hn : 0 < n)
    (h : putnam_2020_a1_num m l = putnam_2020_a1_num n j) : m = n ∧ l = j := by
  have hnotlt_lj : ¬ l < j := by
    intro hlt
    have hdvd : 10 ^ (l + 1) ∣ putnam_2020_a1_num m l := by
      rw [h]
      exact putnam_2020_a1_pow10_succ_dvd_num_of_lt (m := n) hlt
    exact putnam_2020_a1_not_pow10_succ_dvd_num hm hdvd
  have hnotlt_jl : ¬ j < l := by
    intro hlt
    have hdvd : 10 ^ (j + 1) ∣ putnam_2020_a1_num n j := by
      rw [← h]
      exact putnam_2020_a1_pow10_succ_dvd_num_of_lt (m := m) hlt
    exact putnam_2020_a1_not_pow10_succ_dvd_num hn hdvd
  have hlj : l = j := by omega
  have hlogeq : m + l - 1 = n + j - 1 := by
    rw [← putnam_2020_a1_num_log hm, h, putnam_2020_a1_num_log hn]
  have hmn : m = n := by omega
  exact ⟨hmn, hlj⟩

private lemma putnam_2020_a1_twenty_dvd_num_iff {m l : ℕ} (hm : 0 < m) :
    20 ∣ putnam_2020_a1_num m l ↔ 2 ≤ l := by
  constructor
  · intro h20
    by_contra hnot
    have hlt : l < 2 := by omega
    interval_cases l
    · have h2 : 2 ∣ putnam_2020_a1_ones m :=
        dvd_trans (by norm_num : 2 ∣ 20) (by simpa [putnam_2020_a1_num] using h20)
      exact putnam_2020_a1_not_two_dvd_ones hm h2
    · have hdiv : 10 * 2 ∣ 10 * putnam_2020_a1_ones m := by
        simpa [putnam_2020_a1_num, pow_one, Nat.mul_comm, Nat.mul_left_comm,
          Nat.mul_assoc] using h20
      have h2 : 2 ∣ putnam_2020_a1_ones m :=
        (Nat.mul_dvd_mul_iff_left (by norm_num : 0 < 10)).mp hdiv
      exact putnam_2020_a1_not_two_dvd_ones hm h2
  · intro hl
    unfold putnam_2020_a1_num
    have h20pow : 20 ∣ 10 ^ l := by
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hl
      rw [pow_add]
      exact dvd_mul_of_dvd_left (by norm_num : 20 ∣ 10 ^ 2) (10 ^ d)
    exact dvd_mul_of_dvd_left h20pow (putnam_2020_a1_ones m)

private lemma putnam_2020_a1_zmod101_pow4 : (10 : ZMod 101) ^ 4 = 1 := by
  decide

private lemma putnam_2020_a1_zmod101_pow1_ne_one : (10 : ZMod 101) ^ 1 ≠ 1 := by
  decide

private lemma putnam_2020_a1_zmod101_pow2_ne_one : (10 : ZMod 101) ^ 2 ≠ 1 := by
  decide

private lemma putnam_2020_a1_zmod101_pow3_ne_one : (10 : ZMod 101) ^ 3 ≠ 1 := by
  decide

private lemma putnam_2020_a1_zmod101_ten_sub_one_ne : ((10 : ZMod 101) - 1) ≠ 0 := by
  decide

private lemma putnam_2020_a1_ones_cast_zmod101 (m : ℕ) :
    ((putnam_2020_a1_ones m : ℕ) : ZMod 101) =
      ∑ i ∈ Finset.range m, (10 : ZMod 101) ^ i := by
  unfold putnam_2020_a1_ones
  norm_cast

private lemma putnam_2020_a1_zmod101_sum_zero_iff_four_dvd (m : ℕ) :
    (∑ i ∈ Finset.range m, (10 : ZMod 101) ^ i) = 0 ↔ 4 ∣ m := by
  constructor
  · intro hsum
    have hgeom := geom_sum_mul (x := (10 : ZMod 101)) m
    have hpow : (10 : ZMod 101) ^ m = 1 := by
      have hprod : (10 : ZMod 101) ^ m - 1 = 0 := by
        simpa [hsum] using hgeom.symm
      exact sub_eq_zero.mp hprod
    have hmodpow : (10 : ZMod 101) ^ (m % 4) = 1 := by
      simpa [hpow] using
        (pow_eq_pow_mod (a := (10 : ZMod 101)) (n := 4) m
          putnam_2020_a1_zmod101_pow4).symm
    have hcases : m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3 := by
      omega
    rcases hcases with h0 | h1 | h2 | h3
    · exact ⟨m / 4, by omega⟩
    · exact (putnam_2020_a1_zmod101_pow1_ne_one (by simpa [h1] using hmodpow)).elim
    · exact (putnam_2020_a1_zmod101_pow2_ne_one (by simpa [h2] using hmodpow)).elim
    · exact (putnam_2020_a1_zmod101_pow3_ne_one (by simpa [h3] using hmodpow)).elim
  · rintro ⟨q, rfl⟩
    have hpow : (10 : ZMod 101) ^ (4 * q) = 1 := by
      rw [pow_mul, putnam_2020_a1_zmod101_pow4, one_pow]
    have hgeom := geom_sum_mul (x := (10 : ZMod 101)) (4 * q)
    have hprod :
        (∑ i ∈ Finset.range (4 * q), (10 : ZMod 101) ^ i) *
            ((10 : ZMod 101) - 1) = 0 := by
      simpa [hpow] using hgeom
    haveI : Fact (Nat.Prime 101) := ⟨by norm_num⟩
    exact (mul_eq_zero.mp hprod).resolve_right putnam_2020_a1_zmod101_ten_sub_one_ne

private lemma putnam_2020_a1_ones_dvd_101_iff_four_dvd (m : ℕ) :
    101 ∣ putnam_2020_a1_ones m ↔ 4 ∣ m := by
  constructor
  · intro h
    apply (putnam_2020_a1_zmod101_sum_zero_iff_four_dvd m).mp
    have hcast : ((putnam_2020_a1_ones m : ℕ) : ZMod 101) = 0 := by
      change ((putnam_2020_a1_ones m : ℕ) : ZMod 101) = ((0 : ℕ) : ZMod 101)
      rw [ZMod.natCast_eq_natCast_iff']
      exact Nat.mod_eq_zero_of_dvd h
    simpa [putnam_2020_a1_ones_cast_zmod101] using hcast
  · intro h4
    have hcast : ((putnam_2020_a1_ones m : ℕ) : ZMod 101) = 0 := by
      rw [putnam_2020_a1_ones_cast_zmod101]
      exact (putnam_2020_a1_zmod101_sum_zero_iff_four_dvd m).mpr h4
    change ((putnam_2020_a1_ones m : ℕ) : ZMod 101) = ((0 : ℕ) : ZMod 101)
      at hcast
    rw [ZMod.natCast_eq_natCast_iff'] at hcast
    exact Nat.dvd_of_mod_eq_zero hcast

private lemma putnam_2020_a1_dvd101_num_iff_four_dvd (m l : ℕ) :
    101 ∣ putnam_2020_a1_num m l ↔ 4 ∣ m := by
  constructor
  · intro h
    apply (putnam_2020_a1_ones_dvd_101_iff_four_dvd m).mp
    have hcop : (101 : ℕ).Coprime (10 ^ l) :=
      Nat.Coprime.pow_right l (by norm_num : (101 : ℕ).Coprime 10)
    exact hcop.dvd_of_dvd_mul_left (by simpa [putnam_2020_a1_num] using h)
  · intro h4
    have h101ones : 101 ∣ putnam_2020_a1_ones m :=
      (putnam_2020_a1_ones_dvd_101_iff_four_dvd m).mpr h4
    unfold putnam_2020_a1_num
    exact dvd_mul_of_dvd_right h101ones (10 ^ l)

private lemma putnam_2020_a1_dvd2020_num_iff {m l : ℕ} (hm : 0 < m) :
    2020 ∣ putnam_2020_a1_num m l ↔ 2 ≤ l ∧ 4 ∣ m := by
  constructor
  · intro h
    have h20 : 20 ∣ putnam_2020_a1_num m l :=
      dvd_trans (by norm_num : 20 ∣ 2020) h
    have h101 : 101 ∣ putnam_2020_a1_num m l :=
      dvd_trans (by norm_num : 101 ∣ 2020) h
    exact ⟨(putnam_2020_a1_twenty_dvd_num_iff hm).mp h20,
      (putnam_2020_a1_dvd101_num_iff_four_dvd m l).mp h101⟩
  · rintro ⟨hl, h4⟩
    have h20 : 20 ∣ putnam_2020_a1_num m l :=
      (putnam_2020_a1_twenty_dvd_num_iff hm).mpr hl
    have h101 : 101 ∣ putnam_2020_a1_num m l :=
      (putnam_2020_a1_dvd101_num_iff_four_dvd m l).mpr h4
    have h201 : 20 * 101 ∣ putnam_2020_a1_num m l :=
      Nat.Coprime.mul_dvd_of_dvd_of_dvd
        (by norm_num : (20 : ℕ).Coprime 101) h20 h101
    simpa using h201

private def putnam_2020_a1_goodPairs : Finset (ℕ × ℕ) :=
  ((Finset.Icc 1 504).product (Finset.Icc 2 2016)).filter
    fun p => 4 * p.1 + p.2 ≤ 2020

private lemma putnam_2020_a1_mem_goodPairs (p : ℕ × ℕ) :
    p ∈ putnam_2020_a1_goodPairs ↔
      1 ≤ p.1 ∧ p.1 ≤ 504 ∧ 2 ≤ p.2 ∧ 4 * p.1 + p.2 ≤ 2020 := by
  simp [putnam_2020_a1_goodPairs, Finset.mem_product, Finset.mem_Icc]
  constructor <;> omega

private lemma putnam_2020_a1_goodPairs_card :
    putnam_2020_a1_goodPairs.card = 508536 := by
  native_decide

abbrev putnam_2020_a1_solution : ℕ := 508536
-- 508536
/--
Find the number of positive integers $N$ satisfying: (i) $N$ is divisible by $2020$, (ii) $N$ has at most $2020$ decimal digits, (iii) The decimal digits of $N$ are a string of consecutive ones followed by a string of consecutive zeros.
-/
theorem putnam_2020_a1
: Set.ncard {x : ℕ | (2020 ∣ x) ∧ (Nat.log 10 x) + 1 ≤ 2020 ∧ (∃ k l, k ≥ l ∧ x = ∑ i ∈ Finset.range (k-l+1), 10 ^ (i+l))} = putnam_2020_a1_solution := by
  let S : Set ℕ :=
    {x : ℕ | (2020 ∣ x) ∧ (Nat.log 10 x) + 1 ≤ 2020 ∧
      (∃ k l, k ≥ l ∧ x = ∑ i ∈ Finset.range (k - l + 1), 10 ^ (i + l))}
  let G : Set (ℕ × ℕ) := {p | p ∈ putnam_2020_a1_goodPairs}
  change S.ncard = putnam_2020_a1_solution
  have hcongr : G.ncard = S.ncard := by
    refine Set.ncard_congr
      (s := G) (t := S)
      (fun p (_hp : p ∈ G) => putnam_2020_a1_num (4 * p.1) p.2) ?map ?inj ?surj
    · intro p hp
      change p ∈ putnam_2020_a1_goodPairs at hp
      have hp' := (putnam_2020_a1_mem_goodPairs p).mp hp
      rcases hp' with ⟨hrpos, _hrle, hlpos, hbound⟩
      have hm : 0 < 4 * p.1 := by omega
      have hdiv : 2020 ∣ putnam_2020_a1_num (4 * p.1) p.2 := by
        exact (putnam_2020_a1_dvd2020_num_iff hm).mpr
          ⟨hlpos, ⟨p.1, by ring⟩⟩
      have hdigits :
          Nat.log 10 (putnam_2020_a1_num (4 * p.1) p.2) + 1 ≤ 2020 := by
        rw [putnam_2020_a1_num_log hm]
        omega
      refine ⟨hdiv, hdigits, ?_⟩
      refine ⟨4 * p.1 + p.2 - 1, p.2, by omega, ?_⟩
      rw [show (4 * p.1 + p.2 - 1) - p.2 + 1 = 4 * p.1 by omega]
      exact (putnam_2020_a1_sum_eq_num (4 * p.1) p.2).symm
    · intro p q hp hq heq
      change p ∈ putnam_2020_a1_goodPairs at hp
      change q ∈ putnam_2020_a1_goodPairs at hq
      have hp' := (putnam_2020_a1_mem_goodPairs p).mp hp
      have hq' := (putnam_2020_a1_mem_goodPairs q).mp hq
      have hmp : 0 < 4 * p.1 := by omega
      have hmq : 0 < 4 * q.1 := by omega
      rcases putnam_2020_a1_num_injective hmp hmq heq with ⟨hm, hl⟩
      cases p
      cases q
      simp at hp' hq' hm hl ⊢
      omega
    · intro x hx
      rcases hx with ⟨hdiv, hdigits, k, l, hkl, hxsum⟩
      let m : ℕ := k - l + 1
      have hm : 0 < m := by
        dsimp [m]
        omega
      have hxnum : x = putnam_2020_a1_num m l := by
        dsimp [m]
        simpa [putnam_2020_a1_sum_eq_num] using hxsum
      have hdivnum : 2020 ∣ putnam_2020_a1_num m l := by
        rw [← hxnum]
        exact hdiv
      have hconds := (putnam_2020_a1_dvd2020_num_iff hm).mp hdivnum
      rcases hconds with ⟨hl2, hm4⟩
      rcases hm4 with ⟨r, hr⟩
      have hlogx : Nat.log 10 x = k := by
        rw [hxnum, putnam_2020_a1_num_log hm]
        dsimp [m]
        omega
      have hkbound : k + 1 ≤ 2020 := by
        omega
      have hm_add_l : m + l = k + 1 := by
        dsimp [m]
        omega
      have hrpos : 1 ≤ r := by
        omega
      have hpairbound : 4 * r + l ≤ 2020 := by
        omega
      have hrle : r ≤ 504 := by
        omega
      have hp : (r, l) ∈ putnam_2020_a1_goodPairs := by
        rw [putnam_2020_a1_mem_goodPairs]
        exact ⟨hrpos, hrle, hl2, hpairbound⟩
      refine ⟨(r, l), ?_, ?_⟩
      · change (r, l) ∈ putnam_2020_a1_goodPairs
        assumption
      ·
        calc
          putnam_2020_a1_num (4 * (r, l).1) (r, l).2
              = putnam_2020_a1_num m l := by
                dsimp
                rw [← hr]
          _ = x := hxnum.symm
  have hgood : G.ncard = 508536 := by
    have hG : G = (↑putnam_2020_a1_goodPairs : Set (ℕ × ℕ)) := by
      rfl
    rw [hG, Set.ncard_coe_finset, putnam_2020_a1_goodPairs_card]
  rw [← hcongr, hgood]
