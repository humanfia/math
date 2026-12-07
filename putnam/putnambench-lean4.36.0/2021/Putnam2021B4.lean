import Mathlib

open Filter Topology

private lemma putnam_2021_b4_set_prod_eq_finset (n : ℕ) (f : ℕ → ℕ) :
    (∏ k : Set.Icc 1 (n - 1), f k.1) = ∏ k ∈ Finset.Icc 1 (n - 1), f k := by
  symm
  exact Finset.prod_subtype (Finset.Icc 1 (n - 1))
    (by intro x; simp [Finset.mem_Icc, Set.mem_Icc]) f

private lemma putnam_2021_b4_zmod_set_prod_eq_Ico (n : ℕ) (hnpos : 0 < n) :
    (((∏ k : Set.Icc 1 (n - 1), k.1 ^ k.1) : ℕ) : ZMod n) =
      ∏ k ∈ Finset.Ico 1 n, ((k : ℕ) : ZMod n) ^ k := by
  have hnat := putnam_2021_b4_set_prod_eq_finset n (fun k : ℕ => k ^ k)
  change (((∏ k : Set.Icc 1 (n - 1), (fun k : ℕ => k ^ k) k.1) : ℕ) : ZMod n) = _
  rw [hnat]
  rw [Finset.prod_natCast]
  rw [← Finset.Ico_add_one_right_eq_Icc 1 (n - 1)]
  have htop : n - 1 + 1 = n := Nat.sub_add_cancel (Nat.succ_le_of_lt hnpos)
  rw [htop]
  simp [Nat.cast_pow]

private lemma putnam_2021_b4_reindex_Ico (p : ℕ) (hp2 : 2 ≤ p) :
    (∏ k ∈ Finset.Ico 1 p, ((k : ℕ) : ZMod p) ^ k) =
      ∏ k ∈ Finset.Ico 1 p, (((p - k : ℕ) : ZMod p) ^ (p - k)) := by
  classical
  refine Finset.prod_bij (fun a _ => p - a) ?_ ?_ ?_ ?_
  · intro a ha
    rw [Finset.mem_Ico] at ha ⊢
    exact ⟨Nat.succ_le_of_lt (Nat.sub_pos_of_lt ha.2),
      Nat.sub_lt (by omega : 0 < p) ha.1⟩
  · intro a ha b hb hab
    rw [Finset.mem_Ico] at ha hb
    have hap : a ≤ p := le_of_lt ha.2
    have hbp : b ≤ p := le_of_lt hb.2
    have h := congrArg (fun t => p - t) hab
    rwa [Nat.sub_sub_self hap, Nat.sub_sub_self hbp] at h
  · intro b hb
    refine ⟨p - b, ?_, ?_⟩
    · rw [Finset.mem_Ico] at hb ⊢
      exact ⟨Nat.succ_le_of_lt (Nat.sub_pos_of_lt hb.2),
        Nat.sub_lt (by omega : 0 < p) hb.1⟩
    · rw [Finset.mem_Ico] at hb
      exact Nat.sub_sub_self (le_of_lt hb.2)
  · intro a ha
    rw [Finset.mem_Ico] at ha
    simp [Nat.sub_sub_self (le_of_lt ha.2)]

private lemma putnam_2021_b4_pair_term (p : ℕ) [Fact (Nat.Prime p)] {k : ℕ}
    (hk : k ∈ Finset.Ico 1 p) :
    (((k : ℕ) : ZMod p) ^ k) * (((p - k : ℕ) : ZMod p) ^ (p - k)) =
      ((-1 : ZMod p) ^ (p - k)) * ((k : ℕ) : ZMod p) := by
  rw [Finset.mem_Ico] at hk
  have hkp : k ≤ p := le_of_lt hk.2
  have hcast : (((p - k : ℕ) : ZMod p)) = -(((k : ℕ) : ZMod p)) := by
    rw [Nat.cast_sub hkp]
    rw [CharP.cast_eq_zero (ZMod p) p]
    simp
  calc
    (((k : ℕ) : ZMod p) ^ k) * (((p - k : ℕ) : ZMod p) ^ (p - k))
        = (((k : ℕ) : ZMod p) ^ k) *
          ((-(((k : ℕ) : ZMod p))) ^ (p - k)) := by rw [hcast]
    _ = (((k : ℕ) : ZMod p) ^ k) *
          (((-1 : ZMod p) ^ (p - k)) * (((k : ℕ) : ZMod p) ^ (p - k))) := by
            rw [neg_pow]
    _ = ((-1 : ZMod p) ^ (p - k)) *
          ((((k : ℕ) : ZMod p) ^ k) * (((k : ℕ) : ZMod p) ^ (p - k))) := by
            ring
    _ = ((-1 : ZMod p) ^ (p - k)) *
          (((k : ℕ) : ZMod p) ^ (k + (p - k))) := by rw [pow_add]
    _ = ((-1 : ZMod p) ^ (p - k)) * (((k : ℕ) : ZMod p) ^ p) := by
          rw [Nat.add_sub_of_le hkp]
    _ = ((-1 : ZMod p) ^ (p - k)) * ((k : ℕ) : ZMod p) := by rw [ZMod.pow_card]

private lemma putnam_2021_b4_even_sum_Ico_four (t : ℕ) :
    Even (∑ k ∈ Finset.Ico 1 (4 * t + 1), k) := by
  use t * (4 * t + 1)
  have hsum_range := Finset.sum_range_eq_add_Ico (fun k : ℕ => k)
    (by omega : 0 < 4 * t + 1)
  have hsum :
      (∑ k ∈ Finset.Ico 1 (4 * t + 1), k) =
        ∑ k ∈ Finset.range (4 * t + 1), k := by
    simpa using hsum_range.symm
  rw [hsum, Finset.sum_range_id]
  have hdiv2 : 2 ∣ 4 * t := ⟨2 * t, by ring⟩
  rw [show 4 * t + 1 - 1 = 4 * t by omega]
  rw [Nat.mul_div_assoc (4 * t + 1) hdiv2]
  have hhalf : 4 * t / 2 = 2 * t := by
    rw [show 4 * t = 2 * (2 * t) by ring]
    exact Nat.mul_div_right (2 * t) (by decide : 0 < 2)
  rw [hhalf]
  ring

private lemma putnam_2021_b4_sign_prod (p : ℕ) (hp_pos : 0 < p) (h4 : 4 ∣ p - 1) :
    (∏ k ∈ Finset.Ico 1 p, ((-1 : ZMod p) ^ (p - k))) = 1 := by
  rw [Finset.prod_pow_eq_pow_sum]
  apply Even.neg_one_pow
  obtain ⟨t, ht⟩ := h4
  have hp_eq : p = 4 * t + 1 := by
    have hpred : p.pred = 4 * t := by simpa using ht
    rw [← Nat.succ_pred_eq_of_pos hp_pos, hpred]
  have hreflect :
      (∑ k ∈ Finset.Ico 1 p, (fun x : ℕ => p - x) k) =
        ∑ k ∈ Finset.Ico 1 p, (fun x : ℕ => x) k := by
    have h := Finset.sum_Ico_reflect (fun j : ℕ => j) 1 (m := p) (n := p)
      (by omega : p ≤ p + 1)
    simpa using h
  rw [hreflect, hp_eq]
  exact putnam_2021_b4_even_sum_Ico_four t

private lemma putnam_2021_b4_prime_prod_sq (p : ℕ) [Fact (Nat.Prime p)]
    (h4 : 4 ∣ p - 1) :
    (∏ k ∈ Finset.Ico 1 p, ((k : ℕ) : ZMod p) ^ k) ^ 2 = -1 := by
  have hp := Fact.out (p := Nat.Prime p)
  have hp2 : 2 ≤ p := hp.two_le
  have hp_pos : 0 < p := hp.pos
  calc
    (∏ k ∈ Finset.Ico 1 p, ((k : ℕ) : ZMod p) ^ k) ^ 2
        = (∏ k ∈ Finset.Ico 1 p, ((k : ℕ) : ZMod p) ^ k) *
          (∏ k ∈ Finset.Ico 1 p, ((k : ℕ) : ZMod p) ^ k) := by rw [pow_two]
    _ = (∏ k ∈ Finset.Ico 1 p, ((k : ℕ) : ZMod p) ^ k) *
          (∏ k ∈ Finset.Ico 1 p, (((p - k : ℕ) : ZMod p) ^ (p - k))) := by
            rw [putnam_2021_b4_reindex_Ico p hp2]
    _ = ∏ k ∈ Finset.Ico 1 p,
          ((((k : ℕ) : ZMod p) ^ k) * (((p - k : ℕ) : ZMod p) ^ (p - k))) := by
            rw [Finset.prod_mul_distrib]
    _ = ∏ k ∈ Finset.Ico 1 p,
          (((-1 : ZMod p) ^ (p - k)) * ((k : ℕ) : ZMod p)) := by
            refine Finset.prod_congr rfl ?_
            intro k hk
            exact putnam_2021_b4_pair_term p hk
    _ = (∏ k ∈ Finset.Ico 1 p, ((-1 : ZMod p) ^ (p - k))) *
          (∏ k ∈ Finset.Ico 1 p, ((k : ℕ) : ZMod p)) := by
            rw [Finset.prod_mul_distrib]
    _ = 1 * (-1 : ZMod p) := by
            rw [putnam_2021_b4_sign_prod p hp_pos h4, ZMod.prod_Ico_one_prime]
    _ = -1 := by simp

private lemma putnam_2021_b4_four_dvd_sub_one_of_sq_eq_neg_one {p : ℕ}
    [Fact (Nat.Prime p)] (hpgt2 : 2 < p) {a : ZMod p} (ha : a ^ 2 = -1) :
    4 ∣ p - 1 := by
  have hnot_dvd_two : ¬ p ∣ 2 := Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) hpgt2
  have hneg_ne_one : (-1 : ZMod p) ≠ 1 := by
    intro h
    have htwozero : (2 : ZMod p) = 0 := by
      have h' := congrArg (fun x : ZMod p => x + 1) h
      calc
        (2 : ZMod p) = (1 : ZMod p) + 1 := by norm_num
        _ = 0 := by simpa [add_comm] using h'.symm
    exact hnot_dvd_two ((CharP.cast_eq_zero_iff (ZMod p) p 2).1 htwozero)
  have ha2ne1 : a ^ 2 ≠ 1 := by
    intro h
    exact hneg_ne_one (ha ▸ h)
  have ha_ne_one : a ≠ 1 := by
    intro h
    apply ha2ne1
    rw [h]
    simp
  have ha_ne_zero : a ≠ 0 := by
    intro h
    have : (-1 : ZMod p) = 0 := by rw [← ha, h]; simp
    exact (neg_ne_zero.mpr (one_ne_zero : (1 : ZMod p) ≠ 0)) this
  have ha4 : a ^ 4 = 1 := by
    rw [show (4 : ℕ) = 2 + 2 by norm_num, pow_add, ha]
    simp
  have horder : orderOf a = 4 := by
    rw [orderOf_eq_iff (by decide : 0 < 4)]
    constructor
    · exact ha4
    · intro m hmpos hmlt hm
      interval_cases m
      · exact ha_ne_one (by simpa using hm)
      · exact ha2ne1 hm
      · have ha4_from3 : a ^ 4 = a := by
          calc
            a ^ 4 = a * a ^ 3 := by ring
            _ = a := by rw [hm, mul_one]
        exact ha_ne_one (by rw [← ha4_from3, ha4])
  have hdvd := ZMod.orderOf_dvd_card_sub_one ha_ne_zero
  rwa [horder] at hdvd

private lemma putnam_2021_b4_fib_cassini_odd_nat {m : ℕ} (hm : 0 < m) (hodd : Odd m) :
    Nat.fib (m + 1) * Nat.fib (m - 1) + 1 = Nat.fib m ^ 2 := by
  have h := Int.fib_succ_mul_fib_pred_sub_fib_sq (m : ℤ)
  rw [Int.natAbs_natCast, Odd.neg_one_pow (α := ℤ) hodd] at h
  rw [Int.fib_natCast] at h
  have hm1 : ((m : ℤ) - 1) = ((m - 1 : ℕ) : ℤ) := by
    rw [Int.natCast_sub (Nat.succ_le_of_lt hm)]
    norm_num
  have hmplus : ((m : ℤ) + 1) = ((m + 1 : ℕ) : ℤ) := by norm_num
  rw [hm1, hmplus, Int.fib_natCast, Int.fib_natCast] at h
  have h' :
      ((Nat.fib (m + 1) * Nat.fib (m - 1) + 1 : ℕ) : ℤ) =
        (Nat.fib m ^ 2 : ℕ) := by
    norm_num [Int.natCast_mul, Int.natCast_pow] at h ⊢
    omega
  exact_mod_cast h'

private lemma putnam_2021_b4_fib_prev_sq_eq_neg_one_zmod {m : ℕ} (hm : 0 < m)
    (hodd : Odd m) :
    (((Nat.fib (m - 1) : ℕ) : ZMod (Nat.fib m)) ^ 2) = -1 := by
  let n := Nat.fib m
  let a : ZMod n := Nat.fib (m - 1)
  have hcass := putnam_2021_b4_fib_cassini_odd_nat hm hodd
  have hzero :
      (((Nat.fib (m + 1) * Nat.fib (m - 1) + 1 : ℕ) : ZMod n)) = 0 := by
    rw [hcass, Nat.cast_pow]
    simp [n]
  have hnext :
      ((Nat.fib (m + 1) : ℕ) : ZMod n) =
        ((Nat.fib (m - 1) : ℕ) : ZMod n) := by
    rw [Nat.fib_add_one hm.ne']
    simp [n]
  have hadd : a ^ 2 + 1 = 0 := by
    change (((Nat.fib (m - 1) : ℕ) : ZMod n) ^ 2) + 1 = 0
    rw [← hzero]
    norm_num [Nat.cast_add, Nat.cast_mul, hnext, pow_two]
  exact eq_neg_of_add_eq_zero_left hadd

private lemma putnam_2021_b4_odd_of_fib_prime {m : ℕ} (hm5 : 5 ≤ m)
    (hp : Nat.Prime (Nat.fib m)) : Odd m := by
  by_contra hodd
  have heven : Even m := Nat.not_odd_iff_even.mp hodd
  rcases heven with ⟨d, rfl⟩
  have hd3 : 3 ≤ d := by omega
  have hd2 : 2 ≤ d := by omega
  have hdiv_index : d ∣ d + d := ⟨2, by ring⟩
  have hdiv : Nat.fib d ∣ Nat.fib (d + d) := Nat.fib_dvd d (d + d) hdiv_index
  have hcases := hp.eq_one_or_self_of_dvd (Nat.fib d) hdiv
  rcases hcases with h1 | hself
  · have hge2 : 2 ≤ Nat.fib d := by
      exact le_trans (by decide : 2 ≤ Nat.fib 3) (Nat.fib_mono hd3)
    omega
  · have hlt : Nat.fib d < Nat.fib (d + d) := (Nat.fib_lt_fib hd2).2 (by omega)
    exact hlt.ne hself

private lemma putnam_2021_b4_two_le_fib_of_five_le {m : ℕ} (hm5 : 5 ≤ m) :
    2 ≤ Nat.fib m :=
  le_trans (by norm_num [Nat.fib] : 2 ≤ Nat.fib 5) (Nat.fib_mono hm5)

private lemma putnam_2021_b4_two_lt_fib_of_five_le {m : ℕ} (hm5 : 5 ≤ m) :
    2 < Nat.fib m :=
  lt_of_lt_of_le (by norm_num [Nat.fib] : 2 < Nat.fib 5) (Nat.fib_mono hm5)

private lemma putnam_2021_b4_composite_prod_dvd {n : ℕ} (hn2 : 2 ≤ n)
    (hnp : ¬ Nat.Prime n) :
    n ∣ ∏ k ∈ Finset.Icc 1 (n - 1), k ^ k := by
  classical
  obtain ⟨m, hmn, hm2, hmlt⟩ := Nat.exists_dvd_of_not_prime2 hn2 hnp
  let q := n / m
  have hmpos : 0 < m := by omega
  have hnpos : 0 < n := by omega
  have hmq : m * q = n := by
    dsimp [q]
    exact Nat.mul_div_cancel' hmn
  have hqpos : 0 < q := by
    dsimp [q]
    exact Nat.div_pos (le_of_lt hmlt) hmpos
  have hqlt : q < n := by
    dsimp [q]
    exact Nat.div_lt_self hnpos hm2
  have hqne0 : q ≠ 0 := hqpos.ne'
  have hm_mem : m ∈ Finset.Icc 1 (n - 1) := by
    rw [Finset.mem_Icc]
    constructor <;> omega
  have hq_mem : q ∈ Finset.Icc 1 (n - 1) := by
    rw [Finset.mem_Icc]
    constructor <;> omega
  by_cases hmqeq : m = q
  · rw [Finset.prod_eq_mul_prod_sdiff_singleton_of_mem hm_mem]
    have hpow : m * m ∣ m ^ m := by
      simpa [pow_two] using Nat.pow_dvd_pow m hm2
    have hn_eq : n = m * m := by
      rw [← hmq, hmqeq]
    rw [hn_eq]
    exact dvd_mul_of_dvd_left hpow _
  · rw [Finset.prod_eq_mul_prod_sdiff_singleton_of_mem hm_mem]
    have hq_mem_diff : q ∈ Finset.Icc 1 (n - 1) \ {m} := by
      rw [Finset.mem_sdiff, Finset.mem_singleton]
      exact ⟨hq_mem, fun h => hmqeq h.symm⟩
    rw [Finset.prod_eq_mul_prod_sdiff_singleton_of_mem hq_mem_diff]
    have hm_dvd : m ∣ m ^ m := dvd_pow_self m (by omega)
    have hq_dvd : q ∣ q ^ q := dvd_pow_self q hqne0
    have hmul : m * q ∣ m ^ m * q ^ q := mul_dvd_mul hm_dvd hq_dvd
    rw [← hmq]
    simpa [mul_assoc] using dvd_mul_of_dvd_left hmul
      (∏ x ∈ (Finset.Icc 1 (m * q - 1) \ {m}) \ {q}, x ^ x)

private lemma putnam_2021_b4_mod_eq_of_zmod_eq {n a r : ℕ} (hr : r < n)
    (h : ((a : ℕ) : ZMod n) = ((r : ℕ) : ZMod n)) : a % n = r := by
  have hval := congrArg ZMod.val h
  simpa [ZMod.val_natCast, ZMod.val_cast_of_lt hr] using hval

private theorem putnam_2021_b4_natfib :
    ∀ m, m > 2 →
      (∃ p, (∏ k : Set.Icc 1 (Nat.fib m - 1), (k.1 ^ k.1)) % Nat.fib m = Nat.fib p) := by
  intro m hm
  by_cases hm3 : m = 3
  · subst m
    use 1
    change ((∏ k : Set.Icc 1 (2 - 1), k.1 ^ k.1) % 2 = 1)
    rw [putnam_2021_b4_set_prod_eq_finset 2 (fun k : ℕ => k ^ k)]
    norm_num
  by_cases hm4 : m = 4
  · subst m
    use 1
    change ((∏ k : Set.Icc 1 (3 - 1), k.1 ^ k.1) % 3 = 1)
    rw [putnam_2021_b4_set_prod_eq_finset 3 (fun k : ℕ => k ^ k)]
    rw [show (Finset.Icc 1 2 : Finset ℕ) = {1, 2} by decide]
    norm_num
  have hm5 : 5 ≤ m := by omega
  let n := Nat.fib m
  let P := ∏ k : Set.Icc 1 (n - 1), k.1 ^ k.1
  have hnpos : 0 < n := by
    dsimp [n]
    exact Nat.fib_pos.2 (by omega)
  have hn2 : 2 ≤ n := by
    dsimp [n]
    exact putnam_2021_b4_two_le_fib_of_five_le hm5
  change ∃ p, P % n = Nat.fib p
  by_cases hp : Nat.Prime n
  · letI : Fact (Nat.Prime n) := ⟨hp⟩
    have hpgt2 : 2 < n := by
      dsimp [n]
      exact putnam_2021_b4_two_lt_fib_of_five_le hm5
    have hodd : Odd m := by
      dsimp [n] at hp
      exact putnam_2021_b4_odd_of_fib_prime hm5 hp
    have hroot : (((Nat.fib (m - 1) : ℕ) : ZMod n) ^ 2) = -1 := by
      dsimp [n]
      exact putnam_2021_b4_fib_prev_sq_eq_neg_one_zmod (by omega) hodd
    have h4 : 4 ∣ n - 1 :=
      putnam_2021_b4_four_dvd_sub_one_of_sq_eq_neg_one hpgt2 hroot
    have hPzsq : (((P : ℕ) : ZMod n) ^ 2) = -1 := by
      dsimp [P]
      rw [putnam_2021_b4_zmod_set_prod_eq_Ico n hnpos]
      exact putnam_2021_b4_prime_prod_sq n h4
    have hprev_lt : Nat.fib (m - 1) < n := by
      dsimp [n]
      exact (Nat.fib_lt_fib (by omega : 2 ≤ m - 1)).2 (by omega)
    have hsqeq :
        (((P : ℕ) : ZMod n) ^ 2) =
          (((Nat.fib (m - 1) : ℕ) : ZMod n) ^ 2) := by
      rw [hPzsq, hroot]
    rcases (sq_eq_sq_iff_eq_or_eq_neg.mp hsqeq) with hsame | hneg
    · use m - 1
      exact putnam_2021_b4_mod_eq_of_zmod_eq hprev_lt hsame
    · have hfibm : Nat.fib m = Nat.fib (m - 2) + Nat.fib (m - 1) := by
        have h := Nat.fib_add_one (n := m - 1) (by omega : m - 1 ≠ 0)
        have htop : m - 1 + 1 = m := Nat.sub_add_cancel (by omega : 1 ≤ m)
        simpa [htop, Nat.sub_sub] using h
      have hsub : n - Nat.fib (m - 1) = Nat.fib (m - 2) := by
        dsimp [n]
        rw [hfibm, add_comm, Nat.add_sub_cancel_left]
      have hprev_le : Nat.fib (m - 1) ≤ n := le_of_lt hprev_lt
      have hneg_to_sub :
          -(((Nat.fib (m - 1) : ℕ) : ZMod n)) =
            ((Nat.fib (m - 2) : ℕ) : ZMod n) := by
        rw [← hsub]
        rw [Nat.cast_sub hprev_le]
        simp [n]
      have hPm2 : ((P : ℕ) : ZMod n) = ((Nat.fib (m - 2) : ℕ) : ZMod n) := by
        rw [hneg, hneg_to_sub]
      have hm2_lt : Nat.fib (m - 2) < n := by
        dsimp [n]
        exact (Nat.fib_lt_fib (by omega : 2 ≤ m - 2)).2 (by omega)
      use m - 2
      exact putnam_2021_b4_mod_eq_of_zmod_eq hm2_lt hPm2
  · use 0
    have hfin : n ∣ P := by
      dsimp [P]
      have hnat := putnam_2021_b4_set_prod_eq_finset n (fun k : ℕ => k ^ k)
      change n ∣ (∏ k : Set.Icc 1 (n - 1), (fun k : ℕ => k ^ k) k.1)
      rw [hnat]
      exact putnam_2021_b4_composite_prod_dvd hn2 hp
    simpa [Nat.fib_zero] using Nat.mod_eq_zero_of_dvd hfin

/--
Let $F_0, F_1, \ldots$ be the sequence of Fibonacci numbers, with $F_0 = 0$, $F_1 = 1$, and $F_n = F_{n-1} + F_{n-2}$ for $n \geq 2$. For $m > 2$, let $R_m$ be the remainder when the product $\prod_{k=1}^{F_{m-1}} k^k$ is divided by $F_m$. Prove that $R_m$ is also a Fibonacci number.
-/
theorem putnam_2021_b4
(F : ℕ → ℕ)
(hF : ∀ n, F (n + 2) = F (n + 1) + F n)
(F01 : F 0 = 0 ∧ F 1 = 1)
: ∀ m, m > 2 → (∃ p, (∏ k : Set.Icc 1 (F m - 1),  (k.1 ^ k.1)) % F m = F p) :=
by
  have hFib : ∀ n, F n = Nat.fib n := by
    intro n
    induction n using Nat.twoStepInduction with
    | zero => exact F01.1
    | one => exact F01.2
    | more n hn hn1 =>
        rw [hF n, hn, hn1, Nat.fib_add_two, add_comm]
  intro m hm
  rw [hFib m]
  obtain ⟨p, hp⟩ := putnam_2021_b4_natfib m hm
  use p
  rw [hFib p]
  exact hp
