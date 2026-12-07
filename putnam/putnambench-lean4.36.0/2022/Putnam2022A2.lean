import Mathlib

open Polynomial

noncomputable section

abbrev putnam_2022_a2_solution : ℕ → ℕ := fun n => 2 * n - 2
-- fun n => 2*n - 2

private def putnam_2022_a2_witness (n : ℕ) : ℝ[X] :=
  C (n : ℝ) * X ^ n + C (n : ℝ) -
    C (2 : ℝ) * ∑ i ∈ Finset.Icc 1 (n - 1), X ^ i

private lemma putnam_2022_a2_witness_coeff_zero {n : ℕ} (hn : 2 ≤ n) :
    (putnam_2022_a2_witness n).coeff 0 = (n : ℝ) := by
  have h0n : 0 ≠ n := by omega
  simp [putnam_2022_a2_witness, h0n]

private lemma putnam_2022_a2_witness_coeff_top {n : ℕ} (hn : 2 ≤ n) :
    (putnam_2022_a2_witness n).coeff n = (n : ℝ) := by
  have hn0 : n ≠ 0 := by omega
  have hnot : n ∉ Finset.Icc 1 (n - 1) := by
    rw [Finset.mem_Icc]
    omega
  simp [putnam_2022_a2_witness, hn0, hnot]

private lemma putnam_2022_a2_witness_coeff_inner {n i : ℕ}
    (hi1 : 1 ≤ i) (hin : i < n) :
    (putnam_2022_a2_witness n).coeff i = -2 := by
  have hi0 : i ≠ 0 := by omega
  have hin' : i ≠ n := by omega
  have himem : i ∈ Finset.Icc 1 (n - 1) := by
    rw [Finset.mem_Icc]
    omega
  simp [putnam_2022_a2_witness, hi0, hin', himem]

private lemma putnam_2022_a2_witness_coeff_above {n i : ℕ} (hi : n < i) :
    (putnam_2022_a2_witness n).coeff i = 0 := by
  have hi0 : i ≠ 0 := by omega
  have hin' : i ≠ n := by omega
  have himem : i ∉ Finset.Icc 1 (n - 1) := by
    rw [Finset.mem_Icc]
    omega
  simp [putnam_2022_a2_witness, hi0, hin', himem]

private lemma putnam_2022_a2_witness_natDegree {n : ℕ} (hn : 2 ≤ n) :
    (putnam_2022_a2_witness n).natDegree = n := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro i hi
    exact putnam_2022_a2_witness_coeff_above hi
  · rw [putnam_2022_a2_witness_coeff_top hn]
    norm_num [show (n : ℝ) ≠ 0 by exact_mod_cast (by omega : n ≠ 0)]

private lemma putnam_2022_a2_coeff_sq_range (P : ℝ[X]) (k : ℕ) :
    (P ^ 2).coeff k =
      ∑ i ∈ Finset.range (k + 1), P.coeff i * P.coeff (k - i) := by
  rw [pow_two, coeff_mul]
  exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => P.coeff i * P.coeff j) k

private lemma putnam_2022_a2_coeff_sq_decomp (P : ℝ[X]) {k : ℕ} (hk : 1 ≤ k) :
    (P ^ 2).coeff k =
      2 * P.coeff 0 * P.coeff k +
        ∑ i ∈ Finset.range (k - 1), P.coeff (i + 1) * P.coeff (k - (i + 1)) := by
  rw [putnam_2022_a2_coeff_sq_range]
  cases k with
  | zero => omega
  | succ k =>
      rw [Finset.sum_range_succ']
      cases k with
      | zero =>
          simp
          ring
      | succ k =>
          rw [Finset.sum_range_succ]
          simp
          ring_nf

private lemma putnam_2022_a2_same_side_pos {a0 ai aj : ℝ}
    (h0 : a0 ≠ 0) (hi : a0 * ai < 0) (hj : a0 * aj < 0) :
    0 < ai * aj := by
  have hprod : 0 < (a0 * ai) * (a0 * aj) := mul_pos_of_neg_of_neg hi hj
  have hsq : 0 < a0 ^ 2 := sq_pos_of_ne_zero h0
  nlinarith

private lemma putnam_2022_a2_forced_coeff_sign
    (P : ℝ[X]) {n k : ℕ} (hn : 1 ≤ n) (h0 : P.coeff 0 ≠ 0)
    (hall : ∀ j : ℕ, 1 ≤ j → j < 2 * n → (P ^ 2).coeff j < 0)
    (hk : 1 ≤ k) (hkn : k ≤ n) :
    P.coeff 0 * P.coeff k < 0 := by
  refine Nat.strong_induction_on k ?_ hk hkn
  intro k ih hk hkn
  have hklt : k < 2 * n := by nlinarith
  have hck : (P ^ 2).coeff k < 0 := hall k hk hklt
  have hdecomp := putnam_2022_a2_coeff_sq_decomp P hk
  rw [hdecomp] at hck
  have hmiddle : 0 ≤ ∑ i ∈ Finset.range (k - 1),
      P.coeff (i + 1) * P.coeff (k - (i + 1)) := by
    refine Finset.sum_nonneg ?_
    intro i hi
    have hi_lt_pred : i < k - 1 := Finset.mem_range.mp hi
    have hi1_pos : 1 ≤ i + 1 := by omega
    have hi1_lt : i + 1 < k := by omega
    have hi1_le_n : i + 1 ≤ n := by omega
    have hki_pos : 1 ≤ k - (i + 1) := by omega
    have hki_lt : k - (i + 1) < k := by omega
    have hki_le_n : k - (i + 1) ≤ n := by omega
    exact le_of_lt <| putnam_2022_a2_same_side_pos h0
      (ih (i + 1) hi1_lt hi1_pos hi1_le_n)
      (ih (k - (i + 1)) hki_lt hki_pos hki_le_n)
  nlinarith

private lemma putnam_2022_a2_coeff_sq_top_sub_one
    (P : ℝ[X]) {n : ℕ} (hn : 1 ≤ n) (hdeg : P.natDegree = n) :
    (P ^ 2).coeff (2 * n - 1) = 2 * P.coeff (n - 1) * P.coeff n := by
  rw [pow_two, coeff_mul]
  have hmem1 : (n - 1, n) ∈ Finset.HasAntidiagonal.antidiagonal (2 * n - 1) := by
    rw [Finset.HasAntidiagonal.mem_antidiagonal]
    omega
  rw [Finset.sum_eq_add_sum_sdiff_singleton_of_mem hmem1]
  simp only [Finset.sdiff_singleton_eq_erase]
  have hmem2 : (n, n - 1) ∈ (Finset.HasAntidiagonal.antidiagonal (2 * n - 1)).erase (n - 1, n) := by
    rw [Finset.mem_erase]
    constructor
    · intro h
      have : n = n - 1 := (Prod.mk.inj h).1
      omega
    · rw [Finset.HasAntidiagonal.mem_antidiagonal]
      omega
  rw [Finset.sum_eq_add_sum_sdiff_singleton_of_mem hmem2]
  simp only [Finset.sdiff_singleton_eq_erase]
  have hrest : ∑ x ∈ ((Finset.HasAntidiagonal.antidiagonal (2 * n - 1)).erase (n - 1, n)).erase (n, n - 1),
      P.coeff x.1 * P.coeff x.2 = 0 := by
    refine Finset.sum_eq_zero ?_
    intro x hx
    rw [Finset.mem_erase] at hx
    rcases hx with ⟨hxne2, hx⟩
    rw [Finset.mem_erase] at hx
    rcases hx with ⟨hxne1, hxmem⟩
    have hsum : x.1 + x.2 = 2 * n - 1 := Finset.HasAntidiagonal.mem_antidiagonal.mp hxmem
    have hbig : n < x.1 ∨ n < x.2 := by
      by_contra hnot
      push_neg at hnot
      have hxcase : (x.1 = n - 1 ∧ x.2 = n) ∨
          (x.1 = n ∧ x.2 = n - 1) := by omega
      rcases hxcase with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hxne1 (Prod.ext h1 h2)
      · exact hxne2 (Prod.ext h1 h2)
    rcases hbig with hbig | hbig
    · have hz : P.coeff x.1 = 0 := by
        apply coeff_eq_zero_of_natDegree_lt
        rw [hdeg]
        omega
      rw [hz, zero_mul]
    · have hz : P.coeff x.2 = 0 := by
        apply coeff_eq_zero_of_natDegree_lt
        rw [hdeg]
        omega
      rw [hz, mul_zero]
  rw [hrest]
  ring

private lemma putnam_2022_a2_exists_inner_nonneg
    (P : ℝ[X]) {n : ℕ} (hn : 2 ≤ n) (hdeg : P.natDegree = n)
    (h0 : P.coeff 0 ≠ 0) :
    ∃ k : ℕ, 1 ≤ k ∧ k < 2 * n ∧ 0 ≤ (P ^ 2).coeff k := by
  by_contra hnot
  have hall : ∀ j : ℕ, 1 ≤ j → j < 2 * n → (P ^ 2).coeff j < 0 := by
    intro j hj1 hjlt
    exact lt_of_not_ge (fun hnonneg => hnot ⟨j, hj1, hjlt, hnonneg⟩)
  have hn1 : 1 ≤ n := by omega
  have htopm1 : P.coeff 0 * P.coeff (n - 1) < 0 :=
    putnam_2022_a2_forced_coeff_sign P hn1 h0 hall (by omega) (by omega)
  have htop : P.coeff 0 * P.coeff n < 0 :=
    putnam_2022_a2_forced_coeff_sign P hn1 h0 hall (by omega) (by omega)
  have hprod_pos : 0 < P.coeff (n - 1) * P.coeff n :=
    putnam_2022_a2_same_side_pos h0 htopm1 htop
  have hcoeff_topm1 :
      (P ^ 2).coeff (2 * n - 1) = 2 * P.coeff (n - 1) * P.coeff n :=
    putnam_2022_a2_coeff_sq_top_sub_one P hn1 hdeg
  have hneg := hall (2 * n - 1) (by omega) (by omega)
  rw [hcoeff_topm1] at hneg
  nlinarith

private lemma putnam_2022_a2_card_filter_le_card_sub_three
    {s : Finset ℕ} {p : ℕ → Prop} [DecidablePred p]
    {a b c : ℕ} (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hpa : ¬ p a) (hpb : ¬ p b) (hpc : ¬ p c) :
    (s.filter p).card ≤ s.card - 3 := by
  have hsub : s.filter p ⊆ ((s.erase a).erase b).erase c := by
    intro x hx
    rw [Finset.mem_filter] at hx
    rw [Finset.mem_erase, Finset.mem_erase, Finset.mem_erase]
    refine ⟨?_, ?_, ?_, hx.1⟩
    · intro hxc
      exact hpc (hxc ▸ hx.2)
    · intro hxb
      exact hpb (hxb ▸ hx.2)
    · intro hxa
      exact hpa (hxa ▸ hx.2)
  have hbmem : b ∈ s.erase a := by
    rw [Finset.mem_erase]
    exact ⟨Ne.symm hab, hb⟩
  have hcmem : c ∈ (s.erase a).erase b := by
    rw [Finset.mem_erase, Finset.mem_erase]
    exact ⟨Ne.symm hbc, Ne.symm hac, hc⟩
  calc
    (s.filter p).card ≤ (((s.erase a).erase b).erase c).card := Finset.card_le_card hsub
    _ = s.card - 3 := by
      rw [Finset.card_erase_of_mem hcmem, Finset.card_erase_of_mem hbmem,
        Finset.card_erase_of_mem ha]
      omega

private lemma putnam_2022_a2_coeff_sq_top (P : ℝ[X]) {n : ℕ} (hdeg : P.natDegree = n) :
    (P ^ 2).coeff (2 * n) = P.leadingCoeff ^ 2 := by
  rw [← hdeg]
  simpa [pow_two] using Polynomial.coeff_pow_mul_natDegree P 2

private lemma putnam_2022_a2_sq_natDegree (P : ℝ[X]) {n : ℕ} (hdeg : P.natDegree = n) :
    (P ^ 2).natDegree = 2 * n := by
  rw [← hdeg]
  simpa [pow_two] using Polynomial.natDegree_pow P 2

private lemma putnam_2022_a2_negs_sq_le
    (P : ℝ[X]) {n : ℕ} (hn : 2 ≤ n) (hdeg : P.natDegree = n)
    (negs : ℝ[X] → ℕ)
    (hnegs : ∀ P : ℝ[X], negs P = ∑ i ∈ Finset.range (P.natDegree + 1),
      if P.coeff i < 0 then 1 else 0) :
    negs (P ^ 2) ≤ 2 * n - 2 := by
  have hsqdeg : (P ^ 2).natDegree = 2 * n := putnam_2022_a2_sq_natDegree P hdeg
  rw [hnegs (P ^ 2), hsqdeg]
  have hP0 : P ≠ 0 := by
    intro hP
    have : P.natDegree = 0 := by simp [hP]
    omega
  have hlc : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP0
  have htop_pos : 0 < (P ^ 2).coeff (2 * n) := by
    rw [putnam_2022_a2_coeff_sq_top P hdeg]
    exact sq_pos_of_ne_zero hlc
  have hnot_top : ¬ (P ^ 2).coeff (2 * n) < 0 := not_lt.mpr htop_pos.le
  by_cases hconst : P.coeff 0 = 0
  · have hnot0 : ¬ (P ^ 2).coeff 0 < 0 := by
      have hc : (P ^ 2).coeff 0 = 0 := by
        rw [pow_two, Polynomial.mul_coeff_zero, hconst, zero_mul]
      rw [hc]
      norm_num
    have hnot1 : ¬ (P ^ 2).coeff 1 < 0 := by
      have hc : (P ^ 2).coeff 1 = 0 := by
        rw [pow_two, Polynomial.mul_coeff_one]
        simp [hconst]
      rw [hc]
      norm_num
    have hcard := putnam_2022_a2_card_filter_le_card_sub_three
      (s := Finset.range (2 * n + 1))
      (p := fun i => (P ^ 2).coeff i < 0)
      (a := 0) (b := 1) (c := 2 * n)
      (Finset.mem_range.mpr (by omega))
      (Finset.mem_range.mpr (by omega))
      (Finset.mem_range.mpr (by omega))
      (by omega) (by omega) (by omega)
      hnot0 hnot1 hnot_top
    have hcard' :
        (Finset.filter (fun i => (P ^ 2).coeff i < 0) (Finset.range (2 * n + 1))).card
          ≤ 2 * n - 2 := by
      calc
        (Finset.filter (fun i => (P ^ 2).coeff i < 0) (Finset.range (2 * n + 1))).card ≤
            (Finset.range (2 * n + 1)).card - 3 := hcard
        _ = 2 * n - 2 := by simp
    rw [Finset.sum_boole]
    exact hcard'
  · rcases putnam_2022_a2_exists_inner_nonneg P hn hdeg hconst with ⟨k, hk1, hklt, hkcoeff⟩
    have hnot0 : ¬ (P ^ 2).coeff 0 < 0 := by
      have hc : (P ^ 2).coeff 0 = P.coeff 0 * P.coeff 0 := by
        rw [pow_two, Polynomial.mul_coeff_zero]
      rw [hc]
      nlinarith [sq_nonneg (P.coeff 0)]
    have hnotk : ¬ (P ^ 2).coeff k < 0 := not_lt.mpr hkcoeff
    have hcard := putnam_2022_a2_card_filter_le_card_sub_three
      (s := Finset.range (2 * n + 1))
      (p := fun i => (P ^ 2).coeff i < 0)
      (a := 0) (b := k) (c := 2 * n)
      (Finset.mem_range.mpr (by omega))
      (Finset.mem_range.mpr (by omega))
      (Finset.mem_range.mpr (by omega))
      (by omega) (by omega) (by omega)
      hnot0 hnotk hnot_top
    have hcard' :
        (Finset.filter (fun i => (P ^ 2).coeff i < 0) (Finset.range (2 * n + 1))).card
          ≤ 2 * n - 2 := by
      calc
        (Finset.filter (fun i => (P ^ 2).coeff i < 0) (Finset.range (2 * n + 1))).card ≤
            (Finset.range (2 * n + 1)).card - 3 := hcard
        _ = 2 * n - 2 := by simp
    rw [Finset.sum_boole]
    exact hcard'

private lemma putnam_2022_a2_witness_sq_coeff_low_neg {n k : ℕ}
    (hn : 2 ≤ n) (hk1 : 1 ≤ k) (hkn : k < n) :
    (putnam_2022_a2_witness n ^ 2).coeff k < 0 := by
  rw [putnam_2022_a2_coeff_sq_decomp (putnam_2022_a2_witness n) hk1]
  have hsum : (∑ i ∈ Finset.range (k - 1),
      (putnam_2022_a2_witness n).coeff (i + 1) *
        (putnam_2022_a2_witness n).coeff (k - (i + 1))) =
      ((k - 1 : ℕ) : ℝ) * 4 := by
    calc
      (∑ i ∈ Finset.range (k - 1),
          (putnam_2022_a2_witness n).coeff (i + 1) *
            (putnam_2022_a2_witness n).coeff (k - (i + 1))) =
          ∑ i ∈ Finset.range (k - 1), (4 : ℝ) := by
            refine Finset.sum_congr rfl ?_
            intro i hi
            have hi_lt : i < k - 1 := Finset.mem_range.mp hi
            have hi1 : 1 ≤ i + 1 := by omega
            have hi1n : i + 1 < n := by omega
            have hk_i_pos : 1 ≤ k - (i + 1) := by omega
            have hk_i_n : k - (i + 1) < n := by omega
            rw [putnam_2022_a2_witness_coeff_inner hi1 hi1n,
              putnam_2022_a2_witness_coeff_inner hk_i_pos hk_i_n]
            norm_num
      _ = ((k - 1 : ℕ) : ℝ) * 4 := by simp
  rw [hsum, putnam_2022_a2_witness_coeff_zero hn,
    putnam_2022_a2_witness_coeff_inner hk1 hkn]
  have hkminus_lt : ((k - 1 : ℕ) : ℝ) < (n : ℝ) := by
    exact_mod_cast (by omega : k - 1 < n)
  nlinarith

private lemma putnam_2022_a2_witness_sq_coeff_high_neg {n j : ℕ}
    (hn : 2 ≤ n) (hj1 : 1 ≤ j) (hjn : j < n) :
    (putnam_2022_a2_witness n ^ 2).coeff (2 * n - j) < 0 := by
  rw [putnam_2022_a2_coeff_sq_range]
  let K := 2 * n - j
  let f : ℕ → ℝ :=
    fun i => (putnam_2022_a2_witness n).coeff i *
      (putnam_2022_a2_witness n).coeff (K - i)
  change (∑ i ∈ Finset.range (K + 1), f i) < 0
  have hsubset : Finset.Icc (n - j) n ⊆ Finset.range (K + 1) := by
    intro x hx
    rw [Finset.mem_Icc] at hx
    rw [Finset.mem_range]
    dsimp [K]
    omega
  have hzero :
      ∀ x ∈ Finset.range (K + 1), x ∉ Finset.Icc (n - j) n → f x = 0 := by
    intro x hxrange hxnot
    rw [Finset.mem_range] at hxrange
    by_cases hxlow : n - j ≤ x
    · have hxgt : n < x := by
        by_contra hle
        apply hxnot
        rw [Finset.mem_Icc]
        exact ⟨hxlow, Nat.le_of_not_gt hle⟩
      dsimp [f]
      rw [putnam_2022_a2_witness_coeff_above hxgt, zero_mul]
    · have hxlt : x < n - j := Nat.lt_of_not_ge hxlow
      have hsecond : n < K - x := by
        dsimp [K]
        omega
      dsimp [f]
      rw [putnam_2022_a2_witness_coeff_above hsecond, mul_zero]
  have hrestrict := Finset.sum_subset hsubset hzero
  rw [← hrestrict]
  let s := Finset.Icc (n - j) n
  let a := n - j
  let b := n
  have ha : a ∈ s := by
    dsimp [s, a]
    rw [Finset.mem_Icc]
    omega
  have hb : b ∈ s := by
    dsimp [s, b]
    rw [Finset.mem_Icc]
    omega
  have hab : a ≠ b := by
    dsimp [a, b]
    omega
  rw [Finset.sum_eq_add_sum_sdiff_singleton_of_mem ha]
  simp only [Finset.sdiff_singleton_eq_erase]
  have hb' : b ∈ s.erase a := by
    rw [Finset.mem_erase]
    exact ⟨Ne.symm hab, hb⟩
  rw [Finset.sum_eq_add_sum_sdiff_singleton_of_mem hb']
  simp only [Finset.sdiff_singleton_eq_erase]
  have hmid : ∑ x ∈ (s.erase a).erase b, f x =
      (((s.erase a).erase b).card : ℝ) * 4 := by
    calc
      ∑ x ∈ (s.erase a).erase b, f x =
          ∑ x ∈ (s.erase a).erase b, (4 : ℝ) := by
        refine Finset.sum_congr rfl ?_
        intro x hx
        rw [Finset.mem_erase] at hx
        rcases hx with ⟨hxb, hx⟩
        rw [Finset.mem_erase] at hx
        rcases hx with ⟨hxa, hxs⟩
        dsimp [s] at hxs
        rw [Finset.mem_Icc] at hxs
        have hx_low : 1 ≤ x := by omega
        have hx_high : x < n := by omega
        have hKx_low : 1 ≤ K - x := by dsimp [K]; omega
        have hKx_high : K - x < n := by dsimp [K]; omega
        dsimp [f]
        rw [putnam_2022_a2_witness_coeff_inner hx_low hx_high,
          putnam_2022_a2_witness_coeff_inner hKx_low hKx_high]
        norm_num
      _ = (((s.erase a).erase b).card : ℝ) * 4 := by simp
  have hcard_mid : ((s.erase a).erase b).card = j - 1 := by
    rw [Finset.card_erase_of_mem hb', Finset.card_erase_of_mem ha]
    dsimp [s, a, b]
    rw [Nat.card_Icc]
    omega
  have hfa : f a = -2 * (n : ℝ) := by
    dsimp [f, a, K]
    have ha_low : 1 ≤ n - j := by omega
    have ha_high : n - j < n := by omega
    have hK_a : 2 * n - j - (n - j) = n := by omega
    rw [hK_a, putnam_2022_a2_witness_coeff_inner ha_low ha_high,
      putnam_2022_a2_witness_coeff_top hn]
  have hfb : f b = (n : ℝ) * -2 := by
    dsimp [f, b, K]
    have hK_b : 2 * n - j - n = n - j := by omega
    have hb_low : 1 ≤ n - j := by omega
    have hb_high : n - j < n := by omega
    rw [hK_b, putnam_2022_a2_witness_coeff_top hn,
      putnam_2022_a2_witness_coeff_inner hb_low hb_high]
  rw [hmid, hcard_mid, hfa, hfb]
  have hjminus_lt : ((j - 1 : ℕ) : ℝ) < (n : ℝ) := by
    exact_mod_cast (by omega : j - 1 < n)
  nlinarith

private lemma putnam_2022_a2_witness_sq_natDegree {n : ℕ} (hn : 2 ≤ n) :
    (putnam_2022_a2_witness n ^ 2).natDegree = 2 * n := by
  simpa [pow_two, putnam_2022_a2_witness_natDegree hn] using
    Polynomial.natDegree_pow (putnam_2022_a2_witness n) 2

private lemma putnam_2022_a2_witness_negs_ge {n : ℕ} (hn : 2 ≤ n)
    (negs : ℝ[X] → ℕ)
    (hnegs : ∀ P : ℝ[X], negs P = ∑ i ∈ Finset.range (P.natDegree + 1),
      if P.coeff i < 0 then 1 else 0) :
    2 * n - 2 ≤ negs (putnam_2022_a2_witness n ^ 2) := by
  let A := Finset.Icc 1 (n - 1) ∪ Finset.Icc (n + 1) (2 * n - 1)
  have hA_subset :
      A ⊆ (Finset.range (2 * n + 1)).filter
        (fun i => (putnam_2022_a2_witness n ^ 2).coeff i < 0) := by
    intro i hi
    rw [Finset.mem_filter]
    rw [Finset.mem_union] at hi
    constructor
    · rcases hi with hi | hi
      · rw [Finset.mem_Icc] at hi
        exact Finset.mem_range.mpr (by omega)
      · rw [Finset.mem_Icc] at hi
        exact Finset.mem_range.mpr (by omega)
    · rcases hi with hi | hi
      · rw [Finset.mem_Icc] at hi
        exact putnam_2022_a2_witness_sq_coeff_low_neg hn (by omega) (by omega)
      · rw [Finset.mem_Icc] at hi
        let j := 2 * n - i
        have hj1 : 1 ≤ j := by dsimp [j]; omega
        have hjn : j < n := by dsimp [j]; omega
        have hidx : 2 * n - j = i := by dsimp [j]; omega
        simpa [hidx] using putnam_2022_a2_witness_sq_coeff_high_neg hn hj1 hjn
  have hAcard : A.card = 2 * n - 2 := by
    have hdisj : Disjoint (Finset.Icc 1 (n - 1)) (Finset.Icc (n + 1) (2 * n - 1)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rw [Finset.mem_Icc] at hx1 hx2
      omega
    rw [Finset.card_union_of_disjoint hdisj]
    rw [Nat.card_Icc, Nat.card_Icc]
    omega
  have hfilter_ge :
      2 * n - 2 ≤
        ((Finset.range (2 * n + 1)).filter
          (fun i => (putnam_2022_a2_witness n ^ 2).coeff i < 0)).card := by
    rw [← hAcard]
    exact Finset.card_le_card hA_subset
  rw [hnegs (putnam_2022_a2_witness n ^ 2),
    putnam_2022_a2_witness_sq_natDegree hn, Finset.sum_boole]
  exact hfilter_ge

/--
Let $n$ be an integer with $n \geq 2$. Over all real polynomials $p(x)$ of degree $n$, what is the largest possible number of negative coefficients of $p(x)^2$?
-/
theorem putnam_2022_a2
(n : ℕ)
(hn : n ≥ 2)
(S : Set ℝ[X])
(hS : S = {P | natDegree P = n})
(negs : ℝ[X] → ℕ)
(hnegs : ∀ P : ℝ[X], negs P = ∑ i ∈ Finset.range (P.natDegree + 1), if P.coeff i < 0 then 1 else 0)
: sSup {negs (P^2) | P ∈ S} = putnam_2022_a2_solution n := by
  have hWdeg : (putnam_2022_a2_witness n).natDegree = n :=
    putnam_2022_a2_witness_natDegree hn
  have hWmem : putnam_2022_a2_witness n ∈ S := by
    rw [hS]
    exact hWdeg
  let values : Set ℕ := {negs (P ^ 2) | P ∈ S}
  have hnonempty : values.Nonempty :=
    ⟨negs (putnam_2022_a2_witness n ^ 2),
      ⟨putnam_2022_a2_witness n, hWmem, rfl⟩⟩
  have hupper : ∀ m ∈ values, m ≤ 2 * n - 2 := by
    rintro m ⟨P, hPS, rfl⟩
    have hdeg : P.natDegree = n := by
      simpa [hS] using hPS
    exact putnam_2022_a2_negs_sq_le P hn hdeg negs hnegs
  have hbdd : BddAbove values := ⟨2 * n - 2, hupper⟩
  have hwitness_lower :
      2 * n - 2 ≤ negs (putnam_2022_a2_witness n ^ 2) :=
    putnam_2022_a2_witness_negs_ge hn negs hnegs
  have hle_sup : 2 * n - 2 ≤ sSup values :=
    hwitness_lower.trans <|
      le_csSup hbdd ⟨putnam_2022_a2_witness n, hWmem, rfl⟩
  have hsup_le : sSup values ≤ 2 * n - 2 := csSup_le hnonempty hupper
  simpa [values, putnam_2022_a2_solution] using le_antisymm hsup_le hle_sup
