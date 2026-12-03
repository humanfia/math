import Mathlib

open Nat Set Topology Filter

abbrev putnam_2002_a6_solution : Set ℕ := {2}
-- {2}

private def putnam_2002_a6_block (b d : ℕ) : Finset ℕ :=
  Finset.Icc (b ^ (d - 1)) (b ^ d - 1)

private lemma putnam_2002_a6_k_add_three_lt_two_pow_k_add_two (k : ℕ) :
    k + 3 < 2 ^ (k + 2) := by
  induction k with
  | zero => norm_num
  | succ k ih =>
      rw [show k + 1 + 2 = (k + 2) + 1 by omega, pow_succ]
      nlinarith

private lemma putnam_2002_a6_nat_lt_two_pow_pred {n : ℕ} (hn : 3 ≤ n) :
    n < 2 ^ (n - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  simpa [Nat.add_sub_cancel] using putnam_2002_a6_k_add_three_lt_two_pow_k_add_two k

private lemma putnam_2002_a6_digit_length_pos {b n : ℕ} (hn : n ≠ 0) :
    0 < (Nat.digits b n).length := by
  simpa [List.length_pos_iff] using (Nat.digits_ne_nil_iff_ne_zero.mpr hn)

private lemma putnam_2002_a6_digit_length_lt_self {b n : ℕ} (hb : 2 ≤ b) (hn : 3 ≤ n) :
    (Nat.digits b n).length < n := by
  have hb1 : 1 < b := by omega
  have hn0 : n ≠ 0 := by omega
  rw [Nat.digits_len b n hb1 hn0]
  have h2b : 2 ^ (n - 1) ≤ b ^ (n - 1) := Nat.pow_le_pow_left hb (n - 1)
  have hnlt : n < b ^ (n - 1) := (putnam_2002_a6_nat_lt_two_pow_pred hn).trans_le h2b
  have hlog : Nat.log b n < n - 1 := Nat.log_lt_of_lt_pow hn0 hnlt
  omega

private lemma putnam_2002_a6_digit_length_eq_of_mem_block {b d n : ℕ} (hb : 2 ≤ b)
    (hd : 1 ≤ d) (hnlo : b ^ (d - 1) ≤ n) (hnhi : n < b ^ d) :
    (Nat.digits b n).length = d := by
  have hb1 : 1 < b := by omega
  have hle : (Nat.digits b n).length ≤ d := (Nat.digits_length_le_iff hb1 n).2 hnhi
  have hlt : d - 1 < (Nat.digits b n).length := (Nat.lt_digits_length_iff hb1 n).2 hnlo
  omega

private lemma putnam_2002_a6_mem_block_of_digit_length {b d n : ℕ} (hb : 2 ≤ b)
    (hn : n ≠ 0) (hd : (Nat.digits b n).length = d) :
    b ^ (d - 1) ≤ n ∧ n < b ^ d := by
  have hb1 : 1 < b := by omega
  constructor
  · have hpos : 0 < d := by
      rw [← hd]
      exact putnam_2002_a6_digit_length_pos hn
    have hlt : d - 1 < (Nat.digits b n).length := by omega
    exact (Nat.lt_digits_length_iff hb1 n).1 hlt
  · have hle : (Nat.digits b n).length ≤ d := by rw [hd]
    exact (Nat.digits_length_le_iff hb1 n).1 hle

private lemma putnam_2002_a6_blocks_biUnion_eq {b k : ℕ} (hb : 2 ≤ b) :
    (Finset.Icc 1 k).biUnion (putnam_2002_a6_block b) = Finset.Icc 1 (b ^ k - 1) := by
  ext n
  simp only [Finset.mem_biUnion, Finset.mem_Icc, putnam_2002_a6_block]
  constructor
  · rintro ⟨d, ⟨_hd1, hdk⟩, hlow, hhigh⟩
    have hbpos : 0 < b := by omega
    have hnpos : 1 ≤ n := by
      exact (Nat.one_le_pow (d - 1) b hbpos).trans hlow
    have hpowle : b ^ d ≤ b ^ k := Nat.pow_le_pow_right hbpos hdk
    have hnle : n ≤ b ^ k - 1 := by omega
    exact ⟨hnpos, hnle⟩
  · intro hn
    rcases hn with ⟨hn1, hnk⟩
    have hn0 : n ≠ 0 := by omega
    let d := (Nat.digits b n).length
    refine ⟨d, ?_, ?_⟩
    · constructor
      · exact putnam_2002_a6_digit_length_pos hn0
      · have hb1 : 1 < b := by omega
        have hnklt : n < b ^ k := by
          have hpowpos : 0 < b ^ k := pow_pos (by omega : 0 < b) k
          omega
        exact (Nat.digits_length_le_iff hb1 n).2 hnklt
    · have hblock := putnam_2002_a6_mem_block_of_digit_length (b := b) (d := d) (n := n) hb hn0 rfl
      constructor
      · exact hblock.1
      · omega

private lemma putnam_2002_a6_blocks_pairwiseDisjoint {b k : ℕ} (hb : 2 ≤ b) :
    (↑(Finset.Icc 1 k) : Set ℕ).PairwiseDisjoint (putnam_2002_a6_block b) := by
  intro i hi j hj hij
  change Disjoint (putnam_2002_a6_block b i) (putnam_2002_a6_block b j)
  rw [Finset.disjoint_left]
  intro n hni hnj
  simp only [putnam_2002_a6_block, Finset.mem_Icc] at hni hnj
  have hi' : i ∈ Finset.Icc 1 k := hi
  have hj' : j ∈ Finset.Icc 1 k := hj
  rw [Finset.mem_Icc] at hi' hj'
  rcases hi' with ⟨hi1, _hik⟩
  rcases hj' with ⟨hj1, _hjk⟩
  have hbpos : 0 < b := by omega
  have hni_hi : n < b ^ i := by
    have hpowpos : 0 < b ^ i := pow_pos hbpos i
    omega
  have hnj_hi : n < b ^ j := by
    have hpowpos : 0 < b ^ j := pow_pos hbpos j
    omega
  have hleni := putnam_2002_a6_digit_length_eq_of_mem_block hb hi1 hni.1 hni_hi
  have hlenj := putnam_2002_a6_digit_length_eq_of_mem_block hb hj1 hnj.1 hnj_hi
  exact hij (hleni.symm.trans hlenj)

private lemma putnam_2002_a6_sum_blocks {b k : ℕ} (hb : 2 ≤ b) (g : ℕ → ℝ) :
    (∑ n ∈ Finset.Icc 1 (b ^ k - 1), g n) =
      ∑ d ∈ Finset.Icc 1 k, ∑ n ∈ putnam_2002_a6_block b d, g n := by
  rw [← putnam_2002_a6_blocks_biUnion_eq (b := b) (k := k) hb]
  exact Finset.sum_biUnion (putnam_2002_a6_blocks_pairwiseDisjoint (b := b) (k := k) hb)

private lemma putnam_2002_a6_f_pos
    (f : ℕ → ℕ → ℝ)
    (hf : ∀ b : ℕ, f b 1 = 1 ∧ f b 2 = 2 ∧ ∀ n ∈ Ici 3, f b n = n * f b (Nat.digits b n).length)
    {b n : ℕ} (hb : 2 ≤ b) (hn : 1 ≤ n) : 0 < f b n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
      rcases (hf b) with ⟨hf1, hf2, hfrec⟩
      cases n with
      | zero => omega
      | succ n =>
          cases n with
          | zero => simp [hf1]
          | succ n =>
              cases n with
              | zero => simp [hf2]
              | succ k =>
                  have hn3 : 3 ≤ Nat.succ (Nat.succ (Nat.succ k)) := by omega
                  have hlen_pos : 1 ≤ (Nat.digits b (Nat.succ (Nat.succ (Nat.succ k)))).length :=
                    putnam_2002_a6_digit_length_pos (by omega)
                  have hlen_lt :
                      (Nat.digits b (Nat.succ (Nat.succ (Nat.succ k)))).length <
                        Nat.succ (Nat.succ (Nat.succ k)) :=
                    putnam_2002_a6_digit_length_lt_self hb hn3
                  have hrec := hfrec (Nat.succ (Nat.succ (Nat.succ k))) (by simp [Set.mem_Ici, hn3])
                  rw [hrec]
                  exact mul_pos (by positivity) (ih _ hlen_lt hlen_pos)

private lemma putnam_2002_a6_term_nonneg
    (f : ℕ → ℕ → ℝ)
    (hf : ∀ b : ℕ, f b 1 = 1 ∧ f b 2 = 2 ∧ ∀ n ∈ Ici 3, f b n = n * f b (Nat.digits b n).length)
    {b n : ℕ} (hb : 2 ≤ b) (hn : 1 ≤ n) : 0 ≤ (1 : ℝ) / f b n := by
  exact (div_pos zero_lt_one (putnam_2002_a6_f_pos f hf hb hn)).le

private lemma putnam_2002_a6_term_eq_of_mem_block
    (f : ℕ → ℕ → ℝ)
    (hf : ∀ b : ℕ, f b 1 = 1 ∧ f b 2 = 2 ∧ ∀ n ∈ Ici 3, f b n = n * f b (Nat.digits b n).length)
    {b d n : ℕ} (hb : 2 ≤ b) (hd : 1 ≤ d)
    (hn : n ∈ putnam_2002_a6_block b d) (hn3 : 3 ≤ n) :
    (1 : ℝ) / f b n = ((1 : ℝ) / f b d) * ((1 : ℝ) / n) := by
  have hbpos : 0 < b := by omega
  simp only [putnam_2002_a6_block, Finset.mem_Icc] at hn
  have hnlt : n < b ^ d := by
    have hpowpos : 0 < b ^ d := pow_pos hbpos d
    omega
  have hlen : (Nat.digits b n).length = d := putnam_2002_a6_digit_length_eq_of_mem_block hb hd hn.1 hnlt
  have hrec := (hf b).2.2 n (by simpa [Set.mem_Ici] using hn3)
  have hnR : ((n : ℝ) ≠ 0) := by positivity
  rw [hrec, hlen]
  field_simp [hnR]

private lemma putnam_2002_a6_block_eq_Ico {b d : ℕ} (hb : 0 < b) :
    putnam_2002_a6_block b d = Finset.Ico (b ^ (d - 1)) (b ^ d) := by
  unfold putnam_2002_a6_block
  rw [← Finset.Ico_add_one_right_eq_Icc]
  congr
  exact Nat.sub_add_cancel (pow_pos hb d)

private lemma putnam_2002_a6_block_two_sum_le_five_six {d : ℕ} (hd : 3 ≤ d) :
    (∑ n ∈ putnam_2002_a6_block 2 d, (1 : ℝ) / n) ≤ 5 / 6 := by
  let r := 2 ^ (d - 2)
  have hrpos : 0 < r := by dsimp [r]; positivity
  have hpow1 : 2 ^ (d - 1) = 2 * r := by
    dsimp [r]
    rw [show d - 1 = d - 2 + 1 by omega, pow_succ]
    ring
  have hpowd : 2 ^ d = 4 * r := by
    dsimp [r]
    rw [show d = d - 2 + 2 by omega, pow_add]
    norm_num
    ring
  rw [putnam_2002_a6_block_eq_Ico (by norm_num : 0 < 2), hpow1, hpowd]
  have hsplit := Finset.sum_Ico_consecutive (fun n : ℕ => (1 : ℝ) / n)
      (show 2 * r ≤ 3 * r by nlinarith [hrpos])
      (show 3 * r ≤ 4 * r by nlinarith [hrpos])
  rw [← hsplit]
  have hleft : (∑ n ∈ Finset.Ico (2 * r) (3 * r), (1 : ℝ) / n) ≤ 1 / 2 := by
    calc
      (∑ n ∈ Finset.Ico (2 * r) (3 * r), (1 : ℝ) / n)
          ≤ (Finset.Ico (2 * r) (3 * r)).card • ((1 : ℝ) / (2 * r)) := by
              refine Finset.sum_le_card_nsmul _ _ _ ?_
              intro n hn
              rw [Finset.mem_Ico] at hn
              have hden : (0 : ℝ) < 2 * r := by positivity
              exact one_div_le_one_div_of_le hden (by exact_mod_cast hn.1)
      _ = 1 / 2 := by
              have hcard : (Finset.Ico (2 * r) (3 * r)).card = r := by
                rw [Nat.card_Ico]
                omega
              simp [hcard]
              field_simp [show (r : ℝ) ≠ 0 by positivity]
  have hright : (∑ n ∈ Finset.Ico (3 * r) (4 * r), (1 : ℝ) / n) ≤ 1 / 3 := by
    calc
      (∑ n ∈ Finset.Ico (3 * r) (4 * r), (1 : ℝ) / n)
          ≤ (Finset.Ico (3 * r) (4 * r)).card • ((1 : ℝ) / (3 * r)) := by
              refine Finset.sum_le_card_nsmul _ _ _ ?_
              intro n hn
              rw [Finset.mem_Ico] at hn
              have hden : (0 : ℝ) < 3 * r := by positivity
              exact one_div_le_one_div_of_le hden (by exact_mod_cast hn.1)
      _ = 1 / 3 := by
              have hcard : (Finset.Ico (3 * r) (4 * r)).card = r := by
                rw [Nat.card_Ico]
                omega
              simp [hcard]
              field_simp [show (r : ℝ) ≠ 0 by positivity]
  linarith

private lemma putnam_2002_a6_block_sum_ge_log {b d : ℕ} (hb : 3 ≤ b) (hd : 1 ≤ d) :
    Real.log (b : ℝ) ≤ ∑ n ∈ putnam_2002_a6_block b d, (1 : ℝ) / n := by
  let M := b ^ (d - 1)
  have hbpos : 0 < b := by omega
  have hMpos : 0 < M := by dsimp [M]; positivity
  have hpow : b ^ d = M * b := by
    dsimp [M]
    nth_rewrite 1 [show d = d - 1 + 1 by omega]
    rw [pow_succ]
  have hMle : M ≤ b ^ d := by
    rw [hpow]
    exact Nat.le_mul_of_pos_right M hbpos
  have hanti : AntitoneOn (fun x : ℝ => x⁻¹) (Set.Icc (M : ℝ) ((b ^ d : ℕ) : ℝ)) :=
    inv_antitoneOn_Icc_right (by exact_mod_cast hMpos)
  have hint := AntitoneOn.integral_le_sum_Ico hMle hanti
  have hint' :
      ∫ (x : ℝ) in (M : ℝ)..((b ^ d : ℕ) : ℝ), x⁻¹ ≤
        ∑ x ∈ Finset.Ico M (b ^ d), ((x : ℝ)⁻¹) := by
    simpa using hint
  have hratio : (((b ^ d : ℕ) : ℝ) / (M : ℝ)) = (b : ℝ) := by
    rw [hpow, Nat.cast_mul]
    field_simp [show (M : ℝ) ≠ 0 by positivity]
  have hintegral : ∫ (x : ℝ) in (M : ℝ)..((b ^ d : ℕ) : ℝ), x⁻¹ = Real.log (b : ℝ) := by
    rw [integral_inv]
    · rw [hratio]
    · intro h0
      rw [Set.mem_uIcc] at h0
      rcases h0 with h0 | h0 <;>
        nlinarith [show (0 : ℝ) < M by positivity,
          show (0 : ℝ) < ((b ^ d : ℕ) : ℝ) by positivity]
  calc
    Real.log (b : ℝ) = ∫ (x : ℝ) in (M : ℝ)..((b ^ d : ℕ) : ℝ), x⁻¹ := hintegral.symm
    _ ≤ ∑ x ∈ Finset.Ico M (b ^ d), ((x : ℝ)⁻¹) := hint'
    _ = ∑ n ∈ putnam_2002_a6_block b d, (1 : ℝ) / n := by
      rw [putnam_2002_a6_block_eq_Ico hbpos]
      simp [M, one_div]

private lemma putnam_2002_a6_one_lt_log_three : (1 : ℝ) < Real.log 3 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num : (0 : ℝ) < 3)]
  exact Real.exp_one_lt_three

private lemma putnam_2002_a6_sum_Icc_split_two {k : ℕ} (hk : 3 ≤ k) (B : ℕ → ℝ) :
    (∑ d ∈ Finset.Icc 1 k, B d) = B 1 + B 2 + ∑ d ∈ Finset.Icc 3 k, B d := by
  rw [← Finset.insert_Icc_add_one_left_eq_Icc (a := 1) (b := k) (by omega : 1 ≤ k)]
  rw [Finset.sum_insert]
  · change B 1 + (∑ x ∈ Finset.Icc 2 k, B x) =
      B 1 + B 2 + ∑ d ∈ Finset.Icc 3 k, B d
    rw [← Finset.insert_Icc_add_one_left_eq_Icc (a := 2) (b := k) (by omega : 2 ≤ k)]
    rw [Finset.sum_insert]
    · ring_nf
    · simp
  · simp

private lemma putnam_2002_a6_f_two_three
    (f : ℕ → ℕ → ℝ)
    (hf : ∀ b : ℕ, f b 1 = 1 ∧ f b 2 = 2 ∧ ∀ n ∈ Ici 3, f b n = n * f b (Nat.digits b n).length) :
    f 2 3 = 6 := by
  have hlen : (Nat.digits 2 3).length = 2 := by native_decide
  have hrec := (hf 2).2.2 3 (by simp [Set.mem_Ici])
  rw [hlen, (hf 2).2.1] at hrec
  norm_num at hrec
  exact hrec

private lemma putnam_2002_a6_base_two_initial_sum
    (f : ℕ → ℕ → ℝ)
    (hf : ∀ b : ℕ, f b 1 = 1 ∧ f b 2 = 2 ∧ ∀ n ∈ Ici 3, f b n = n * f b (Nat.digits b n).length) :
    (∑ n ∈ Finset.Icc 1 3, (1 : ℝ) / f 2 n) = 5 / 3 := by
  have h1 := (hf 2).1
  have h2 := (hf 2).2.1
  have h3 := putnam_2002_a6_f_two_three f hf
  rw [show Finset.Icc 1 3 = {1, 2, 3} by native_decide]
  simp [h1, h2, h3]
  norm_num

private lemma putnam_2002_a6_base_two_first_two_blocks
    (f : ℕ → ℕ → ℝ)
    (hf : ∀ b : ℕ, f b 1 = 1 ∧ f b 2 = 2 ∧ ∀ n ∈ Ici 3, f b n = n * f b (Nat.digits b n).length) :
    (∑ n ∈ putnam_2002_a6_block 2 1, (1 : ℝ) / f 2 n) +
      (∑ n ∈ putnam_2002_a6_block 2 2, (1 : ℝ) / f 2 n) = 5 / 3 := by
  have h1 := (hf 2).1
  have h2 := (hf 2).2.1
  have h3 := putnam_2002_a6_f_two_three f hf
  rw [show putnam_2002_a6_block 2 1 = {1} by native_decide]
  rw [show putnam_2002_a6_block 2 2 = {2, 3} by native_decide]
  simp [h1, h2, h3]
  norm_num

private lemma putnam_2002_a6_base_two_tail_block_le
    (f : ℕ → ℕ → ℝ)
    (hf : ∀ b : ℕ, f b 1 = 1 ∧ f b 2 = 2 ∧ ∀ n ∈ Ici 3, f b n = n * f b (Nat.digits b n).length)
    {d : ℕ} (hd : 3 ≤ d) :
    (∑ n ∈ putnam_2002_a6_block 2 d, (1 : ℝ) / f 2 n) ≤
      (5 / 6) * ((1 : ℝ) / f 2 d) := by
  have hblock :
      (∑ n ∈ putnam_2002_a6_block 2 d, (1 : ℝ) / f 2 n) =
        ((1 : ℝ) / f 2 d) * ∑ n ∈ putnam_2002_a6_block 2 d, (1 : ℝ) / n := by
    calc
      (∑ n ∈ putnam_2002_a6_block 2 d, (1 : ℝ) / f 2 n)
          = ∑ n ∈ putnam_2002_a6_block 2 d, ((1 : ℝ) / f 2 d) * ((1 : ℝ) / n) := by
              refine Finset.sum_congr rfl ?_
              intro n hn
              have hstart : 3 ≤ n := by
                simp only [putnam_2002_a6_block, Finset.mem_Icc] at hn
                have hpow : 4 ≤ 2 ^ (d - 1) := by
                  have hmono : 2 ^ (3 - 1) ≤ 2 ^ (d - 1) :=
                    Nat.pow_le_pow_right (by norm_num : 0 < 2) (by omega)
                  norm_num at hmono
                  exact hmono
                omega
              exact putnam_2002_a6_term_eq_of_mem_block f hf (by norm_num : 2 ≤ 2) (by omega : 1 ≤ d) hn hstart
      _ = ((1 : ℝ) / f 2 d) * ∑ n ∈ putnam_2002_a6_block 2 d, (1 : ℝ) / n := by
              rw [Finset.mul_sum]
  rw [hblock]
  have hterm_nonneg : 0 ≤ (1 : ℝ) / f 2 d :=
    putnam_2002_a6_term_nonneg f hf (by norm_num : 2 ≤ 2) (by omega : 1 ≤ d)
  have hH := putnam_2002_a6_block_two_sum_le_five_six hd
  nlinarith [mul_le_mul_of_nonneg_left hH hterm_nonneg]

private lemma putnam_2002_a6_base_two_power_bound
    (f : ℕ → ℕ → ℝ)
    (hf : ∀ b : ℕ, f b 1 = 1 ∧ f b 2 = 2 ∧ ∀ n ∈ Ici 3, f b n = n * f b (Nat.digits b n).length)
    (k : ℕ) :
    (∑ n ∈ Finset.Icc 1 (2 ^ k - 1), (1 : ℝ) / f 2 n) ≤ 10 := by
  by_cases hk : 3 ≤ k
  · let A : ℝ := ∑ n ∈ Finset.Icc 1 (2 ^ k - 1), (1 : ℝ) / f 2 n
    let B : ℕ → ℝ := fun d => ∑ n ∈ putnam_2002_a6_block 2 d, (1 : ℝ) / f 2 n
    have hdecomp :
        A = ∑ d ∈ Finset.Icc 1 k, B d := by
      dsimp [A, B]
      exact putnam_2002_a6_sum_blocks (b := 2) (k := k) (by norm_num : 2 ≤ 2)
        (fun n => (1 : ℝ) / f 2 n)
    have hsplit := putnam_2002_a6_sum_Icc_split_two hk B
    have hAeq :
        A = 5 / 3 + ∑ d ∈ Finset.Icc 3 k, B d := by
      rw [hdecomp, hsplit]
      have hfirst := putnam_2002_a6_base_two_first_two_blocks f hf
      dsimp [B] at hfirst ⊢
      rw [hfirst]
    have htail_le :
        (∑ d ∈ Finset.Icc 3 k, B d) ≤ (5 / 6) * A := by
      have htail_block :
          (∑ d ∈ Finset.Icc 3 k, B d) ≤
            ∑ d ∈ Finset.Icc 3 k, (5 / 6) * ((1 : ℝ) / f 2 d) := by
        refine Finset.sum_le_sum ?_
        intro d hd
        rw [Finset.mem_Icc] at hd
        dsimp [B]
        exact putnam_2002_a6_base_two_tail_block_le f hf hd.1
      have htail_terms :
          (∑ d ∈ Finset.Icc 3 k, (1 : ℝ) / f 2 d) ≤ A := by
        have hsub : Finset.Icc 3 k ⊆ Finset.Icc 1 (2 ^ k - 1) := by
          intro d hd
          rw [Finset.mem_Icc] at hd ⊢
          have hklt : k < 2 ^ k := Nat.lt_two_pow_self
          have hk_le : k ≤ 2 ^ k - 1 := by
            have hpowpos : 0 < 2 ^ k := pow_pos (by norm_num : 0 < 2) k
            omega
          exact ⟨by omega, hd.2.trans hk_le⟩
        have hsum :
            (∑ d ∈ Finset.Icc 3 k, (1 : ℝ) / f 2 d) ≤
              ∑ d ∈ Finset.Icc 1 (2 ^ k - 1), (1 : ℝ) / f 2 d :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (f := fun d : ℕ => (1 : ℝ) / f 2 d)
            (s := Finset.Icc 3 k) (t := Finset.Icc 1 (2 ^ k - 1)) hsub ?_
        · dsimp [A]
          exact hsum
        · intro n hn _hnot
          rw [Finset.mem_Icc] at hn
          exact putnam_2002_a6_term_nonneg f hf (by norm_num : 2 ≤ 2) hn.1
      calc
        (∑ d ∈ Finset.Icc 3 k, B d)
            ≤ ∑ d ∈ Finset.Icc 3 k, (5 / 6) * ((1 : ℝ) / f 2 d) := htail_block
        _ = (5 / 6) * ∑ d ∈ Finset.Icc 3 k, (1 : ℝ) / f 2 d := by
            rw [Finset.mul_sum]
        _ ≤ (5 / 6) * A := by
            exact mul_le_mul_of_nonneg_left htail_terms (by norm_num)
    have hcontract : A ≤ 5 / 3 + (5 / 6) * A := by
      calc
        A = 5 / 3 + ∑ d ∈ Finset.Icc 3 k, B d := hAeq
        _ ≤ 5 / 3 + (5 / 6) * A := by
          simpa [add_comm, add_left_comm, add_assoc] using add_le_add_left htail_le (5 / 3)
    have : A ≤ 10 := by nlinarith
    simpa [A] using this
  · have hk2 : k ≤ 2 := by omega
    have hsub : Finset.Icc 1 (2 ^ k - 1) ⊆ Finset.Icc 1 3 := by
      intro n hn
      rw [Finset.mem_Icc] at hn ⊢
      have hle3 : 2 ^ k - 1 ≤ 3 := by
        interval_cases k <;> norm_num
      exact ⟨hn.1, hn.2.trans hle3⟩
    have hsum_le :
        (∑ n ∈ Finset.Icc 1 (2 ^ k - 1), (1 : ℝ) / f 2 n) ≤
          ∑ n ∈ Finset.Icc 1 3, (1 : ℝ) / f 2 n := by
      refine Finset.sum_le_sum_of_subset_of_nonneg hsub ?_
      intro n hn _hnot
      rw [Finset.mem_Icc] at hn
      exact putnam_2002_a6_term_nonneg f hf (by norm_num : 2 ≤ 2) hn.1
    calc
      (∑ n ∈ Finset.Icc 1 (2 ^ k - 1), (1 : ℝ) / f 2 n)
          ≤ ∑ n ∈ Finset.Icc 1 3, (1 : ℝ) / f 2 n := hsum_le
      _ = 5 / 3 := putnam_2002_a6_base_two_initial_sum f hf
      _ ≤ 10 := by norm_num

private lemma putnam_2002_a6_partial_mono
    (f : ℕ → ℕ → ℝ)
    (hf : ∀ b : ℕ, f b 1 = 1 ∧ f b 2 = 2 ∧ ∀ n ∈ Ici 3, f b n = n * f b (Nat.digits b n).length)
    {b : ℕ} (hb : 2 ≤ b) :
    Monotone (fun m : ℕ => ∑ n ∈ Finset.Icc 1 m, (1 : ℝ) / f b n) := by
  intro m n hmn
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
  · intro x hx
    rw [Finset.mem_Icc] at hx ⊢
    exact ⟨hx.1, hx.2.trans hmn⟩
  · intro x hx _hnot
    rw [Finset.mem_Icc] at hx
    exact putnam_2002_a6_term_nonneg f hf hb hx.1

private lemma putnam_2002_a6_base_two_partial_bound
    (f : ℕ → ℕ → ℝ)
    (hf : ∀ b : ℕ, f b 1 = 1 ∧ f b 2 = 2 ∧ ∀ n ∈ Ici 3, f b n = n * f b (Nat.digits b n).length)
    (m : ℕ) :
    (∑ n ∈ Finset.Icc 1 m, (1 : ℝ) / f 2 n) ≤ 10 := by
  let k := m + 1
  have hm_le : m ≤ 2 ^ k - 1 := by
    have hm_lt : m < 2 ^ k := by
      have hsucc : m + 1 < 2 ^ (m + 1) := Nat.lt_two_pow_self
      dsimp [k]
      omega
    have hpowpos : 0 < 2 ^ k := pow_pos (by norm_num : 0 < 2) k
    omega
  have hsub : Finset.Icc 1 m ⊆ Finset.Icc 1 (2 ^ k - 1) := by
    intro n hn
    rw [Finset.mem_Icc] at hn ⊢
    exact ⟨hn.1, hn.2.trans hm_le⟩
  have hsum_le :
      (∑ n ∈ Finset.Icc 1 m, (1 : ℝ) / f 2 n) ≤
        ∑ n ∈ Finset.Icc 1 (2 ^ k - 1), (1 : ℝ) / f 2 n := by
    refine Finset.sum_le_sum_of_subset_of_nonneg hsub ?_
    intro n hn _hnot
    rw [Finset.mem_Icc] at hn
    exact putnam_2002_a6_term_nonneg f hf (by norm_num : 2 ≤ 2) hn.1
  exact hsum_le.trans (putnam_2002_a6_base_two_power_bound f hf k)

private lemma putnam_2002_a6_base_two_converges
    (f : ℕ → ℕ → ℝ)
    (hf : ∀ b : ℕ, f b 1 = 1 ∧ f b 2 = 2 ∧ ∀ n ∈ Ici 3, f b n = n * f b (Nat.digits b n).length) :
    ∃ L : ℝ, Tendsto (fun m : ℕ => ∑ n ∈ Finset.Icc 1 m, (1 : ℝ) / f 2 n) atTop (𝓝 L) := by
  let P : ℕ → ℝ := fun m => ∑ n ∈ Finset.Icc 1 m, (1 : ℝ) / f 2 n
  have hmono : Monotone P := putnam_2002_a6_partial_mono f hf (by norm_num : 2 ≤ 2)
  have hbdd : BddAbove (range P) := by
    refine ⟨10, ?_⟩
    rintro y ⟨m, rfl⟩
    exact putnam_2002_a6_base_two_partial_bound f hf m
  exact ⟨⨆ m, P m, tendsto_atTop_ciSup hmono hbdd⟩

private lemma putnam_2002_a6_block_sum_eq_scaled
    (f : ℕ → ℕ → ℝ)
    (hf : ∀ b : ℕ, f b 1 = 1 ∧ f b 2 = 2 ∧ ∀ n ∈ Ici 3, f b n = n * f b (Nat.digits b n).length)
    {b d : ℕ} (hb : 3 ≤ b) (hd : 2 ≤ d) :
    (∑ n ∈ putnam_2002_a6_block b d, (1 : ℝ) / f b n) =
      ((1 : ℝ) / f b d) * ∑ n ∈ putnam_2002_a6_block b d, (1 : ℝ) / n := by
  have hb2 : 2 ≤ b := by omega
  calc
    (∑ n ∈ putnam_2002_a6_block b d, (1 : ℝ) / f b n)
        = ∑ n ∈ putnam_2002_a6_block b d, ((1 : ℝ) / f b d) * ((1 : ℝ) / n) := by
            refine Finset.sum_congr rfl ?_
            intro n hn
            have hstart : 3 ≤ n := by
              simp only [putnam_2002_a6_block, Finset.mem_Icc] at hn
              have hbpow : b ≤ b ^ (d - 1) := by
                have hdpos : 0 < d - 1 := by omega
                calc
                  b = b ^ 1 := by simp
                  _ ≤ b ^ (d - 1) := Nat.pow_le_pow_right (by omega : 0 < b) hdpos
              omega
            exact putnam_2002_a6_term_eq_of_mem_block f hf hb2 (by omega : 1 ≤ d) hn hstart
    _ = ((1 : ℝ) / f b d) * ∑ n ∈ putnam_2002_a6_block b d, (1 : ℝ) / n := by
            rw [Finset.mul_sum]

private lemma putnam_2002_a6_log_base_ge_one {b : ℕ} (hb : 3 ≤ b) :
    (1 : ℝ) ≤ Real.log b := by
  exact (putnam_2002_a6_one_lt_log_three.le).trans
    (Real.log_le_log (by norm_num : (0 : ℝ) < 3) (by exact_mod_cast hb))

private lemma putnam_2002_a6_block_one_ge_term
    (f : ℕ → ℕ → ℝ)
    (hf : ∀ b : ℕ, f b 1 = 1 ∧ f b 2 = 2 ∧ ∀ n ∈ Ici 3, f b n = n * f b (Nat.digits b n).length)
    {b : ℕ} (hb : 3 ≤ b) :
    (1 : ℝ) / f b 1 ≤ ∑ n ∈ putnam_2002_a6_block b 1, (1 : ℝ) / f b n := by
  have hsub : ({1} : Finset ℕ) ⊆ putnam_2002_a6_block b 1 := by
    intro n hn
    rw [Finset.mem_singleton] at hn
    subst n
    simp [putnam_2002_a6_block]
    omega
  have hsum :=
    Finset.sum_le_sum_of_subset_of_nonneg
      (f := fun n : ℕ => (1 : ℝ) / f b n) (s := ({1} : Finset ℕ))
      (t := putnam_2002_a6_block b 1) hsub ?_
  · simpa using hsum
  · intro n hn _hnot
    simp only [putnam_2002_a6_block, Finset.mem_Icc] at hn
    exact putnam_2002_a6_term_nonneg f hf (by omega : 2 ≤ b) hn.1

private lemma putnam_2002_a6_block_ge_term
    (f : ℕ → ℕ → ℝ)
    (hf : ∀ b : ℕ, f b 1 = 1 ∧ f b 2 = 2 ∧ ∀ n ∈ Ici 3, f b n = n * f b (Nat.digits b n).length)
    {b d : ℕ} (hb : 3 ≤ b) (hd : 2 ≤ d) :
    (1 : ℝ) / f b d ≤ ∑ n ∈ putnam_2002_a6_block b d, (1 : ℝ) / f b n := by
  have hscaled := putnam_2002_a6_block_sum_eq_scaled f hf hb hd
  have hterm_nonneg : 0 ≤ (1 : ℝ) / f b d :=
    putnam_2002_a6_term_nonneg f hf (by omega : 2 ≤ b) (by omega : 1 ≤ d)
  have hHge_log := putnam_2002_a6_block_sum_ge_log hb (by omega : 1 ≤ d)
  have hlog_ge : (1 : ℝ) ≤ Real.log b := putnam_2002_a6_log_base_ge_one hb
  rw [hscaled]
  calc
    (1 : ℝ) / f b d = 1 * ((1 : ℝ) / f b d) := by ring
    _ ≤ (∑ n ∈ putnam_2002_a6_block b d, (1 : ℝ) / n) * ((1 : ℝ) / f b d) := by
      exact mul_le_mul_of_nonneg_right (hlog_ge.trans hHge_log) hterm_nonneg
    _ = ((1 : ℝ) / f b d) * ∑ n ∈ putnam_2002_a6_block b d, (1 : ℝ) / n := by ring

private lemma putnam_2002_a6_block_two_gap
    (f : ℕ → ℕ → ℝ)
    (hf : ∀ b : ℕ, f b 1 = 1 ∧ f b 2 = 2 ∧ ∀ n ∈ Ici 3, f b n = n * f b (Nat.digits b n).length)
    {b : ℕ} (hb : 3 ≤ b) :
    (1 : ℝ) / f b 2 + (Real.log 3 - 1) / 2 ≤
      ∑ n ∈ putnam_2002_a6_block b 2, (1 : ℝ) / f b n := by
  have hscaled := putnam_2002_a6_block_sum_eq_scaled f hf hb (by norm_num : 2 ≤ 2)
  have hT2 : (1 : ℝ) / f b 2 = 1 / 2 := by rw [(hf b).2.1]
  have hHge_log := putnam_2002_a6_block_sum_ge_log hb (by norm_num : 1 ≤ 2)
  have hlog_mono : Real.log 3 ≤ Real.log (b : ℝ) :=
    Real.log_le_log (by norm_num : (0 : ℝ) < 3) (by exact_mod_cast hb)
  rw [hscaled, hT2]
  have hmain : (1 / 2 : ℝ) * Real.log 3 ≤
      (1 / 2 : ℝ) * ∑ n ∈ putnam_2002_a6_block b 2, (1 : ℝ) / n := by
    exact mul_le_mul_of_nonneg_left (hlog_mono.trans hHge_log) (by norm_num)
  nlinarith

private lemma putnam_2002_a6_regrouping_gap
    (f : ℕ → ℕ → ℝ)
    (hf : ∀ b : ℕ, f b 1 = 1 ∧ f b 2 = 2 ∧ ∀ n ∈ Ici 3, f b n = n * f b (Nat.digits b n).length)
    {b K : ℕ} (hb : 3 ≤ b) (hK : 3 ≤ K) :
    (∑ n ∈ Finset.Icc 1 K, (1 : ℝ) / f b n) + (Real.log 3 - 1) / 2 ≤
      ∑ n ∈ Finset.Icc 1 (b ^ K - 1), (1 : ℝ) / f b n := by
  let T : ℕ → ℝ := fun d => (1 : ℝ) / f b d
  let B : ℕ → ℝ := fun d => ∑ n ∈ putnam_2002_a6_block b d, (1 : ℝ) / f b n
  have hdecomp :
      (∑ n ∈ Finset.Icc 1 (b ^ K - 1), (1 : ℝ) / f b n) =
        ∑ d ∈ Finset.Icc 1 K, B d := by
    dsimp [B]
    exact putnam_2002_a6_sum_blocks (b := b) (k := K) (by omega : 2 ≤ b)
      (fun n => (1 : ℝ) / f b n)
  have hsplitB := putnam_2002_a6_sum_Icc_split_two hK B
  have hsplitT := putnam_2002_a6_sum_Icc_split_two hK T
  rw [hdecomp, hsplitB, hsplitT]
  have h1 : T 1 ≤ B 1 := by
    dsimp [T, B]
    exact putnam_2002_a6_block_one_ge_term f hf hb
  have h2 : T 2 + (Real.log 3 - 1) / 2 ≤ B 2 := by
    dsimp [T, B]
    exact putnam_2002_a6_block_two_gap f hf hb
  have htail : (∑ d ∈ Finset.Icc 3 K, T d) ≤ ∑ d ∈ Finset.Icc 3 K, B d := by
    refine Finset.sum_le_sum ?_
    intro d hd
    rw [Finset.mem_Icc] at hd
    dsimp [T, B]
    exact putnam_2002_a6_block_ge_term f hf hb (by omega : 2 ≤ d)
  nlinarith

private lemma putnam_2002_a6_not_converges_of_base_ge_three
    (f : ℕ → ℕ → ℝ)
    (hf : ∀ b : ℕ, f b 1 = 1 ∧ f b 2 = 2 ∧ ∀ n ∈ Ici 3, f b n = n * f b (Nat.digits b n).length)
    {b : ℕ} (hb : 3 ≤ b) :
    ¬ ∃ L : ℝ, Tendsto (fun m : ℕ => ∑ n ∈ Finset.Icc 1 m, (1 : ℝ) / f b n) atTop (𝓝 L) := by
  rintro ⟨L, hL⟩
  let P : ℕ → ℝ := fun m => ∑ n ∈ Finset.Icc 1 m, (1 : ℝ) / f b n
  let eps : ℝ := (Real.log 3 - 1) / 2
  have heps_pos : 0 < eps := by
    dsimp [eps]
    nlinarith [putnam_2002_a6_one_lt_log_three]
  have hg_atTop : Tendsto (fun k : ℕ => b ^ (k + 3) - 1) atTop atTop := by
    refine Filter.tendsto_atTop_mono (fun k => ?_) tendsto_id
    have hlt : k < b ^ (k + 3) := by
      have htwo : k < 2 ^ k := Nat.lt_two_pow_self
      have h2b : 2 ^ k ≤ b ^ k := Nat.pow_le_pow_left (by omega : 2 ≤ b) k
      have hmono : b ^ k ≤ b ^ (k + 3) := Nat.pow_le_pow_right (by omega : 0 < b) (by omega)
      exact htwo.trans_le (h2b.trans hmono)
    have hpowpos : 0 < b ^ (k + 3) := pow_pos (by omega : 0 < b) (k + 3)
    change k ≤ b ^ (k + 3) - 1
    omega
  have hpow :
      Tendsto (fun k : ℕ => P (b ^ (k + 3) - 1)) atTop (𝓝 L) := by
    exact hL.comp hg_atTop
  have hshift :
      Tendsto (fun k : ℕ => P (k + 3)) atTop (𝓝 L) := by
    exact hL.comp (Filter.tendsto_add_atTop_nat 3)
  have hdiff :
      Tendsto (fun k : ℕ => P (b ^ (k + 3) - 1) - P (k + 3)) atTop (𝓝 0) := by
    simpa using hpow.sub hshift
  have hevent :
      ∀ᶠ k : ℕ in atTop, P (b ^ (k + 3) - 1) - P (k + 3) < eps :=
    hdiff.eventually (Iio_mem_nhds heps_pos)
  rw [eventually_atTop] at hevent
  rcases hevent with ⟨N, hN⟩
  have hlt := hN N le_rfl
  have hgap := putnam_2002_a6_regrouping_gap f hf (b := b) (K := N + 3) hb (by omega : 3 ≤ N + 3)
  dsimp [P] at hgap hlt
  have hgap' : eps ≤
      (∑ n ∈ Finset.Icc 1 (b ^ (N + 3) - 1), (1 : ℝ) / f b n) -
        ∑ n ∈ Finset.Icc 1 (N + 3), (1 : ℝ) / f b n := by
    dsimp [eps] at hgap ⊢
    linarith
  dsimp [eps] at hlt hgap'
  linarith
/--
Fix an integer $b \geq 2$. Let $f(1) = 1$, $f(2) = 2$, and for each
$n \geq 3$, define $f(n) = n f(d)$, where $d$ is the number of
base-$b$ digits of $n$. For which values of $b$ does
\[
\sum_{n=1}^\infty \frac{1}{f(n)}
\]
converge?
-/
theorem putnam_2002_a6
(f : ℕ → ℕ → ℝ)
(hf : ∀ b : ℕ, f b 1 = 1 ∧ f b 2 = 2 ∧ ∀ n ∈ Ici 3, f b n = n * f b (Nat.digits b n).length)
: {b ∈ Ici 2 | ∃ L : ℝ, Tendsto (fun m : ℕ => ∑ n ∈ Finset.Icc 1 m, 1/(f b n)) atTop (𝓝 L)} = putnam_2002_a6_solution :=
by
  ext b
  constructor
  · rintro ⟨hb2, hconv⟩
    have hb_eq : b = 2 := by
      by_contra hb_ne
      have hb3 : 3 ≤ b := by
        rw [Set.mem_Ici] at hb2
        omega
      exact putnam_2002_a6_not_converges_of_base_ge_three f hf hb3 hconv
    simp [putnam_2002_a6_solution, hb_eq]
  · intro hb
    have hb_eq : b = 2 := by
      simpa [putnam_2002_a6_solution] using hb
    subst b
    exact ⟨by simp [Set.mem_Ici], putnam_2002_a6_base_two_converges f hf⟩
