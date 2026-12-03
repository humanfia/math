import Mathlib

open RingHom Set Nat Filter Topology

noncomputable section

private noncomputable def putnam_1977_b3_F (x : ℝ) : ℝ :=
  if x > 1 / 2 then 2 * x - 1 else 2 * x

private noncomputable def putnam_1977_b3_T : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ :=
  fun (a, b, c) => (putnam_1977_b3_F a, putnam_1977_b3_F b, putnam_1977_b3_F c)

private abbrev putnam_1977_b3_R : ℝ := LiouvilleNumber.remainder (8 : ℝ) 1

private noncomputable abbrev putnam_1977_b3_a : ℝ :=
  (4 / 7 : ℝ) - 2 * putnam_1977_b3_R

private noncomputable abbrev putnam_1977_b3_b : ℝ :=
  (2 / 7 : ℝ) - putnam_1977_b3_R

private noncomputable abbrev putnam_1977_b3_c : ℝ :=
  (1 / 7 : ℝ) + 3 * putnam_1977_b3_R

private def putnam_1977_b3_swapIndex (n : ℕ) : ℕ := (n + 2)! - 1

private def putnam_1977_b3_swap (k : ℕ) : Prop :=
  ∃ n : ℕ, k = putnam_1977_b3_swapIndex n

private noncomputable def putnam_1977_b3_sparseTerm (k : ℕ) : ℝ := by
  classical
  exact if putnam_1977_b3_swap k then 1 / (8 : ℝ) ^ (k + 1) else 0

private noncomputable def putnam_1977_b3_baseTerm (k : ℕ) : ℝ :=
  1 / (8 : ℝ) ^ (k + 1)

private noncomputable def putnam_1977_b3_dA (k : ℕ) : Fin 8 := by
  classical
  exact if putnam_1977_b3_swap k then (2 : Fin 8) else (4 : Fin 8)

private noncomputable def putnam_1977_b3_dB (k : ℕ) : Fin 8 := by
  classical
  exact if putnam_1977_b3_swap k then (1 : Fin 8) else (2 : Fin 8)

private noncomputable def putnam_1977_b3_dC (k : ℕ) : Fin 8 := by
  classical
  exact if putnam_1977_b3_swap k then (4 : Fin 8) else (1 : Fin 8)

private def putnam_1977_b3_goodDigits (d : ℕ → Fin 8) : Prop :=
  ∀ k, d k = (1 : Fin 8) ∨ d k = (2 : Fin 8) ∨ d k = (4 : Fin 8)

private lemma putnam_1977_b3_swapIndex_injective :
    Function.Injective putnam_1977_b3_swapIndex := by
  intro m n h
  have hmpos : 0 < (m + 2)! := Nat.factorial_pos _
  have hnpos : 0 < (n + 2)! := Nat.factorial_pos _
  have hpred : (m + 2)! - 1 = (n + 2)! - 1 := by
    simpa [putnam_1977_b3_swapIndex] using h
  have hfac : (m + 2)! = (n + 2)! := Nat.sub_one_cancel hmpos hnpos hpred
  have hmn : m + 2 = n + 2 :=
    (Nat.factorial_inj (by omega : 1 < m + 2)).mp hfac
  omega

private lemma putnam_1977_b3_swap_swapIndex (n : ℕ) :
    putnam_1977_b3_swap (putnam_1977_b3_swapIndex n) := ⟨n, rfl⟩

private lemma putnam_1977_b3_swapIndex_add_one (n : ℕ) :
    putnam_1977_b3_swapIndex n + 1 = (n + 2)! := by
  have hpos : 0 < (n + 2)! := Nat.factorial_pos _
  simp [putnam_1977_b3_swapIndex, Nat.sub_add_cancel (Nat.succ_le_of_lt hpos)]

private lemma putnam_1977_b3_hasSum_sparse :
    HasSum putnam_1977_b3_sparseTerm putnam_1977_b3_R := by
  have hzero : ∀ k ∉ Set.range putnam_1977_b3_swapIndex,
      putnam_1977_b3_sparseTerm k = 0 := by
    intro k hk
    classical
    have hnot : ¬ putnam_1977_b3_swap k := by
      rintro ⟨n, hn⟩
      exact hk ⟨n, hn.symm⟩
    simp [putnam_1977_b3_sparseTerm, hnot]
  have hcomp : HasSum (putnam_1977_b3_sparseTerm ∘ putnam_1977_b3_swapIndex)
      putnam_1977_b3_R := by
    have hs := (LiouvilleNumber.remainder_summable (m := (8 : ℝ))
      (by norm_num : (1 : ℝ) < 8) 1).hasSum
    simpa [putnam_1977_b3_R, LiouvilleNumber.remainder, putnam_1977_b3_sparseTerm,
      putnam_1977_b3_swapIndex_add_one, Function.comp_def,
      putnam_1977_b3_swap_swapIndex] using hs
  exact (putnam_1977_b3_swapIndex_injective.hasSum_iff hzero).mp hcomp

private lemma putnam_1977_b3_hasSum_base :
    HasSum putnam_1977_b3_baseTerm (1 / 7 : ℝ) := by
  have hgeom : HasSum (fun k : ℕ => ((1 : ℝ) / 8) * ((1 : ℝ) / 8) ^ k)
      ((1 / 8 : ℝ) * (1 - (1 / 8 : ℝ))⁻¹) := by
    exact (hasSum_geometric_of_lt_one
      (by norm_num : 0 ≤ (1 / 8 : ℝ))
      (by norm_num : (1 / 8 : ℝ) < 1)).mul_left (1 / 8 : ℝ)
  convert hgeom using 1
  · ext k
    simp [putnam_1977_b3_baseTerm, pow_succ, div_eq_mul_inv, mul_comm]
  · norm_num

private lemma putnam_1977_b3_R_eq :
    putnam_1977_b3_R = liouvilleNumber (8 : ℝ) - (1 / 4 : ℝ) := by
  have h := LiouvilleNumber.partialSum_add_remainder
    (m := (8 : ℝ)) (by norm_num : (1 : ℝ) < 8) 1
  norm_num [putnam_1977_b3_R, LiouvilleNumber.partialSum] at h ⊢
  linarith

private lemma putnam_1977_b3_R_irrational : Irrational putnam_1977_b3_R := by
  have hL : Irrational (liouvilleNumber (8 : ℝ)) :=
    (liouville_liouvilleNumber (m := 8) (by norm_num)).irrational
  rw [putnam_1977_b3_R_eq]
  simpa using hL.sub_ratCast (1 / 4 : ℚ)

private lemma putnam_1977_b3_R_pos : 0 < putnam_1977_b3_R := by
  exact LiouvilleNumber.remainder_pos (m := (8 : ℝ))
    (by norm_num : (1 : ℝ) < 8) 1

private lemma putnam_1977_b3_R_lt : putnam_1977_b3_R < (1 / 8 : ℝ) := by
  simpa [putnam_1977_b3_R] using
    (LiouvilleNumber.remainder_lt (m := (8 : ℝ)) 1
      (by norm_num : (2 : ℝ) ≤ 8))

private lemma putnam_1977_b3_a_irrational : Irrational putnam_1977_b3_a := by
  have h2 : Irrational ((2 : ℚ) * putnam_1977_b3_R) :=
    putnam_1977_b3_R_irrational.ratCast_mul (by norm_num : (2 : ℚ) ≠ 0)
  simpa [putnam_1977_b3_a, sub_eq_add_neg, mul_comm, mul_left_comm, mul_assoc]
    using h2.ratCast_sub (4 / 7 : ℚ)

private lemma putnam_1977_b3_b_irrational : Irrational putnam_1977_b3_b := by
  simpa [putnam_1977_b3_b] using
    putnam_1977_b3_R_irrational.ratCast_sub (2 / 7 : ℚ)

private lemma putnam_1977_b3_c_irrational : Irrational putnam_1977_b3_c := by
  have h3 : Irrational ((3 : ℚ) * putnam_1977_b3_R) :=
    putnam_1977_b3_R_irrational.ratCast_mul (by norm_num : (3 : ℚ) ≠ 0)
  simpa [putnam_1977_b3_c, mul_comm, mul_left_comm, mul_assoc]
    using h3.ratCast_add (1 / 7 : ℚ)

private lemma putnam_1977_b3_a_pos : 0 < putnam_1977_b3_a := by
  have h := putnam_1977_b3_R_lt
  simp [putnam_1977_b3_a]
  linarith

private lemma putnam_1977_b3_b_pos : 0 < putnam_1977_b3_b := by
  have h := putnam_1977_b3_R_lt
  simp [putnam_1977_b3_b]
  linarith

private lemma putnam_1977_b3_c_pos : 0 < putnam_1977_b3_c := by
  have h := putnam_1977_b3_R_pos
  simp [putnam_1977_b3_c]
  linarith

private lemma putnam_1977_b3_sum : putnam_1977_b3_a + putnam_1977_b3_b +
    putnam_1977_b3_c = 1 := by
  simp [putnam_1977_b3_a, putnam_1977_b3_b, putnam_1977_b3_c]
  ring

private lemma putnam_1977_b3_dA_good : putnam_1977_b3_goodDigits putnam_1977_b3_dA := by
  intro k
  classical
  by_cases h : putnam_1977_b3_swap k <;> simp [putnam_1977_b3_dA, h]

private lemma putnam_1977_b3_dB_good : putnam_1977_b3_goodDigits putnam_1977_b3_dB := by
  intro k
  classical
  by_cases h : putnam_1977_b3_swap k <;> simp [putnam_1977_b3_dB, h]

private lemma putnam_1977_b3_dC_good : putnam_1977_b3_goodDigits putnam_1977_b3_dC := by
  intro k
  classical
  by_cases h : putnam_1977_b3_swap k <;> simp [putnam_1977_b3_dC, h]

private lemma putnam_1977_b3_dA_term (k : ℕ) :
    Real.ofDigitsTerm putnam_1977_b3_dA k =
      4 * putnam_1977_b3_baseTerm k - 2 * putnam_1977_b3_sparseTerm k := by
  classical
  by_cases h : putnam_1977_b3_swap k
  · simp [Real.ofDigitsTerm, putnam_1977_b3_dA, putnam_1977_b3_sparseTerm,
      putnam_1977_b3_baseTerm, h]
    ring_nf
  · simp [Real.ofDigitsTerm, putnam_1977_b3_dA, putnam_1977_b3_sparseTerm,
      putnam_1977_b3_baseTerm, h]

private lemma putnam_1977_b3_dB_term (k : ℕ) :
    Real.ofDigitsTerm putnam_1977_b3_dB k =
      2 * putnam_1977_b3_baseTerm k - putnam_1977_b3_sparseTerm k := by
  classical
  by_cases h : putnam_1977_b3_swap k
  · simp [Real.ofDigitsTerm, putnam_1977_b3_dB, putnam_1977_b3_sparseTerm,
      putnam_1977_b3_baseTerm, h]
    ring_nf
  · simp [Real.ofDigitsTerm, putnam_1977_b3_dB, putnam_1977_b3_sparseTerm,
      putnam_1977_b3_baseTerm, h]

private lemma putnam_1977_b3_dC_term (k : ℕ) :
    Real.ofDigitsTerm putnam_1977_b3_dC k =
      putnam_1977_b3_baseTerm k + 3 * putnam_1977_b3_sparseTerm k := by
  classical
  by_cases h : putnam_1977_b3_swap k
  · simp [Real.ofDigitsTerm, putnam_1977_b3_dC, putnam_1977_b3_sparseTerm,
      putnam_1977_b3_baseTerm, h]
    ring_nf
  · simp [Real.ofDigitsTerm, putnam_1977_b3_dC, putnam_1977_b3_sparseTerm,
      putnam_1977_b3_baseTerm, h]

private lemma putnam_1977_b3_a_ofDigits :
    putnam_1977_b3_a = Real.ofDigits putnam_1977_b3_dA := by
  have hsum : HasSum (fun k => Real.ofDigitsTerm putnam_1977_b3_dA k)
      ((4 : ℝ) * (1 / 7) - 2 * putnam_1977_b3_R) := by
    convert (putnam_1977_b3_hasSum_base.mul_left (4 : ℝ)).sub
      (putnam_1977_b3_hasSum_sparse.mul_left (2 : ℝ)) using 1
    ext k
    rw [putnam_1977_b3_dA_term]
  rw [Real.ofDigits, hsum.tsum_eq]
  simp [putnam_1977_b3_a]
  ring_nf

private lemma putnam_1977_b3_b_ofDigits :
    putnam_1977_b3_b = Real.ofDigits putnam_1977_b3_dB := by
  have hsum : HasSum (fun k => Real.ofDigitsTerm putnam_1977_b3_dB k)
      ((2 : ℝ) * (1 / 7) - putnam_1977_b3_R) := by
    convert (putnam_1977_b3_hasSum_base.mul_left (2 : ℝ)).sub
      putnam_1977_b3_hasSum_sparse using 1
    ext k
    rw [putnam_1977_b3_dB_term]
  rw [Real.ofDigits, hsum.tsum_eq]
  simp [putnam_1977_b3_b]
  ring_nf

private lemma putnam_1977_b3_c_ofDigits :
    putnam_1977_b3_c = Real.ofDigits putnam_1977_b3_dC := by
  have hsum : HasSum (fun k => Real.ofDigitsTerm putnam_1977_b3_dC k)
      ((1 / 7 : ℝ) + 3 * putnam_1977_b3_R) := by
    convert putnam_1977_b3_hasSum_base.add
      (putnam_1977_b3_hasSum_sparse.mul_left (3 : ℝ)) using 1
    ext k
    rw [putnam_1977_b3_dC_term]
  rw [Real.ofDigits, hsum.tsum_eq]

private lemma putnam_1977_b3_ofDigits_pos_of_digit_pos {d : ℕ → Fin 8}
    (h : 0 < (d 0).val) : 0 < Real.ofDigits d := by
  rw [Real.ofDigits_eq_sum_add_ofDigits d 1]
  simp only [Finset.range_one, Finset.sum_singleton, Real.ofDigitsTerm, pow_one]
  apply add_pos_of_pos_of_nonneg
  · have hd : 0 < ((d 0 : ℕ) : ℝ) := by exact_mod_cast h
    exact mul_pos hd (by norm_num)
  · exact mul_nonneg (by norm_num) (Real.ofDigits_nonneg _)

private lemma putnam_1977_b3_ofDigits_pos_of_good {d : ℕ → Fin 8}
    (hd : putnam_1977_b3_goodDigits d) : 0 < Real.ofDigits d := by
  apply putnam_1977_b3_ofDigits_pos_of_digit_pos
  rcases hd 0 with h | h | h <;> rw [h] <;> norm_num

private lemma putnam_1977_b3_gt_half_of_first_four {d : ℕ → Fin 8}
    (hd : putnam_1977_b3_goodDigits d) (h : d 0 = (4 : Fin 8)) :
    1 / 2 < Real.ofDigits d := by
  rw [Real.ofDigits_eq_sum_add_ofDigits d 1]
  simp only [Finset.range_one, Finset.sum_singleton, Real.ofDigitsTerm, h, pow_one]
  have htail : 0 < Real.ofDigits (fun i => d (i + 1)) :=
    putnam_1977_b3_ofDigits_pos_of_good (fun k => hd (k + 1))
  norm_num
  nlinarith [htail]

private lemma putnam_1977_b3_F_gt_half_of_first_two {d : ℕ → Fin 8}
    (hd : putnam_1977_b3_goodDigits d) (h : d 0 = (2 : Fin 8)) :
    1 / 2 < putnam_1977_b3_F (Real.ofDigits d) := by
  rw [Real.ofDigits_eq_sum_add_ofDigits d 1]
  simp only [Finset.range_one, Finset.sum_singleton, Real.ofDigitsTerm, h, pow_one]
  set t := Real.ofDigits (fun i => d (i + 1))
  have htpos : 0 < t := putnam_1977_b3_ofDigits_pos_of_good (fun k => hd (k + 1))
  have htle : t ≤ 1 := Real.ofDigits_le_one _
  norm_num
  have hif : ¬ ((2 : ℝ)⁻¹ < (4 : ℝ)⁻¹ + (8 : ℝ)⁻¹ * t) := by
    norm_num
    linarith
  simp [putnam_1977_b3_F, hif]
  nlinarith [htpos]

private lemma putnam_1977_b3_FF_gt_half_of_first_one {d : ℕ → Fin 8}
    (hd : putnam_1977_b3_goodDigits d) (h : d 0 = (1 : Fin 8)) :
    1 / 2 < putnam_1977_b3_F (putnam_1977_b3_F (Real.ofDigits d)) := by
  rw [Real.ofDigits_eq_sum_add_ofDigits d 1]
  simp only [Finset.range_one, Finset.sum_singleton, Real.ofDigitsTerm, h, pow_one]
  set t := Real.ofDigits (fun i => d (i + 1))
  have htpos : 0 < t := putnam_1977_b3_ofDigits_pos_of_good (fun k => hd (k + 1))
  have htle : t ≤ 1 := Real.ofDigits_le_one _
  norm_num
  have hif1 : ¬ ((2 : ℝ)⁻¹ < (8 : ℝ)⁻¹ + (8 : ℝ)⁻¹ * t) := by
    norm_num
    linarith
  have hif2 : ¬ ((2 : ℝ)⁻¹ < 2 * ((8 : ℝ)⁻¹ + (8 : ℝ)⁻¹ * t)) := by
    norm_num
    linarith
  simp [putnam_1977_b3_F, hif1, hif2]
  nlinarith [htpos]

private lemma putnam_1977_b3_FFF_shift {d : ℕ → Fin 8}
    (hd : putnam_1977_b3_goodDigits d) :
    putnam_1977_b3_F (putnam_1977_b3_F (putnam_1977_b3_F (Real.ofDigits d))) =
      Real.ofDigits (fun i => d (i + 1)) := by
  rcases hd 0 with h1 | h2 | h4
  · rw [Real.ofDigits_eq_sum_add_ofDigits d 1]
    simp only [Finset.range_one, Finset.sum_singleton, Real.ofDigitsTerm, h1, pow_one]
    set t := Real.ofDigits (fun i => d (i + 1))
    have htpos : 0 < t := putnam_1977_b3_ofDigits_pos_of_good (fun k => hd (k + 1))
    have htle : t ≤ 1 := Real.ofDigits_le_one _
    norm_num
    have hif1 : ¬ ((2 : ℝ)⁻¹ < (8 : ℝ)⁻¹ + (8 : ℝ)⁻¹ * t) := by
      norm_num
      linarith
    have hif2 : ¬ ((2 : ℝ)⁻¹ < 2 * ((8 : ℝ)⁻¹ + (8 : ℝ)⁻¹ * t)) := by
      norm_num
      linarith
    have hif3 : (2 : ℝ)⁻¹ < 2 * (2 * ((8 : ℝ)⁻¹ + (8 : ℝ)⁻¹ * t)) := by
      norm_num
      linarith
    simp [putnam_1977_b3_F, hif1, hif2, hif3]
    ring_nf
  · rw [Real.ofDigits_eq_sum_add_ofDigits d 1]
    simp only [Finset.range_one, Finset.sum_singleton, Real.ofDigitsTerm, h2, pow_one]
    set t := Real.ofDigits (fun i => d (i + 1))
    have htpos : 0 < t := putnam_1977_b3_ofDigits_pos_of_good (fun k => hd (k + 1))
    have htle : t ≤ 1 := Real.ofDigits_le_one _
    norm_num
    have hif1 : ¬ ((2 : ℝ)⁻¹ < (4 : ℝ)⁻¹ + (8 : ℝ)⁻¹ * t) := by
      norm_num
      linarith
    have hif2 : (2 : ℝ)⁻¹ < 2 * ((4 : ℝ)⁻¹ + (8 : ℝ)⁻¹ * t) := by
      norm_num
      linarith
    have hif3 : ¬ (1 / 2 < t * (1 / 2)) := by nlinarith
    simp [putnam_1977_b3_F, hif1, hif2]
    ring_nf
    rw [if_neg hif3]
  · rw [Real.ofDigits_eq_sum_add_ofDigits d 1]
    simp only [Finset.range_one, Finset.sum_singleton, Real.ofDigitsTerm, h4, pow_one]
    set t := Real.ofDigits (fun i => d (i + 1))
    have htpos : 0 < t := putnam_1977_b3_ofDigits_pos_of_good (fun k => hd (k + 1))
    have htle : t ≤ 1 := Real.ofDigits_le_one _
    norm_num
    have hif1 : (2 : ℝ)⁻¹ < (2 : ℝ)⁻¹ + (8 : ℝ)⁻¹ * t := by
      norm_num
      linarith
    have hif2 : ¬ ((2 : ℝ)⁻¹ < 2 * ((2 : ℝ)⁻¹ + (8 : ℝ)⁻¹ * t) - 1) := by
      norm_num
      linarith
    have hif3 : ¬ (1 / 2 < t * (1 / 2)) := by nlinarith
    simp [putnam_1977_b3_F, hif1, hif2]
    ring_nf
    rw [if_neg hif3]

private lemma putnam_1977_b3_iterate_three_mul_shift {d : ℕ → Fin 8}
    (hd : putnam_1977_b3_goodDigits d) (n : ℕ) :
    (putnam_1977_b3_F^[3 * n]) (Real.ofDigits d) =
      Real.ofDigits (fun i => d (i + n)) := by
  induction n generalizing d with
  | zero =>
      simp
  | succ n ih =>
      rw [Nat.mul_succ, Function.iterate_add_apply]
      have h3 : (putnam_1977_b3_F^[3]) (Real.ofDigits d) =
          Real.ofDigits (fun i => d (i + 1)) := by
        simpa [Function.iterate_succ_apply] using
          (putnam_1977_b3_FFF_shift (d := d) hd)
      rw [h3]
      simpa [Nat.add_assoc] using
        (ih (d := fun i => d (i + 1)) (fun k => hd (k + 1)))

private lemma putnam_1977_b3_iterate_T (a b c : ℝ) (n : ℕ) :
    (putnam_1977_b3_T^[n]) (a, b, c) =
      ((putnam_1977_b3_F^[n]) a, (putnam_1977_b3_F^[n]) b,
        (putnam_1977_b3_F^[n]) c) := by
  induction n generalizing a b c with
  | zero =>
      simp
  | succ n ih =>
      rw [Function.iterate_succ_apply]
      simp [putnam_1977_b3_T, ih]

private lemma putnam_1977_b3_block_digit (k : ℕ) {digit : Fin 8}
    (hdigit : digit = (1 : Fin 8) ∨ digit = (2 : Fin 8) ∨ digit = (4 : Fin 8)) :
    putnam_1977_b3_dA k = digit ∨
      putnam_1977_b3_dB k = digit ∨
      putnam_1977_b3_dC k = digit := by
  classical
  rcases hdigit with rfl | rfl | rfl <;>
    by_cases h : putnam_1977_b3_swap k <;>
      simp [putnam_1977_b3_dA, putnam_1977_b3_dB, putnam_1977_b3_dC, h]

private lemma putnam_1977_b3_iterate_gt_half_of_four {d : ℕ → Fin 8} {x : ℝ}
    (hd : putnam_1977_b3_goodDigits d) (hx : x = Real.ofDigits d) {q : ℕ}
    (h : d q = (4 : Fin 8)) :
    1 / 2 < (putnam_1977_b3_F^[3 * q]) x := by
  rw [hx, putnam_1977_b3_iterate_three_mul_shift hd q]
  exact putnam_1977_b3_gt_half_of_first_four (fun k => hd (k + q)) (by simpa using h)

private lemma putnam_1977_b3_iterate_gt_half_of_two {d : ℕ → Fin 8} {x : ℝ}
    (hd : putnam_1977_b3_goodDigits d) (hx : x = Real.ofDigits d) {q : ℕ}
    (h : d q = (2 : Fin 8)) :
    1 / 2 < (putnam_1977_b3_F^[3 * q + 1]) x := by
  rw [show 3 * q + 1 = 1 + 3 * q by omega, Function.iterate_add_apply, hx]
  rw [putnam_1977_b3_iterate_three_mul_shift hd q]
  exact putnam_1977_b3_F_gt_half_of_first_two (fun k => hd (k + q)) (by simpa using h)

private lemma putnam_1977_b3_iterate_gt_half_of_one {d : ℕ → Fin 8} {x : ℝ}
    (hd : putnam_1977_b3_goodDigits d) (hx : x = Real.ofDigits d) {q : ℕ}
    (h : d q = (1 : Fin 8)) :
    1 / 2 < (putnam_1977_b3_F^[3 * q + 2]) x := by
  rw [show 3 * q + 2 = 2 + 3 * q by omega, Function.iterate_add_apply, hx]
  rw [putnam_1977_b3_iterate_three_mul_shift hd q]
  simpa [Function.iterate_succ_apply] using
    putnam_1977_b3_FF_gt_half_of_first_one (fun k => hd (k + q)) (by simpa using h)

private lemma putnam_1977_b3_iterate_gt_half (n : ℕ) :
    1 / 2 < (putnam_1977_b3_F^[n]) putnam_1977_b3_a ∨
      1 / 2 < (putnam_1977_b3_F^[n]) putnam_1977_b3_b ∨
      1 / 2 < (putnam_1977_b3_F^[n]) putnam_1977_b3_c := by
  let q := n / 3
  let r := n % 3
  have hr : r < 3 := by
    dsimp [r]
    exact Nat.mod_lt _ (by norm_num)
  have hn : n = 3 * q + r := by
    dsimp [q, r]
    omega
  rw [hn]
  interval_cases r
  · rcases putnam_1977_b3_block_digit q (digit := (4 : Fin 8)) (by simp) with hA | hB | hC
    · left
      simpa using putnam_1977_b3_iterate_gt_half_of_four
        putnam_1977_b3_dA_good putnam_1977_b3_a_ofDigits hA
    · right; left
      simpa using putnam_1977_b3_iterate_gt_half_of_four
        putnam_1977_b3_dB_good putnam_1977_b3_b_ofDigits hB
    · right; right
      simpa using putnam_1977_b3_iterate_gt_half_of_four
        putnam_1977_b3_dC_good putnam_1977_b3_c_ofDigits hC
  · rcases putnam_1977_b3_block_digit q (digit := (2 : Fin 8)) (by simp) with hA | hB | hC
    · left
      exact putnam_1977_b3_iterate_gt_half_of_two
        putnam_1977_b3_dA_good putnam_1977_b3_a_ofDigits hA
    · right; left
      exact putnam_1977_b3_iterate_gt_half_of_two
        putnam_1977_b3_dB_good putnam_1977_b3_b_ofDigits hB
    · right; right
      exact putnam_1977_b3_iterate_gt_half_of_two
        putnam_1977_b3_dC_good putnam_1977_b3_c_ofDigits hC
  · rcases putnam_1977_b3_block_digit q (digit := (1 : Fin 8)) (by simp) with hA | hB | hC
    · left
      exact putnam_1977_b3_iterate_gt_half_of_one
        putnam_1977_b3_dA_good putnam_1977_b3_a_ofDigits hA
    · right; left
      exact putnam_1977_b3_iterate_gt_half_of_one
        putnam_1977_b3_dB_good putnam_1977_b3_b_ofDigits hB
    · right; right
      exact putnam_1977_b3_iterate_gt_half_of_one
        putnam_1977_b3_dC_good putnam_1977_b3_c_ofDigits hC

abbrev putnam_1977_b3_solution : Prop := False
-- False
/--
An ordered triple $(a, b, c)$ of positive irrational numbers with $a + b + c = 1$ is considered $\textit{balanced}$ if all three elements are less than $\frac{1}{2}$. If a triple is not balanced, we can perform a ``balancing act'' $B$ defined by $B(a, b, c) = (f(a), f(b), f(c))$, where $f(x) = 2x - 1$ if $x > 1/2$ and $f(x) = 2x$ otherwise. Will finitely many iterations of this balancing act always eventually produce a balanced triple?
-/
theorem putnam_1977_b3
(P balanced: ℝ × ℝ × ℝ → Prop)
(B : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ)
(hP : P = fun (a, b, c) => Irrational a ∧ Irrational b ∧ Irrational c ∧ a > 0 ∧ b > 0 ∧ c > 0 ∧ a + b + c = 1)
(hbalanced : balanced = fun (a, b, c) => a < 1/2 ∧ b < 1/2 ∧ c < 1/2)
(hB : B = fun (a, b, c) => (ite (a > 1/2) (2*a - 1) (2*a), ite (b > 1/2) (2*b - 1) (2*b), ite (c > 1/2) (2*c - 1) (2*c)))
: (∀ t : ℝ × ℝ × ℝ, P t → ∃ n : ℕ, balanced (B^[n] t)) ↔ putnam_1977_b3_solution :=
by
  subst P
  subst balanced
  subst B
  constructor
  · intro h
    have hP :
        Irrational putnam_1977_b3_a ∧ Irrational putnam_1977_b3_b ∧
          Irrational putnam_1977_b3_c ∧ putnam_1977_b3_a > 0 ∧
          putnam_1977_b3_b > 0 ∧ putnam_1977_b3_c > 0 ∧
          putnam_1977_b3_a + putnam_1977_b3_b + putnam_1977_b3_c = 1 := by
      exact ⟨putnam_1977_b3_a_irrational, putnam_1977_b3_b_irrational,
        putnam_1977_b3_c_irrational, putnam_1977_b3_a_pos, putnam_1977_b3_b_pos,
        putnam_1977_b3_c_pos, putnam_1977_b3_sum⟩
    rcases h (putnam_1977_b3_a, putnam_1977_b3_b, putnam_1977_b3_c) hP with
      ⟨n, hn⟩
    change ((putnam_1977_b3_T^[n])
        (putnam_1977_b3_a, putnam_1977_b3_b, putnam_1977_b3_c)).1 < 1 / 2 ∧
      ((putnam_1977_b3_T^[n])
        (putnam_1977_b3_a, putnam_1977_b3_b, putnam_1977_b3_c)).2.1 < 1 / 2 ∧
      ((putnam_1977_b3_T^[n])
        (putnam_1977_b3_a, putnam_1977_b3_b, putnam_1977_b3_c)).2.2 < 1 / 2 at hn
    rw [putnam_1977_b3_iterate_T] at hn
    rcases putnam_1977_b3_iterate_gt_half n with ha | hb | hc
    · linarith [hn.1, ha]
    · linarith [hn.2.1, hb]
    · linarith [hn.2.2, hc]
  · intro hfalse
    exact False.elim hfalse
