import Mathlib

open Filter Topology
open Polynomial
open scoped BigOperators

abbrev putnam_2021_a6_solution : Prop := True
-- True

private lemma putnam_2021_a6_coeff_natDegree_eq_one {P : Polynomial ℤ}
    (hcoeff : ∀ n : ℕ, P.coeff n = 0 ∨ P.coeff n = 1) (hP0 : P ≠ 0) :
    P.coeff P.natDegree = 1 := by
  have htop_ne : P.coeff P.natDegree ≠ 0 := by
    simpa [Polynomial.coeff_natDegree] using (leadingCoeff_ne_zero.mpr hP0)
  rcases hcoeff P.natDegree with h0 | h1
  · exact False.elim (htop_ne h0)
  · exact h1

private lemma putnam_2021_a6_eval_one_pos {P : Polynomial ℤ}
    (hcoeff : ∀ n : ℕ, P.coeff n = 0 ∨ P.coeff n = 1) (hP0 : P ≠ 0) :
    0 < P.eval 1 := by
  let n := P.natDegree
  have htop : P.coeff n = 1 := by
    simpa [n] using putnam_2021_a6_coeff_natDegree_eq_one hcoeff hP0
  have hnonneg : ∀ i ∈ Finset.range (n + 1), 0 ≤ P.coeff i := by
    intro i hi
    rcases hcoeff i with h0 | h1
    · simp [h0]
    · simp [h1]
  have hle : P.coeff n ≤ ∑ i ∈ Finset.range (n + 1), P.coeff i := by
    exact Finset.single_le_sum hnonneg (by simp [n])
  have hsumpos : 0 < ∑ i ∈ Finset.range (n + 1), P.coeff i := by
    linarith
  rw [Polynomial.eval_eq_sum_range]
  simpa using hsumpos

private lemma putnam_2021_a6_inv_pow_mul_pow_eq {z : ℂ} (hz : z ≠ 0)
    {i n : ℕ} (hi : i ≤ n) :
    z ^ i * z⁻¹ ^ n = z⁻¹ ^ (n - i) := by
  calc
    z ^ i * z⁻¹ ^ n = z ^ i * (z ^ n)⁻¹ := by rw [inv_pow]
    _ = z ^ i * (z ^ i * z ^ (n - i))⁻¹ := by
      congr 1
      rw [← pow_add, Nat.add_sub_of_le hi]
    _ = (z ^ (n - i))⁻¹ := by field_simp [hz]
    _ = z⁻¹ ^ (n - i) := by rw [inv_pow]

private lemma putnam_2021_a6_reverse_root_sum {P : Polynomial ℤ} {z : ℂ}
    (hz0 : z ≠ 0) (hroot : (P.map (algebraMap ℤ ℂ)).eval z = 0) :
    (∑ k ∈ Finset.range (P.natDegree + 1),
      ((P.coeff (P.natDegree - k) : ℤ) : ℂ) * z⁻¹ ^ k) = 0 := by
  let n := P.natDegree
  have heval : (∑ i ∈ Finset.range (n + 1), ((P.coeff i : ℤ) : ℂ) * z ^ i) = 0 := by
    have hroot' : P.eval₂ (algebraMap ℤ ℂ) z = 0 := by
      simpa [Polynomial.eval_map] using hroot
    rw [Polynomial.eval₂_eq_sum_range] at hroot'
    simpa [n] using hroot'
  have hmul : (∑ i ∈ Finset.range (n + 1), ((P.coeff i : ℤ) : ℂ) * z ^ i) *
      z⁻¹ ^ n = 0 := by
    rw [heval, zero_mul]
  rw [Finset.sum_mul] at hmul
  have hsum1 : (∑ i ∈ Finset.range (n + 1), ((P.coeff i : ℤ) : ℂ) *
      z⁻¹ ^ (n - i)) = 0 := by
    rw [← hmul]
    refine Finset.sum_congr rfl ?_
    intro i hi
    have hi' : i ≤ n := by
      simpa [n] using Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [mul_assoc, putnam_2021_a6_inv_pow_mul_pow_eq hz0 hi']
  have hreflect := (Finset.sum_range_reflect
    (fun j => ((P.coeff j : ℤ) : ℂ) * z⁻¹ ^ (n - j)) (n + 1)).symm
  have hsum2 : (∑ k ∈ Finset.range (n + 1), ((P.coeff (n - k) : ℤ) : ℂ) *
      z⁻¹ ^ k) =
      (∑ i ∈ Finset.range (n + 1), ((P.coeff i : ℤ) : ℂ) * z⁻¹ ^ (n - i)) := by
    trans (∑ k ∈ Finset.range (n + 1),
      ((P.coeff ((n + 1) - 1 - k) : ℤ) : ℂ) *
        z⁻¹ ^ (n - ((n + 1) - 1 - k)))
    · refine Finset.sum_congr rfl ?_
      intro k hk
      have hk' : k ≤ n := by
        simpa [n] using Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hpow : n - (n - k) = k := by omega
      simp [hpow]
    · exact hreflect.symm
  rw [hsum2, hsum1]

private lemma putnam_2021_a6_sum_range_eq_first_two_add_Ico {α : Type*}
    [AddCommMonoid α] (f : ℕ → α) {n : ℕ} (hn : 1 ≤ n) :
    (∑ k ∈ Finset.range (n + 1), f k) =
      f 0 + f 1 + ∑ k ∈ Finset.Ico 2 (n + 1), f k := by
  have hsplit : Finset.range (n + 1) = insert 0 (insert 1 (Finset.Ico 2 (n + 1))) := by
    ext k
    simp
    omega
  rw [hsplit]
  rw [Finset.sum_insert]
  · rw [Finset.sum_insert]
    · simp [add_assoc]
    · simp
  · simp

private lemma putnam_2021_a6_sum_range_eq_first_three_add_Ico {α : Type*}
    [AddCommMonoid α] (f : ℕ → α) {n : ℕ} (hn : 2 ≤ n) :
    (∑ k ∈ Finset.range (n + 1), f k) =
      f 0 + f 1 + f 2 + ∑ k ∈ Finset.Ico 3 (n + 1), f k := by
  have hsplit :
      Finset.range (n + 1) = insert 0 (insert 1 (insert 2 (Finset.Ico 3 (n + 1)))) := by
    ext k
    simp
    omega
  rw [hsplit]
  rw [Finset.sum_insert]
  · rw [Finset.sum_insert]
    · rw [Finset.sum_insert]
      · simp [add_assoc]
      · simp
    · simp
  · simp

private lemma putnam_2021_a6_norm_one_add_coeff_inv_ge_one {a : ℤ}
    (ha : a = 0 ∨ a = 1) {z : ℂ} (hreinv : 0 ≤ (z⁻¹).re) :
    (1 : ℝ) ≤ ‖(1 : ℂ) + ((a : ℤ) : ℂ) * z⁻¹‖ := by
  rcases ha with rfl | rfl
  · simp
  · have hre : (1 : ℝ) ≤ ((1 : ℂ) + (((1 : ℤ) : ℂ) * z⁻¹)).re := by
      simpa [Complex.add_re] using add_le_add_left hreinv (1 : ℝ)
    exact le_trans hre (Complex.re_le_norm _)

private lemma putnam_2021_a6_norm_one_add_two_coeffs_ge_one {a b : ℤ}
    (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1) {w : ℂ}
    (hwre : 0 ≤ w.re) (hw2re : 0 ≤ (w ^ 2).re) :
    (1 : ℝ) ≤ ‖(1 : ℂ) + ((a : ℤ) : ℂ) * w + ((b : ℤ) : ℂ) * w ^ 2‖ := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · simp
  · have hre : (1 : ℝ) ≤
        ((1 : ℂ) + (((0 : ℤ) : ℂ) * w) + (((1 : ℤ) : ℂ) * w ^ 2)).re := by
      simpa [Complex.add_re] using add_le_add_left hw2re (1 : ℝ)
    exact le_trans hre (Complex.re_le_norm _)
  · have hre : (1 : ℝ) ≤
        ((1 : ℂ) + (((1 : ℤ) : ℂ) * w) + (((0 : ℤ) : ℂ) * w ^ 2)).re := by
      simpa [Complex.add_re] using add_le_add_left hwre (1 : ℝ)
    exact le_trans hre (Complex.re_le_norm _)
  · have hre : (1 : ℝ) ≤
        ((1 : ℂ) + (((1 : ℤ) : ℂ) * w) + (((1 : ℤ) : ℂ) * w ^ 2)).re := by
      have heq : ((1 : ℂ) + (((1 : ℤ) : ℂ) * w) +
          (((1 : ℤ) : ℂ) * w ^ 2)).re = 1 + w.re + (w ^ 2).re := by
        simp [Complex.add_re]
      rw [heq]
      nlinarith
    exact le_trans hre (Complex.re_le_norm _)

private lemma putnam_2021_a6_coeff_term_norm_le {c : ℤ} (hc : c = 0 ∨ c = 1)
    (w : ℂ) (k : ℕ) :
    ‖((c : ℤ) : ℂ) * w ^ k‖ ≤ ‖w‖ ^ k := by
  rcases hc with rfl | rfl
  · simp
  · simp

private lemma putnam_2021_a6_inv_sq_re_pos {z : ℂ} (hz : z ≠ 0)
    (hre : (3 / 2 : ℝ) ≤ z.re) (hrlt : ‖z‖ < 2) :
    0 < ((z⁻¹) ^ 2).re := by
  have hnormpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hnormSqpos : 0 < Complex.normSq z := by
    rwa [Complex.normSq_pos]
  rw [pow_two, Complex.mul_re, Complex.inv_re, Complex.inv_im]
  have hsq : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  have hdiff : 0 < z.re ^ 2 - z.im ^ 2 := by
    have hnormlt : ‖z‖ ^ 2 < 4 := by nlinarith [sq_pos_of_pos hnormpos]
    have hre2 : (9 / 4 : ℝ) ≤ z.re ^ 2 := by
      nlinarith [sq_nonneg (z.re - (3 / 2 : ℝ))]
    nlinarith [hsq, hnormlt, hre2]
  field_simp [hnormSqpos.ne']
  nlinarith [hdiff, hnormSqpos]

private lemma putnam_2021_a6_root_tail_two_bound {P : Polynomial ℤ}
    (hcoeff : ∀ n : ℕ, P.coeff n = 0 ∨ P.coeff n = 1)
    (hP0 : P ≠ 0) (hdeg2 : 2 ≤ P.natDegree) {z : ℂ}
    (hz0 : z ≠ 0) (hroot : (P.map (algebraMap ℤ ℂ)).eval z = 0)
    (hre : (3 / 2 : ℝ) ≤ z.re) :
    (1 : ℝ) ≤ ‖z⁻¹‖ ^ 2 / (1 - ‖z⁻¹‖) := by
  let n := P.natDegree
  let tail : ℂ := ∑ k ∈ Finset.Ico 2 (n + 1),
    ((P.coeff (n - k) : ℤ) : ℂ) * z⁻¹ ^ k
  have hn1 : 1 ≤ n := by omega
  have hrev := putnam_2021_a6_reverse_root_sum (P := P) (z := z) hz0 hroot
  have htop : P.coeff n = 1 := by
    simpa [n] using putnam_2021_a6_coeff_natDegree_eq_one hcoeff hP0
  have hsplit := putnam_2021_a6_sum_range_eq_first_two_add_Ico
    (fun k => ((P.coeff (n - k) : ℤ) : ℂ) * z⁻¹ ^ k) hn1
  have hsum : (1 : ℂ) + ((P.coeff (n - 1) : ℤ) : ℂ) * z⁻¹ + tail = 0 := by
    have hrevn : (∑ k ∈ Finset.range (n + 1),
        ((P.coeff (n - k) : ℤ) : ℂ) * z⁻¹ ^ k) = 0 := by
      simpa [n] using hrev
    rw [hsplit] at hrevn
    simpa [tail, htop, pow_one] using hrevn
  have hleft_eq : (1 : ℂ) + ((P.coeff (n - 1) : ℤ) : ℂ) * z⁻¹ = -tail :=
    eq_neg_of_add_eq_zero_left hsum
  have hreinv : 0 ≤ (z⁻¹).re := by
    rw [Complex.inv_re]
    exact div_nonneg (by linarith) (Complex.normSq_nonneg z)
  have hleft_norm :
      (1 : ℝ) ≤ ‖(1 : ℂ) + ((P.coeff (n - 1) : ℤ) : ℂ) * z⁻¹‖ :=
    putnam_2021_a6_norm_one_add_coeff_inv_ge_one (hcoeff (n - 1)) hreinv
  have htail_norm : (1 : ℝ) ≤ ‖tail‖ := by
    simpa [hleft_eq] using hleft_norm
  have htail_le_sum : ‖tail‖ ≤ ∑ k ∈ Finset.Ico 2 (n + 1), ‖z⁻¹‖ ^ k := by
    calc
      ‖tail‖ ≤ ∑ k ∈ Finset.Ico 2 (n + 1),
          ‖((P.coeff (n - k) : ℤ) : ℂ) * z⁻¹ ^ k‖ := by
        simpa [tail] using norm_sum_le (Finset.Ico 2 (n + 1))
          (fun k => ((P.coeff (n - k) : ℤ) : ℂ) * z⁻¹ ^ k)
      _ ≤ ∑ k ∈ Finset.Ico 2 (n + 1), ‖z⁻¹‖ ^ k := by
        exact Finset.sum_le_sum (fun k hk =>
          putnam_2021_a6_coeff_term_norm_le (hcoeff (n - k)) z⁻¹ k)
  have hgeom : ∑ k ∈ Finset.Ico 2 (n + 1), ‖z⁻¹‖ ^ k ≤
      ‖z⁻¹‖ ^ 2 / (1 - ‖z⁻¹‖) := by
    have hnormz_ge : (1 : ℝ) < ‖z‖ := by
      have : (3 / 2 : ℝ) ≤ ‖z‖ := le_trans hre (Complex.re_le_norm z)
      linarith
    have hinv_lt : ‖z⁻¹‖ < 1 := by
      rw [norm_inv]
      rw [inv_lt_one₀ (lt_trans zero_lt_one hnormz_ge)]
      exact hnormz_ge
    exact geom_sum_Ico_le_of_lt_one (x := ‖z⁻¹‖) (m := 2) (n := n + 1)
      (norm_nonneg _) hinv_lt
  exact le_trans htail_norm (le_trans htail_le_sum hgeom)

private lemma putnam_2021_a6_root_tail_three_bound {P : Polynomial ℤ}
    (hcoeff : ∀ n : ℕ, P.coeff n = 0 ∨ P.coeff n = 1)
    (hP0 : P ≠ 0) (hdeg2 : 2 ≤ P.natDegree) {z : ℂ}
    (hz0 : z ≠ 0) (hroot : (P.map (algebraMap ℤ ℂ)).eval z = 0)
    (hre : (3 / 2 : ℝ) ≤ z.re) (hrlt : ‖z‖ < 2) :
    (1 : ℝ) ≤ ‖z⁻¹‖ ^ 3 / (1 - ‖z⁻¹‖) := by
  let n := P.natDegree
  let w : ℂ := z⁻¹
  let tail : ℂ := ∑ k ∈ Finset.Ico 3 (n + 1),
    ((P.coeff (n - k) : ℤ) : ℂ) * w ^ k
  have hrev := putnam_2021_a6_reverse_root_sum (P := P) (z := z) hz0 hroot
  have htop : P.coeff n = 1 := by
    simpa [n] using putnam_2021_a6_coeff_natDegree_eq_one hcoeff hP0
  have hsplit := putnam_2021_a6_sum_range_eq_first_three_add_Ico
    (fun k => ((P.coeff (n - k) : ℤ) : ℂ) * w ^ k) hdeg2
  have hsum : (1 : ℂ) + ((P.coeff (n - 1) : ℤ) : ℂ) * w +
      ((P.coeff (n - 2) : ℤ) : ℂ) * w ^ 2 + tail = 0 := by
    have hrevn : (∑ k ∈ Finset.range (n + 1),
        ((P.coeff (n - k) : ℤ) : ℂ) * w ^ k) = 0 := by
      simpa [n, w] using hrev
    rw [hsplit] at hrevn
    simpa [tail, htop, w, pow_one, add_assoc] using hrevn
  have hsum' : ((1 : ℂ) + ((P.coeff (n - 1) : ℤ) : ℂ) * w +
      ((P.coeff (n - 2) : ℤ) : ℂ) * w ^ 2) + tail = 0 := by
    simpa [add_assoc] using hsum
  have hleft_eq : (1 : ℂ) + ((P.coeff (n - 1) : ℤ) : ℂ) * w +
      ((P.coeff (n - 2) : ℤ) : ℂ) * w ^ 2 = -tail :=
    eq_neg_of_add_eq_zero_left hsum'
  have hreinv : 0 ≤ w.re := by
    change 0 ≤ (z⁻¹).re
    rw [Complex.inv_re]
    exact div_nonneg (by linarith) (Complex.normSq_nonneg z)
  have hsqinv : 0 ≤ (w ^ 2).re := by
    simpa [w] using le_of_lt (putnam_2021_a6_inv_sq_re_pos hz0 hre hrlt)
  have hleft_norm : (1 : ℝ) ≤ ‖(1 : ℂ) + ((P.coeff (n - 1) : ℤ) : ℂ) * w +
      ((P.coeff (n - 2) : ℤ) : ℂ) * w ^ 2‖ :=
    putnam_2021_a6_norm_one_add_two_coeffs_ge_one
      (hcoeff (n - 1)) (hcoeff (n - 2)) hreinv hsqinv
  have htail_norm : (1 : ℝ) ≤ ‖tail‖ := by
    simpa [hleft_eq] using hleft_norm
  have htail_le_sum : ‖tail‖ ≤ ∑ k ∈ Finset.Ico 3 (n + 1), ‖w‖ ^ k := by
    calc
      ‖tail‖ ≤ ∑ k ∈ Finset.Ico 3 (n + 1),
          ‖((P.coeff (n - k) : ℤ) : ℂ) * w ^ k‖ := by
        simpa [tail] using norm_sum_le (Finset.Ico 3 (n + 1))
          (fun k => ((P.coeff (n - k) : ℤ) : ℂ) * w ^ k)
      _ ≤ ∑ k ∈ Finset.Ico 3 (n + 1), ‖w‖ ^ k := by
        exact Finset.sum_le_sum (fun k hk =>
          putnam_2021_a6_coeff_term_norm_le (hcoeff (n - k)) w k)
  have hgeom : ∑ k ∈ Finset.Ico 3 (n + 1), ‖w‖ ^ k ≤
      ‖w‖ ^ 3 / (1 - ‖w‖) := by
    have hnormz_ge : (1 : ℝ) < ‖z‖ := by
      have : (3 / 2 : ℝ) ≤ ‖z‖ := le_trans hre (Complex.re_le_norm z)
      linarith
    have hinv_lt : ‖w‖ < 1 := by
      change ‖z⁻¹‖ < 1
      rw [norm_inv]
      rw [inv_lt_one₀ (lt_trans zero_lt_one hnormz_ge)]
      exact hnormz_ge
    exact geom_sum_Ico_le_of_lt_one (x := ‖w‖) (m := 3) (n := n + 1)
      (norm_nonneg _) hinv_lt
  simpa [w] using le_trans htail_norm (le_trans htail_le_sum hgeom)

private lemma putnam_2021_a6_root_re_lt_three_halves {P : Polynomial ℤ}
    (hcoeff : ∀ n : ℕ, P.coeff n = 0 ∨ P.coeff n = 1)
    (hP0 : P ≠ 0) (hdeg2 : 2 ≤ P.natDegree) {z : ℂ}
    (hroot : (P.map (algebraMap ℤ ℂ)).eval z = 0) :
    z.re < (3 / 2 : ℝ) := by
  by_cases hz0 : z = 0
  · subst z
    norm_num
  · by_contra hnot
    have hre : (3 / 2 : ℝ) ≤ z.re := le_of_not_gt hnot
    have h2 := putnam_2021_a6_root_tail_two_bound hcoeff hP0 hdeg2 hz0 hroot hre
    have h2' : (1 : ℝ) ≤ ‖z‖⁻¹ ^ 2 / (1 - ‖z‖⁻¹) := by
      simpa [norm_inv] using h2
    have hrge : (3 / 2 : ℝ) ≤ ‖z‖ := le_trans hre (Complex.re_le_norm z)
    have hrlt : ‖z‖ < 2 := by
      have hrpos : 0 < ‖z‖ := by linarith
      have hrone : 1 < ‖z‖ := by linarith
      have h2'' : ‖z‖ ≤ 1 / (‖z‖ - 1) := by
        rw [le_div_iff₀ (by linarith)]
        field_simp [hrpos.ne'] at h2'
        exact h2'
      have hineq : ‖z‖ ^ 2 - ‖z‖ ≤ 1 := by
        have hm : ‖z‖ * (‖z‖ - 1) ≤ (1 / (‖z‖ - 1)) * (‖z‖ - 1) := by
          exact mul_le_mul_of_nonneg_right h2'' (by linarith)
        field_simp [sub_pos.mpr hrone] at hm
        nlinarith
      by_contra hnot2
      have hge : (2 : ℝ) ≤ ‖z‖ := le_of_not_gt hnot2
      have hgt : (1 : ℝ) < ‖z‖ ^ 2 - ‖z‖ := by
        nlinarith [sq_nonneg (‖z‖ - 2), hge]
      linarith
    have h3 := putnam_2021_a6_root_tail_three_bound hcoeff hP0 hdeg2 hz0 hroot hre hrlt
    have h3' : (1 : ℝ) ≤ ‖z‖⁻¹ ^ 3 / (1 - ‖z‖⁻¹) := by
      simpa [norm_inv] using h3
    have hrpos : 0 < ‖z‖ := by linarith
    have hrone : 1 < ‖z‖ := by linarith
    have h3'' : ‖z‖ ^ 2 ≤ 1 / (‖z‖ - 1) := by
      rw [le_div_iff₀ (by linarith)]
      field_simp [hrpos.ne'] at h3'
      exact h3'
    have hineq : ‖z‖ ^ 3 - ‖z‖ ^ 2 ≤ 1 := by
      have hm : ‖z‖ ^ 2 * (‖z‖ - 1) ≤ (1 / (‖z‖ - 1)) * (‖z‖ - 1) := by
        exact mul_le_mul_of_nonneg_right h3'' (by linarith)
      field_simp [sub_pos.mpr hrone] at hm
      nlinarith
    have hgt : 1 < ‖z‖ ^ 3 - ‖z‖ ^ 2 := by
      nlinarith [sq_nonneg (‖z‖ - (3 / 2 : ℝ)), hrge]
    linarith

private lemma putnam_2021_a6_norm_one_sub_lt_norm_two_sub {a : ℂ}
    (ha : a.re < (3 / 2 : ℝ)) :
    ‖(1 : ℂ) - a‖ < ‖(2 : ℂ) - a‖ := by
  have hsq : ‖(1 : ℂ) - a‖ ^ 2 < ‖(2 : ℂ) - a‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp [Complex.sub_re, Complex.sub_im]
    nlinarith
  exact (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private lemma putnam_2021_a6_complex_norm_multiset_prod (s : Multiset ℂ) :
    ‖s.prod‖ = (s.map fun z => ‖z‖).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [ih]

private lemma putnam_2021_a6_eval_map_int (Q : Polynomial ℤ) (x : ℤ) :
    (Q.map (algebraMap ℤ ℂ)).eval (x : ℂ) = ((Q.eval x : ℤ) : ℂ) := by
  rw [Polynomial.eval_map]
  simp

private lemma putnam_2021_a6_int_complex_norm_eq_natAbs (a : ℤ) :
    ‖(a : ℂ)‖ = (a.natAbs : ℝ) := by
  rw [Complex.norm_intCast, ← Int.cast_abs, ← Nat.cast_natAbs]

private lemma putnam_2021_a6_factor_eval_two_natAbs_gt_one
    {P Q R : Polynomial ℤ}
    (hcoeff : ∀ n : ℕ, P.coeff n = 0 ∨ P.coeff n = 1)
    (hP0 : P ≠ 0) (hdeg2 : 2 ≤ P.natDegree)
    (hP : P = Q * R) (hQdeg : Q.degree > 0) :
    1 < (Q.eval 2).natAbs := by
  let φ : ℤ →+* ℂ := algebraMap ℤ ℂ
  have hφinj : Function.Injective φ := RingHom.injective_int φ
  have hQ0 : Q ≠ 0 := by
    intro h
    rw [h] at hQdeg
    norm_num at hQdeg
  have hQmap0 : Q.map φ ≠ 0 := (Polynomial.map_ne_zero_iff hφinj).mpr hQ0
  have hQnatpos : 0 < Q.natDegree := Polynomial.natDegree_pos_iff_degree_pos.mpr hQdeg
  have hQmap_natpos : 0 < (Q.map φ).natDegree := by
    simpa [Polynomial.natDegree_map_eq_of_injective hφinj Q] using hQnatpos
  have hsplits : (Q.map φ).Splits := IsAlgClosed.splits (Q.map φ)
  have hroots_ne : (Q.map φ).roots ≠ 0 := by
    rw [← Multiset.card_pos]
    rw [← hsplits.natDegree_eq_card_roots]
    exact hQmap_natpos
  have hQdvdPmap : Q.map φ ∣ P.map φ := by
    refine ⟨R.map φ, ?_⟩
    simp [hP, Polynomial.map_mul, φ]
  have hroot_re : ∀ a ∈ (Q.map φ).roots, a.re < (3 / 2 : ℝ) := by
    intro a ha
    have hrootQ : (Q.map φ).eval a = 0 := (Polynomial.mem_roots hQmap0).mp ha
    rcases hQdvdPmap with ⟨S, hS⟩
    have hrootP : (P.map φ).eval a = 0 := by
      rw [hS, Polynomial.eval_mul, hrootQ, zero_mul]
    exact putnam_2021_a6_root_re_lt_three_halves hcoeff hP0 hdeg2 hrootP
  have hP_eval1_pos : 0 < P.eval 1 := putnam_2021_a6_eval_one_pos hcoeff hP0
  have hQeval1_ne : Q.eval 1 ≠ 0 := by
    intro hQ1
    have hP1 : P.eval 1 = Q.eval 1 * R.eval 1 := by
      rw [hP, Polynomial.eval_mul]
    rw [hP1, hQ1, zero_mul] at hP_eval1_pos
    linarith
  have hroot_not_one : ∀ a ∈ (Q.map φ).roots, a ≠ (1 : ℂ) := by
    intro a ha hone
    have hrootQ : (Q.map φ).eval a = 0 := (Polynomial.mem_roots hQmap0).mp ha
    have hrootQ1 : (Q.map φ).eval (1 : ℂ) = 0 := by
      simpa [hone] using hrootQ
    have hQ1cast : ((Q.eval 1 : ℤ) : ℂ) = 0 := by
      change (Q.map (algebraMap ℤ ℂ)).eval (1 : ℂ) = 0 at hrootQ1
      simpa [putnam_2021_a6_eval_map_int Q 1] using hrootQ1
    have hQ1 : Q.eval 1 = 0 := by exact_mod_cast hQ1cast
    exact hQeval1_ne hQ1
  have hprod_lt :
      ((Q.map φ).roots.map fun a => ‖(1 : ℂ) - a‖).prod <
        ((Q.map φ).roots.map fun a => ‖(2 : ℂ) - a‖).prod := by
    exact Multiset.prod_map_lt_prod_map hroots_ne
      (fun a => ‖(1 : ℂ) - a‖) (fun a => ‖(2 : ℂ) - a‖)
      (fun a ha => norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm (hroot_not_one a ha))))
      (fun a ha => putnam_2021_a6_norm_one_sub_lt_norm_two_sub (hroot_re a ha))
  have hnorm_eval_lt :
      ‖(Q.map φ).eval (1 : ℂ)‖ < ‖(Q.map φ).eval (2 : ℂ)‖ := by
    have h1 := hsplits.eval_eq_prod_roots (1 : ℂ)
    have h2 := hsplits.eval_eq_prod_roots (2 : ℂ)
    rw [h1, h2, norm_mul, norm_mul,
      putnam_2021_a6_complex_norm_multiset_prod,
      putnam_2021_a6_complex_norm_multiset_prod]
    simp only [Multiset.map_map]
    have hlcpos : 0 < ‖(Q.map φ).leadingCoeff‖ := by
      exact norm_pos_iff.mpr (leadingCoeff_ne_zero.mpr hQmap0)
    exact mul_lt_mul_of_pos_left hprod_lt hlcpos
  have hQeval1_norm : (1 : ℝ) ≤ ‖((Q.eval 1 : ℤ) : ℂ)‖ := by
    rw [putnam_2021_a6_int_complex_norm_eq_natAbs]
    exact_mod_cast Nat.succ_le_of_lt (Int.natAbs_pos.mpr hQeval1_ne)
  have hQeval2_norm_gt : (1 : ℝ) < ‖((Q.eval 2 : ℤ) : ℂ)‖ := by
    have hlt : ‖((Q.eval 1 : ℤ) : ℂ)‖ < ‖((Q.eval 2 : ℤ) : ℂ)‖ := by
      have hQ1map : (Q.map φ).eval (1 : ℂ) = ((Q.eval 1 : ℤ) : ℂ) := by
        change (Q.map (algebraMap ℤ ℂ)).eval (1 : ℂ) = ((Q.eval 1 : ℤ) : ℂ)
        simp
      have hQ2map : (Q.map φ).eval (2 : ℂ) = ((Q.eval 2 : ℤ) : ℂ) := by
        change (Q.map (algebraMap ℤ ℂ)).eval (2 : ℂ) = ((Q.eval 2 : ℤ) : ℂ)
        simpa using putnam_2021_a6_eval_map_int Q 2
      simpa [hQ1map, hQ2map] using hnorm_eval_lt
    exact lt_of_le_of_lt hQeval1_norm hlt
  rw [putnam_2021_a6_int_complex_norm_eq_natAbs] at hQeval2_norm_gt
  exact_mod_cast hQeval2_norm_gt
/--
Let $P(x)$ be a polynomial whose coefficients are all either $0$ or $1$. Suppose that $P(x)$ can be written as a product of two nonconstant polynomials with integer coefficients. Does it follow that $P(2)$ is a composite integer?
-/
theorem putnam_2021_a6 :
  (∀ P, (∀ n : ℕ, P.coeff n = 0 ∨ P.coeff n = 1) →
    (∃ Q R : Polynomial ℤ, Q.degree > 0 ∧ R.degree > 0 ∧ P = Q * R) →
    (P.eval 2 ≠ 0 ∧ P.eval 2 ≠ 1 ∧ ¬Prime (P.eval 2)))
  ↔ putnam_2021_a6_solution :=
by
  constructor
  · intro _
    trivial
  · intro _ P hcoeff hfactor
    rcases hfactor with ⟨Q, R, hQdeg, hRdeg, hP⟩
    have hQ0 : Q ≠ 0 := by
      intro h
      rw [h] at hQdeg
      norm_num at hQdeg
    have hR0 : R ≠ 0 := by
      intro h
      rw [h] at hRdeg
      norm_num at hRdeg
    have hP0 : P ≠ 0 := by
      rw [hP]
      exact mul_ne_zero hQ0 hR0
    have hQnatpos : 0 < Q.natDegree := Polynomial.natDegree_pos_iff_degree_pos.mpr hQdeg
    have hRnatpos : 0 < R.natDegree := Polynomial.natDegree_pos_iff_degree_pos.mpr hRdeg
    have hdeg2 : 2 ≤ P.natDegree := by
      have hnat : P.natDegree = Q.natDegree + R.natDegree := by
        rw [hP, Polynomial.natDegree_mul hQ0 hR0]
      omega
    have hQabs : 1 < (Q.eval 2).natAbs :=
      putnam_2021_a6_factor_eval_two_natAbs_gt_one hcoeff hP0 hdeg2 hP hQdeg
    have hRabs : 1 < (R.eval 2).natAbs := by
      apply putnam_2021_a6_factor_eval_two_natAbs_gt_one hcoeff hP0 hdeg2
      · rw [hP, mul_comm]
      · exact hRdeg
    have hPeval2 : P.eval 2 = Q.eval 2 * R.eval 2 := by
      rw [hP, Polynomial.eval_mul]
    have hPnatAbs : (P.eval 2).natAbs = (Q.eval 2).natAbs * (R.eval 2).natAbs := by
      rw [hPeval2, Int.natAbs_mul]
    have hPabs_gt_one : 1 < (P.eval 2).natAbs := by
      rw [hPnatAbs]
      nlinarith
    refine ⟨?_, ?_, ?_⟩
    · intro hzero
      rw [hzero] at hPabs_gt_one
      norm_num at hPabs_gt_one
    · intro hone
      rw [hone] at hPabs_gt_one
      norm_num at hPabs_gt_one
    · rw [Int.prime_iff_natAbs_prime, hPnatAbs]
      exact Nat.not_prime_mul (by omega) (by omega)
