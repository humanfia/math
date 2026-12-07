import Submission.Port.RealIrreducible
import Submission.Obl.localized_attachment_neutral_data.CubicBounds

open Set Function
open scoped ComplexConjugate BigOperators
open LeanEval.ComplexAnalysis Submission.Seed.Mandelbar
open Submission.Obl.nonsymmetric_parabolic_five_witness

namespace Submission.Obl.localized_attachment_neutral_data

lemma jet_slope_norm_product (c p : ℂ) (n : ℕ) :
    ‖(jet c p n).a‖ = ∏ j ∈ Finset.range n, (2 * ‖(Tantibar c)^[j] p‖) := by
  induction n with
  | zero => simp [jet]
  | succ n ih =>
    change ‖2 * conj (jet c p n).v * conj (jet c p n).a‖ = _
    rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_conj, Complex.norm_conj,
      jet_value, ih, Finset.prod_range_succ]
    ring

lemma norm_iterate_sub_product (c p q : ℂ) (n : ℕ) :
    ‖(Tantibar c)^[n] p - (Tantibar c)^[n] q‖ =
      ‖p - q‖ * ∏ j ∈ Finset.range n, ‖(Tantibar c)^[j] p + (Tantibar c)^[j] q‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', norm_tantibar_sub,
      ih, Finset.prod_range_succ, mul_assoc]

/-- The complex tenth-return multiplier, with alternating conjugations. -/
theorem deriv_ten_explicit_product (c q : ℂ) :
    deriv ((Tantibar c)^[10]) q =
      1024 * q * conj ((Tantibar c)^[1] q) * (Tantibar c)^[2] q *
        conj ((Tantibar c)^[3] q) * (Tantibar c)^[4] q * conj ((Tantibar c)^[5] q) *
        (Tantibar c)^[6] q * conj ((Tantibar c)^[7] q) * (Tantibar c)^[8] q *
        conj ((Tantibar c)^[9] q) := by
  have hs (n : ℕ) : (jet c q (n + 1)).a =
      2 * conj ((Tantibar c)^[n] q) * conj (jet c q n).a := by
    change 2 * conj (jet c q n).v * conj (jet c q n).a = _
    rw [jet_value]
  rw [deriv_ten, hs 9, hs 8, hs 7, hs 6, hs 5, hs 4, hs 3, hs 2, hs 1, hs 0]
  simp only [jet, map_one, map_mul, map_ofNat, Complex.conj_conj,
    Function.iterate_zero_apply]
  ring

/-- The secant product equals one for every neutral tenth-return fixed point,
including points already fixed by the fifth return. -/
theorem neutral_ten_secant_product {c q : ℂ}
    (hfix : (Tantibar c)^[10] q = q) (hd : deriv ((Tantibar c)^[10]) q = 1) :
    ∏ j ∈ Finset.range 5, ‖(Tantibar c)^[j] q + (Tantibar c)^[j + 5] q‖ ^ 2 = 1 := by
  by_cases hf : (Tantibar c)^[5] q = q
  · have hi (j : ℕ) : (Tantibar c)^[j + 5] q = (Tantibar c)^[j] q := by
      rw [Function.iterate_add_apply, hf]
    calc
      _ = (∏ j ∈ Finset.range 5, (2 * ‖(Tantibar c)^[j] q‖)) ^ 2 := by
        rw [← Finset.prod_pow]
        apply Finset.prod_congr rfl
        intro j hj
        rw [hi, ← two_mul, norm_mul, Complex.norm_ofNat]
      _ = ‖(jet c q 5).a‖ ^ 2 := by rw [jet_slope_norm_product]
      _ = 1 := by rw [norm_jet_five_eq_one_of_neutral hf hd]; norm_num
  · have hq : (Tantibar c)^[5] ((Tantibar c)^[5] q) = q := by
      simpa only [show (10 : ℕ) = 5 + 5 by rfl, Function.iterate_add_apply] using hfix
    have hh := norm_iterate_sub_product c q ((Tantibar c)^[5] q) 5
    rw [hq, norm_sub_rev ((Tantibar c)^[5] q) q] at hh
    have hn : ‖q - (Tantibar c)^[5] q‖ ≠ 0 :=
      norm_ne_zero_iff.mpr (sub_ne_zero.mpr (Ne.symm hf))
    have hprod : (∏ j ∈ Finset.range 5,
        ‖(Tantibar c)^[j] q + (Tantibar c)^[j] ((Tantibar c)^[5] q)‖) = 1 := by
      apply mul_left_cancel₀ hn
      simpa only [mul_one] using hh.symm
    calc
      _ = (∏ j ∈ Finset.range 5,
          ‖(Tantibar c)^[j] q + (Tantibar c)^[j] ((Tantibar c)^[5] q)‖) ^ 2 := by
        rw [← Finset.prod_pow]
        apply Finset.prod_congr rfl
        intro j hj
        rw [Function.iterate_add_apply]
      _ = 1 := by rw [hprod]; norm_num

theorem neutral_ten_secant_product_explicit {c q : ℂ}
    (hfix : (Tantibar c)^[10] q = q) (hd : deriv ((Tantibar c)^[10]) q = 1) :
    ‖q + (Tantibar c)^[5] q‖ ^ 2 *
      ‖(Tantibar c)^[1] q + (Tantibar c)^[6] q‖ ^ 2 *
      ‖(Tantibar c)^[2] q + (Tantibar c)^[7] q‖ ^ 2 *
      ‖(Tantibar c)^[3] q + (Tantibar c)^[8] q‖ ^ 2 *
      ‖(Tantibar c)^[4] q + (Tantibar c)^[9] q‖ ^ 2 = 1 := by
  simpa only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul,
    Function.iterate_zero_apply] using neutral_ten_secant_product hfix hd

end Submission.Obl.localized_attachment_neutral_data
