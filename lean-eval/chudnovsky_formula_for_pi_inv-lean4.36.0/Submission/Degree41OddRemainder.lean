import Submission.Degree41ElementarySemantics
import Submission.InfiniteProductBound
import Mathlib.Analysis.Complex.Exponential

set_option warningAsError false

noncomputable section

open Asymptotics Complex Filter
open scoped BigOperators Topology

namespace Degree41TaylorKernel

def oddPartial (N : Nat) (t : ℂ) : ℂ :=
  ∏ n ∈ Finset.range N, (1 + t ^ (2 * n + 1))

def complexOddPrefix (N : Nat) : Polynomial ℂ :=
  (oddPrefixPolynomialAux N).map (Int.castRingHom ℂ)

theorem complexOddPrefix_eval (N : Nat) (t : ℂ) :
    Polynomial.eval t (complexOddPrefix N) = oddPartial N t := by
  induction N with
  | zero => simp [complexOddPrefix, oddPrefixPolynomialAux, oddPartial]
  | succ N ih =>
      rw [complexOddPrefix, oddPrefixPolynomialAux, Polynomial.map_mul,
        Polynomial.eval_mul]
      change Polynomial.eval t (complexOddPrefix N) *
          Polynomial.eval t
            ((1 + Polynomial.X ^ (2 * N + 1)).map (Int.castRingHom ℂ)) = _
      rw [ih]
      simp [oddPartial, Finset.prod_range_succ]

theorem complexOddPrefix_71_eq :
    complexOddPrefix 71 = complexPrefixPolynomial := by
  rfl

def oddTailFrom (N : Nat) (t : ℂ) : ℂ :=
  ∏' n : Nat, (1 + t ^ (2 * (n + N) + 1))

theorem oddProduct_eq_partial_mul_tail (N : Nat) (t : ℂ)
    (ht : ‖t‖ < 1) :
    Degree41Analytic.oddProduct t = oddPartial N t * oddTailFrom N t := by
  let f : Nat → ℂ := fun n ↦ 1 + t ^ (2 * n + 1)
  have hs : Summable (fun n : Nat ↦ t ^ (2 * (n + N) + 1)) := by
    have hcomp :=
      (Degree41Analytic.summable_odd_powers ht).comp_injective
        (add_right_injective N)
    refine hcomp.congr fun n ↦ ?_
    simp only [Function.comp_apply]
    rw [Nat.add_comm N n]
  have htail : Multipliable (fun n : Nat ↦ f (n + N)) :=
    multipliable_one_add_of_summable hs.norm
  change (∏' n : Nat, f n) =
    (∏ n ∈ Finset.range N, f n) * ∏' n : Nat, f (n + N)
  exact htail.hasProd.prod_range_mul.tprod_eq

theorem summable_oddTail_norm (N : Nat) (t : ℂ) (ht : ‖t‖ < 1) :
    Summable (fun n : Nat ↦ ‖t ^ (2 * (n + N) + 1)‖) := by
  have hr0 : 0 ≤ ‖t‖ ^ 2 := sq_nonneg ‖t‖
  have hr2 : ‖t‖ ^ 2 < 1 := by nlinarith [norm_nonneg t]
  have hs :=
    (summable_geometric_of_lt_one hr0 hr2).mul_left (‖t‖ ^ (2 * N + 1))
  refine hs.congr fun n ↦ ?_
  symm
  rw [norm_pow]
  calc
    ‖t‖ ^ (2 * (n + N) + 1) =
        ‖t‖ ^ (2 * N + 1) * (‖t‖ ^ 2) ^ n := by
          rw [← pow_mul, ← pow_add]
          congr 1
          omega

theorem tsum_oddTail_norm (N : Nat) (t : ℂ) (ht : ‖t‖ < 1) :
    (∑' n : Nat, ‖t ^ (2 * (n + N) + 1)‖) =
      ‖t‖ ^ (2 * N + 1) * (1 - ‖t‖ ^ 2)⁻¹ := by
  have hr0 : 0 ≤ ‖t‖ ^ 2 := sq_nonneg ‖t‖
  have hr2 : ‖t‖ ^ 2 < 1 := by nlinarith [norm_nonneg t]
  calc
    (∑' n : Nat, ‖t ^ (2 * (n + N) + 1)‖) =
        ∑' n : Nat, ‖t‖ ^ (2 * N + 1) * (‖t‖ ^ 2) ^ n := by
          apply tsum_congr
          intro n
          rw [norm_pow, ← pow_mul, ← pow_add]
          congr 1
          omega
    _ = ‖t‖ ^ (2 * N + 1) * ∑' n : Nat, (‖t‖ ^ 2) ^ n :=
      tsum_mul_left
    _ = ‖t‖ ^ (2 * N + 1) * (1 - ‖t‖ ^ 2)⁻¹ := by
      rw [tsum_geometric_of_lt_one hr0 hr2]

theorem oddTailFrom_norm_sub_one_le (N : Nat) (t : ℂ)
    (ht : ‖t‖ ≤ (1 / 2 : ℝ)) :
    ‖oddTailFrom N t - 1‖ ≤ 4 * ‖t‖ ^ (2 * N + 1) := by
  have hr0 : 0 ≤ ‖t‖ := norm_nonneg t
  have hrlt : ‖t‖ < 1 := by linarith
  have hprod := InfiniteProductBound.norm_tprod_one_add_sub_one_le_exp_tsum
    (fun n : Nat ↦ t ^ (2 * (n + N) + 1))
    (summable_oddTail_norm N t hrlt)
  rw [← oddTailFrom, tsum_oddTail_norm N t hrlt] at hprod
  let x : ℝ := ‖t‖ ^ (2 * N + 1) * (1 - ‖t‖ ^ 2)⁻¹
  have hden : 0 < 1 - ‖t‖ ^ 2 := by nlinarith [sq_nonneg ‖t‖]
  have hinv : (1 - ‖t‖ ^ 2)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ hden (by norm_num : (0 : ℝ) < 2)]
    nlinarith [sq_nonneg ‖t‖]
  have hx0 : 0 ≤ x := by
    exact mul_nonneg (pow_nonneg hr0 _) (le_of_lt (inv_pos.mpr hden))
  have hx_le : x ≤ 2 * ‖t‖ ^ (2 * N + 1) := by
    dsimp [x]
    nlinarith [mul_le_mul_of_nonneg_left hinv (pow_nonneg hr0 (2 * N + 1))]
  have hpow_le : ‖t‖ ^ (2 * N + 1) ≤ ‖t‖ := by
    rw [show 2 * N + 1 = 2 * N + 1 by rfl, pow_add, pow_one]
    have hp : ‖t‖ ^ (2 * N) ≤ 1 :=
      pow_le_one₀ hr0 (by linarith : ‖t‖ ≤ 1)
    nlinarith [mul_le_mul_of_nonneg_right hp hr0]
  have hx1 : |x| ≤ 1 := by
    rw [abs_of_nonneg hx0]
    calc
      x ≤ 2 * ‖t‖ ^ (2 * N + 1) := hx_le
      _ ≤ 2 * ‖t‖ := by gcongr
      _ ≤ 1 := by linarith
  have hexp0 : 0 ≤ Real.exp x - 1 := sub_nonneg.mpr (Real.one_le_exp hx0)
  have hexp_le : Real.exp x - 1 ≤ 2 * x := by
    have h := Real.abs_exp_sub_one_le hx1
    simpa [abs_of_nonneg hexp0, abs_of_nonneg hx0] using h
  calc
    ‖oddTailFrom N t - 1‖ ≤ Real.exp x - 1 := hprod
    _ ≤ 2 * x := hexp_le
    _ ≤ 4 * ‖t‖ ^ (2 * N + 1) := by nlinarith

theorem oddPartial_norm_le (N : Nat) (t : ℂ) (ht : ‖t‖ ≤ 1) :
    ‖oddPartial N t‖ ≤ 2 ^ N := by
  induction N with
  | zero => simp [oddPartial]
  | succ N ih =>
      rw [oddPartial, Finset.prod_range_succ, norm_mul, pow_succ]
      have hpow : ‖t ^ (2 * N + 1)‖ ≤ 1 := by
        rw [norm_pow]
        exact pow_le_one₀ (norm_nonneg t) ht
      have hterm : ‖1 + t ^ (2 * N + 1)‖ ≤ 2 := by
        calc
          ‖1 + t ^ (2 * N + 1)‖ ≤ ‖(1 : ℂ)‖ + ‖t ^ (2 * N + 1)‖ :=
            norm_add_le _ _
          _ ≤ 1 + 1 := by simpa only [norm_one] using add_le_add_right hpow 1
          _ = 2 := by norm_num
      exact mul_le_mul ih hterm (norm_nonneg _)
        (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) N)

theorem oddProduct_sub_complexPrefix_norm_le (t : ℂ)
    (ht : ‖t‖ ≤ (1 / 2 : ℝ)) :
    ‖Degree41Analytic.oddProduct t -
        Polynomial.eval t complexPrefixPolynomial‖ ≤
      (4 * 2 ^ 71 : ℝ) * ‖t‖ ^ 141 := by
  have hrlt : ‖t‖ < 1 := by linarith
  have hpartial := oddPartial_norm_le 71 t (by linarith : ‖t‖ ≤ 1)
  have htail := oddTailFrom_norm_sub_one_le 71 t ht
  rw [oddProduct_eq_partial_mul_tail 71 t hrlt,
    ← complexOddPrefix_71_eq, complexOddPrefix_eval]
  rw [show oddPartial 71 t * oddTailFrom 71 t - oddPartial 71 t =
      oddPartial 71 t * (oddTailFrom 71 t - 1) by ring]
  calc
    ‖oddPartial 71 t * (oddTailFrom 71 t - 1)‖ =
        ‖oddPartial 71 t‖ * ‖oddTailFrom 71 t - 1‖ := norm_mul _ _
    _ ≤ 2 ^ 71 * (4 * ‖t‖ ^ (2 * 71 + 1)) :=
      mul_le_mul hpartial htail (norm_nonneg _) (by positivity)
    _ ≤ (4 * 2 ^ 71 : ℝ) * ‖t‖ ^ 141 := by
      have hr0 : 0 ≤ ‖t‖ := norm_nonneg t
      have hr1 : ‖t‖ ≤ 1 := by linarith
      have hsq : ‖t‖ ^ 2 ≤ 1 := pow_le_one₀ hr0 hr1
      rw [show 2 * 71 + 1 = 141 + 2 by norm_num, pow_add]
      nlinarith [mul_le_mul_of_nonneg_left hsq (pow_nonneg hr0 141)]

theorem oddProduct_sub_complexPrefix_isBigO :
    (fun t : ℂ ↦ Degree41Analytic.oddProduct t -
        Polynomial.eval t complexPrefixPolynomial) =O[𝓝 0]
      (fun t : ℂ ↦ t ^ 141) := by
  rw [isBigO_iff]
  refine ⟨(4 * 2 ^ 71 : ℝ), ?_⟩
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ)
    (by norm_num : (0 : ℝ) < 1 / 2)] with t ht
  have hnorm : ‖t‖ ≤ (1 / 2 : ℝ) := by
    exact le_of_lt (by simpa [Metric.mem_ball, dist_zero_right] using ht)
  simpa only [norm_pow] using oddProduct_sub_complexPrefix_norm_le t hnorm

end Degree41TaylorKernel
