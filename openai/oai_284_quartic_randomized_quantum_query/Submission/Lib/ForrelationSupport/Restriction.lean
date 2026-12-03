/-
Adapted from: here:o001
Checked workspace proofs by sessions x0011, x0018 and x0021.
-/

import Submission.Lib.ForrelationSupport.FiniteProduct
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

namespace Submission.Lib.ForrelationSupport

/-- Uniform Fourier coefficient, expressed as a product of one-coordinate weights. -/
noncomputable def cubeCoefficient {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → ℝ) (S : Finset ι) : ℝ :=
  ∑ a, (∏ i, (if i ∈ S then bitSign (a i) else 1) / 2) * f a

/-- The multilinear derivative indexed by `S`, evaluated at the mean vector `y`. -/
noncomputable def extensionDerivative {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → ℝ) (y : ι → ℝ) (S : Finset ι) : ℝ :=
  ∑ a, (∏ i, if i ∈ S then bitSign (a i) / 2 else (1 + bitSign (a i) * y i) / 2) * f a

/-- Leave a coordinate free with probability one half, otherwise fix a biased sign. -/
noncomputable def restrictionWeight (y : ℝ) : Option Bool → ℝ
  | none => 1 / 2
  | some b => (1 + 2 * bitSign b * y) / 4

noncomputable def restrictionDensity {ι : Type*} [Fintype ι]
    (y : ι → ℝ) (rho : ι → Option Bool) : ℝ := ∏ i, restrictionWeight (y i) (rho i)

def restrictionEval {ι : Type*} (rho : ι → Option Bool) (a : ι → Bool) : ι → Bool :=
  fun i => (rho i).getD (a i)

theorem cubeCoefficient_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → ℝ) (S : Finset ι) :
    cubeCoefficient f S = (∑ a, f a * ∏ i ∈ S, bitSign (a i)) /
      (2 : ℝ) ^ Fintype.card ι := by
  classical
  unfold cubeCoefficient
  simp only [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ]
  simp only [Finset.prod_ite, Finset.prod_const_one, mul_one,
    Finset.filter_mem_eq_inter, Finset.univ_inter]
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro a _
  rw [div_mul_eq_mul_div, mul_comm]

theorem restrictionWeight_sum (y : ℝ) : (∑ r : Option Bool, restrictionWeight y r) = 1 := by
  simp only [Fintype.sum_option, Fintype.sum_bool, restrictionWeight, bitSign,
    Bool.false_eq_true, ↓reduceIte]
  ring

theorem restrictionDensity_sum {ι : Type*} [Fintype ι] [DecidableEq ι] (y : ι → ℝ) :
    (∑ rho, restrictionDensity y rho) = 1 := by
  unfold restrictionDensity
  rw [← Fintype.prod_sum (fun i r => restrictionWeight (y i) r)]
  simp only [restrictionWeight_sum, Finset.prod_const_one]

theorem restrictionWeight_nonneg (y : ℝ) (hy : |y| ≤ 1 / 2) (rho : Option Bool) :
    0 ≤ restrictionWeight y rho := by
  have hy' := abs_le.mp hy
  cases rho with
  | none => norm_num [restrictionWeight]
  | some b => cases b <;> norm_num [restrictionWeight, bitSign] <;> linarith

theorem restrictionDensity_nonneg {ι : Type*} [Fintype ι] (y : ι → ℝ)
    (hy : ∀ i, |y i| ≤ 1 / 2) (rho : ι → Option Bool) : 0 ≤ restrictionDensity y rho := by
  exact Finset.prod_nonneg fun i _ => restrictionWeight_nonneg (y i) (hy i) (rho i)

private theorem restriction_fiber (y : ℝ) (selected : Prop) [Decidable selected] (b : Bool) :
    (∑ v : Option Bool × Bool, if v.1.getD v.2 = b then
      restrictionWeight y v.1 * ((if selected then bitSign v.2 else 1) / 2) else 0) =
        if selected then bitSign b / 4 else (1 + bitSign b * y) / 2 := by
  rw [Fintype.sum_prod_type]
  by_cases hs : selected <;> cases b <;>
    simp [Fintype.sum_option, hs, restrictionWeight, bitSign] <;> ring

/-- Derivatives on the half cube are averaged Fourier coefficients of restrictions. -/
theorem restriction_average_coefficient {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → ℝ) (y : ι → ℝ) (S : Finset ι) :
    (∑ rho : ι → Option Bool, restrictionDensity y rho *
      cubeCoefficient (fun a => f (restrictionEval rho a)) S) =
        (1 / 2 : ℝ) ^ S.card * extensionDerivative f y S := by
  classical
  let w : ι → (Option Bool × Bool) → ℝ := fun i v =>
    restrictionWeight (y i) v.1 * ((if i ∈ S then bitSign v.2 else 1) / 2)
  let g : ι → (Option Bool × Bool) → Bool := fun _ v => v.1.getD v.2
  let E := Equiv.arrowProdEquivProdArrow ι (fun _ => Option Bool) (fun _ => Bool)
  have hpair :
      (∑ rho : ι → Option Bool, restrictionDensity y rho *
        cubeCoefficient (fun a => f (restrictionEval rho a)) S) =
          ∑ v : ι → (Option Bool × Bool), (∏ i, w i (v i)) * f (fun i => g i (v i)) := by
    unfold restrictionDensity cubeCoefficient
    simp only [Finset.mul_sum, ← mul_assoc, ← Finset.prod_mul_distrib]
    rw [← Fintype.sum_prod_type (fun p : (ι → Option Bool) × (ι → Bool) =>
      (∏ i, restrictionWeight (y i) (p.1 i) * ((if i ∈ S then bitSign (p.2 i) else 1) / 2)) *
        f (restrictionEval p.1 p.2))]
    exact (Fintype.sum_equiv E _ _ (fun v => rfl)).symm
  rw [hpair, sum_product_pushforward]
  have hfiber (i : ι) (b : Bool) :
      (∑ v : Option Bool × Bool, if g i v = b then w i v else 0) =
        if i ∈ S then bitSign b / 4 else (1 + bitSign b * y i) / 2 :=
    restriction_fiber (y i) (i ∈ S) b
  simp_rw [hfiber]
  have hprod (a : ι → Bool) :
      (∏ i : ι, if i ∈ S then bitSign (a i) / 4 else (1 + bitSign (a i) * y i) / 2) =
        (1 / 2 : ℝ) ^ S.card *
          (∏ i : ι, if i ∈ S then bitSign (a i) / 2 else (1 + bitSign (a i) * y i) / 2) := by
    have hconst : (∏ i : ι, if i ∈ S then (1 / 2 : ℝ) else 1) = (1 / 2 : ℝ) ^ S.card := by
      simp
    rw [← hconst, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    by_cases hi : i ∈ S
    · simp only [hi, ↓reduceIte]
      ring
    · simp only [hi, ↓reduceIte, one_mul]
  simp_rw [hprod, mul_assoc]
  rw [← Finset.mul_sum]
  rfl

noncomputable def coefficientLevel {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ell : ℕ) (f : (ι → Bool) → ℝ) : ℝ :=
  ∑ S ∈ (Finset.univ : Finset ι).powersetCard ell, |cubeCoefficient f S|

noncomputable def derivativeLevel {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ell : ℕ) (f : (ι → Bool) → ℝ) (y : ι → ℝ) : ℝ :=
  ∑ S ∈ (Finset.univ : Finset ι).powersetCard ell, |extensionDerivative f y S|

/-- Restriction-stable Fourier growth controls derivatives throughout the half cube. -/
theorem derivativeLevel_le_of_restrictions {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ell : ℕ) (f : (ι → Bool) → ℝ) (y : ι → ℝ) (hy : ∀ i, |y i| ≤ 1 / 2)
    (B : ℝ) (hB : ∀ rho : ι → Option Bool,
      coefficientLevel ell (fun a => f (restrictionEval rho a)) ≤ B) :
    derivativeLevel ell f y ≤ (2 : ℝ) ^ ell * B := by
  classical
  let c : ℝ := (1 / 2 : ℝ) ^ ell
  have hc : 0 ≤ c := pow_nonneg (by norm_num) _
  have hweight : ∀ rho : ι → Option Bool, 0 ≤ restrictionDensity y rho :=
    restrictionDensity_nonneg y hy
  have hscaled : c * derivativeLevel ell f y ≤ B := by
    calc
      c * derivativeLevel ell f y =
          ∑ S ∈ (Finset.univ : Finset ι).powersetCard ell,
            |∑ rho : ι → Option Bool, restrictionDensity y rho *
              cubeCoefficient (fun a => f (restrictionEval rho a)) S| := by
        unfold derivativeLevel
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro S hS
        rw [restriction_average_coefficient, (Finset.mem_powersetCard.mp hS).2,
          abs_mul, abs_of_nonneg hc]
      _ ≤ ∑ S ∈ (Finset.univ : Finset ι).powersetCard ell,
          ∑ rho : ι → Option Bool, restrictionDensity y rho *
            |cubeCoefficient (fun a => f (restrictionEval rho a)) S| := by
        apply Finset.sum_le_sum
        intro S _
        calc
          _ ≤ ∑ rho : ι → Option Bool,
              |restrictionDensity y rho * cubeCoefficient (fun a => f (restrictionEval rho a)) S| :=
            Finset.abs_sum_le_sum_abs _ _
          _ = _ := by
            apply Finset.sum_congr rfl
            intro rho _
            rw [abs_mul, abs_of_nonneg (hweight rho)]
      _ = ∑ rho : ι → Option Bool, restrictionDensity y rho *
          coefficientLevel ell (fun a => f (restrictionEval rho a)) := by
        rw [Finset.sum_comm]
        simp only [coefficientLevel, Finset.mul_sum]
      _ ≤ ∑ rho : ι → Option Bool, restrictionDensity y rho * B := by
        apply Finset.sum_le_sum
        intro rho _
        exact mul_le_mul_of_nonneg_left (hB rho) (hweight rho)
      _ = B := by rw [← Finset.sum_mul, restrictionDensity_sum, one_mul]
  have hcancel : (2 : ℝ) ^ ell * c = 1 := by
    dsimp [c]
    rw [← mul_pow]
    norm_num
  calc
    derivativeLevel ell f y = (2 : ℝ) ^ ell * (c * derivativeLevel ell f y) := by
      rw [← mul_assoc, hcancel, one_mul]
    _ ≤ (2 : ℝ) ^ ell * B := mul_le_mul_of_nonneg_left hscaled (pow_nonneg (by norm_num) _)

/-- Mixed derivatives of a bounded multilinear extension stay bounded on the full cube. -/
theorem extensionDerivative_abs_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → ℝ) (C : ℝ) (hf : ∀ a, |f a| ≤ C)
    (y : ι → ℝ) (hy : ∀ i, |y i| ≤ 1) (S : Finset ι) :
    |extensionDerivative f y S| ≤ C := by
  classical
  let F : ι → Bool → ℝ := fun i b =>
    if i ∈ S then bitSign b / 2 else (1 + bitSign b * y i) / 2
  have hbpos (i : ι) (b : Bool) : 0 ≤ (1 + bitSign b * y i) / 2 := by
    have hb := abs_le.mp (hy i)
    cases b <;> norm_num [bitSign] <;> linarith
  have hmass : (∑ a : ι → Bool, ∏ i, |F i (a i)|) = 1 := by
    rw [← Fintype.prod_sum (fun i b => |F i b|)]
    apply Finset.prod_eq_one
    intro i _
    change (∑ b : Bool, |if i ∈ S then bitSign b / 2 else (1 + bitSign b * y i) / 2|) = 1
    by_cases hi : i ∈ S
    · simp only [if_pos hi, abs_div, bitSign_abs]
      norm_num
    · simp only [if_neg hi, abs_of_nonneg (hbpos i _)]
      simp only [Fintype.sum_bool, bitSign, Bool.false_eq_true, ↓reduceIte]
      ring
  change |∑ a : ι → Bool, (∏ i, F i (a i)) * f a| ≤ C
  calc
    _ ≤ ∑ a : ι → Bool, |(∏ i, F i (a i)) * f a| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ a : ι → Bool, (∏ i, |F i (a i)|) * |f a| := by
      simp only [abs_mul, Finset.abs_prod]
    _ ≤ ∑ a : ι → Bool, (∏ i, |F i (a i)|) * C := by
      apply Finset.sum_le_sum
      intro a _
      exact mul_le_mul_of_nonneg_left (hf a) (Finset.prod_nonneg fun i _ => abs_nonneg _)
    _ = C := by rw [← Finset.sum_mul, hmass, one_mul]

end Submission.Lib.ForrelationSupport
