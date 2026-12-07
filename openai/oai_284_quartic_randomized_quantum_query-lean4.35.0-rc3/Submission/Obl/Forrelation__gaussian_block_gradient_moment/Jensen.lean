/-
Adapted from: here:o001
Received from x0084 post on o029 at 2026-10-26T03:38Z, revision b31472d.
Original source SHA256: 5e6704ef6f81880a8dd4e2a0b7b4b3ef82e674076121dcee4998ea99abd7ffc4.
Original workspace proofs by sessions x0084 (previously x0018) and x0011.
The discrete-derivative API follows x0011/78b39be; smoothness is x0011/e73afb2.
-/

import Submission.Lib.ForrelationSupport.GaussianExtension
import Mathlib.Analysis.Calculus.ContDiff.Operations

namespace Submission.Obl.Forrelation__gaussian_block_gradient_moment.RoundingJensen

open MeasureTheory ProbabilityTheory
open Submission.Lib.ForrelationSupport
open scoped ContDiff

/-- The sign-coordinate derivative of a Boolean function. -/
noncomputable def discreteDerivative {I : Type*} [DecidableEq I]
    (i : I) (f : (I → Bool) → ℝ) (a : I → Bool) : ℝ :=
  (f (Function.update a i false) - f (Function.update a i true)) / 2

/-- All mixed derivative formulas are smooth polynomials in the means.
The original workspace proof is due to x0011, commit e73afb2. -/
theorem contDiff_extensionDerivative {I : Type*} [Fintype I] [DecidableEq I]
    (n : ℕ∞ω) (f : (I → Bool) → ℝ) (S : Finset I) :
    ContDiff ℝ n (fun y : I → ℝ => extensionDerivative f y S) := by
  unfold extensionDerivative
  apply ContDiff.sum
  intro a _
  apply ContDiff.mul ?_ contDiff_const
  apply contDiff_prod
  intro i _
  split_ifs
  · exact contDiff_const
  · exact (contDiff_const.add (contDiff_const.mul (contDiff_apply ℝ ℝ i))).div_const 2

/-- Rounding a Boolean vertex leaves it fixed. -/
theorem roundingDensity_bitSign {I : Type*} [Fintype I] [DecidableEq I]
    (a b : I → Bool) :
    roundingDensity (fun i => bitSign (a i)) b = if b = a then 1 else 0 := by
  classical
  unfold roundingDensity
  by_cases h : b = a
  · subst b
    rw [if_pos rfl]
    apply Finset.prod_eq_one
    intro i _
    cases ha : a i <;> norm_num [bitSign, ha]
  · rw [if_neg h]
    have hex : ∃ i, b i ≠ a i := by
      by_contra! heq
      exact h (funext heq)
    obtain ⟨i, hi⟩ := hex
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    cases ha : a i <;> cases hb : b i <;> simp_all [bitSign]

/-- The multilinear extension agrees with the original function on Boolean vertices. -/
theorem extensionDerivative_empty_vertex {I : Type*} [Fintype I] [DecidableEq I]
    (f : (I → Bool) → ℝ) (a : I → Bool) :
    extensionDerivative f (fun i => bitSign (a i)) ∅ = f a := by
  rw [extensionDerivative_empty]
  simp [roundingDensity_bitSign]

/-- A coordinate derivative at a vertex is its discrete half-difference. -/
theorem extensionDerivative_singleton_vertex {I : Type*} [Fintype I] [DecidableEq I]
    (f : (I → Bool) → ℝ) (a : I → Bool) (i : I) :
    extensionDerivative f (fun j => bitSign (a j)) {i} =
      (f (Function.update a i false) - f (Function.update a i true)) / 2 := by
  have hs (v : Bool) : (fun j => bitSign (Function.update a i v j)) =
      Function.update (fun j => bitSign (a j)) i (bitSign v) := by
    funext j
    by_cases hj : j = i <;> simp [hj]
  have hp := extensionDerivative_empty_vertex f (Function.update a i false)
  have hm := extensionDerivative_empty_vertex f (Function.update a i true)
  rw [hs, extensionDerivative_update] at hp hm
  simp only [Finset.notMem_empty, ↓reduceIte, Finset.insert_empty, bitSign,
    Bool.false_eq_true] at hp hm
  simp only [bitSign]
  nlinarith [hp, hm]

/-- The elementary squared-mean inequality for a finitely supported probability law. -/
theorem sq_sum_le_sum_sq {A : Type*} [Fintype A] (q f : A → ℝ)
    (hq : ∀ a, 0 ≤ q a) (h1 : ∑ a, q a = 1) :
    (∑ a, q a * f a) ^ 2 ≤ ∑ a, q a * f a ^ 2 := by
  let c := ∑ a, q a * f a
  have hn : 0 ≤ ∑ a, q a * (f a - c) ^ 2 :=
    Finset.sum_nonneg (fun a _ => mul_nonneg (hq a) (sq_nonneg _))
  have heq : (∑ a, q a * (f a - c) ^ 2) = (∑ a, q a * f a ^ 2) - c ^ 2 := by
    calc
      _ = (∑ a, q a * f a ^ 2) - 2 * c * (∑ a, q a * f a) +
          c ^ 2 * ∑ a, q a := by
        simp only [Finset.mul_sum]
        rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro a _
        ring
      _ = _ := by rw [h1]; dsimp only [c]; ring
  rw [heq] at hn
  dsimp only [c] at hn
  linarith

/-- Independent rounding reproduces every mixed derivative of a multilinear extension. -/
theorem extensionDerivative_eq_rounding_mean {I : Type*} [Fintype I] [DecidableEq I]
    (f : (I → Bool) → ℝ) (y : I → ℝ) (S : Finset I) :
    extensionDerivative f y S =
      ∑ a, roundingDensity y a * extensionDerivative f (fun i => bitSign (a i)) S := by
  have hm (b : I → Bool) :
      (∑ a, roundingDensity y a *
        ∏ i, if i ∈ S then bitSign (b i) / 2 else
          (1 + bitSign (b i) * bitSign (a i)) / 2) =
      ∏ i, if i ∈ S then bitSign (b i) / 2 else
        (1 + bitSign (b i) * y i) / 2 := by
    simp only [roundingDensity, ← Finset.prod_mul_distrib]
    rw [← Fintype.prod_sum (fun i (v : Bool) =>
      ((1 + (if v then (-1 : ℝ) else 1) * y i) / 2) *
        (if i ∈ S then bitSign (b i) / 2 else (1 + bitSign (b i) * bitSign v) / 2))]
    apply Finset.prod_congr rfl
    intro i _
    by_cases hi : i ∈ S <;> cases b i <;>
      simp only [Fintype.sum_bool, hi, bitSign, Bool.false_eq_true, ↓reduceIte] <;> ring
  symm
  simp only [extensionDerivative, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  simp_rw [← mul_assoc]
  rw [← Finset.sum_mul, hm]

/-- Jensen for the values of a mixed derivative at rounded vertices. -/
theorem sq_extensionDerivative_le_rounding_mean {I : Type*} [Fintype I] [DecidableEq I]
    (f : (I → Bool) → ℝ) (y : I → ℝ) (hy : ∀ i, |y i| ≤ 1) (S : Finset I) :
    extensionDerivative f y S ^ 2 ≤
      ∑ a, roundingDensity y a * extensionDerivative f (fun i => bitSign (a i)) S ^ 2 := by
  rw [extensionDerivative_eq_rounding_mean]
  exact sq_sum_le_sum_sq _ _ (fun a => (roundingDensity_mem_Icc y hy a).1)
    (roundingDensity_sum y)

/-- A smooth coordinate derivative is the rounding mean of the discrete derivative. -/
theorem extensionDerivative_singleton_eq {I : Type*} [Fintype I] [DecidableEq I]
    (f : (I → Bool) → ℝ) (y : I → ℝ) (i : I) :
    extensionDerivative f y {i} = ∑ a, roundingDensity y a * discreteDerivative i f a := by
  simpa only [extensionDerivative_singleton_vertex, discreteDerivative] using
    extensionDerivative_eq_rounding_mean f y {i}

/-- Coordinate Jensen in terms of the explicit Boolean half-difference. -/
theorem extensionDerivative_singleton_sq_le {I : Type*} [Fintype I] [DecidableEq I]
    (f : (I → Bool) → ℝ) (y : I → ℝ) (hy : ∀ i, |y i| ≤ 1) (i : I) :
    extensionDerivative f y {i} ^ 2 ≤
      ∑ a, roundingDensity y a * discreteDerivative i f a ^ 2 := by
  simpa only [extensionDerivative_singleton_vertex, discreteDerivative] using
    sq_extensionDerivative_le_rounding_mean f y hy {i}

/-- The squared gradient of the extension is bounded by rounded discrete energy. -/
theorem extensionDerivative_energy_le {I : Type*} [Fintype I] [DecidableEq I]
    (f : (I → Bool) → ℝ) (y : I → ℝ) (hy : ∀ i, |y i| ≤ 1) :
    (∑ i, extensionDerivative f y {i} ^ 2) ≤
      ∑ a, roundingDensity y a * ∑ i, discreteDerivative i f a ^ 2 := by
  calc
    _ ≤ ∑ i, ∑ a, roundingDensity y a * discreteDerivative i f a ^ 2 :=
      Finset.sum_le_sum (fun i _ => extensionDerivative_singleton_sq_le f y hy i)
    _ = _ := by rw [Finset.sum_comm]; simp only [Finset.mul_sum]

/-- Mixed derivatives squared are integrable at the explicit Gaussian-chain means. -/
theorem integrable_sq_extensionDerivative_gaussian (k t : ℕ) (f : Input k t → ℝ)
    (S : Finset (Fin ((k + 2) * 4 ^ t))) :
    Integrable
      (fun G : Fin (k + 1) × Fin (4 ^ t) → ℝ =>
        extensionDerivative f (flatGaussianBias k t G) S ^ 2)
      (Measure.pi (fun _ : Fin (k + 1) × Fin (4 ^ t) => gaussianReal 0 1)) := by
  let C : ℝ := ∑ a, |f a|
  have hf (a : Input k t) : |f a| ≤ C :=
    Finset.single_le_sum (fun b _ => abs_nonneg (f b)) (Finset.mem_univ a)
  apply Integrable.of_bound
    ((((continuous_extensionDerivative f S).measurable).comp
      (measurable_flatGaussianBias k t)).pow_const 2).aestronglyMeasurable (C ^ 2)
  apply Filter.Eventually.of_forall
  intro G
  change ‖extensionDerivative f (flatGaussianBias k t G) S ^ 2‖ ≤ C ^ 2
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have h := extensionDerivative_abs_le f C hf (flatGaussianBias k t G)
    (fun j => (flatGaussianBias_halfBox k t G j).trans (by norm_num)) S
  have hsq := mul_self_le_mul_self (abs_nonneg _) h
  nlinarith [sq_abs (extensionDerivative f (flatGaussianBias k t G) S)]

/-- Averaged smooth derivative energy is bounded by the rounded derivative energy. -/
theorem integral_sq_extensionDerivative_le_gaussianLaw (k t : ℕ) (f : Input k t → ℝ)
    (S : Finset (Fin ((k + 2) * 4 ^ t))) :
    (∫ G : Fin (k + 1) × Fin (4 ^ t) → ℝ,
        extensionDerivative f (flatGaussianBias k t G) S ^ 2
      ∂Measure.pi (fun _ : Fin (k + 1) × Fin (4 ^ t) => gaussianReal 0 1)) ≤
    ∑ a, gaussianLaw k t a *
      extensionDerivative f (fun i => bitSign (a i)) S ^ 2 := by
  rw [gaussianLaw_extension]
  apply integral_mono (integrable_sq_extensionDerivative_gaussian k t f S)
    (integrable_extensionDerivative_gaussian k t _ ∅)
  intro G
  change extensionDerivative f (flatGaussianBias k t G) S ^ 2 ≤
    extensionDerivative (fun a => extensionDerivative f (fun i => bitSign (a i)) S ^ 2)
      (flatGaussianBias k t G) ∅
  rw [extensionDerivative_empty]
  exact sq_extensionDerivative_le_rounding_mean f (flatGaussianBias k t G)
    (fun j => (flatGaussianBias_halfBox k t G j).trans (by norm_num)) S

/-- The same bound applies to the total energy of any finite family of mixed derivatives. -/
theorem integral_sum_sq_extensionDerivative_le_gaussianLaw {J : Type*} [Fintype J]
    (k t : ℕ) (f : Input k t → ℝ) (S : J → Finset (Fin ((k + 2) * 4 ^ t))) :
    (∫ G : Fin (k + 1) × Fin (4 ^ t) → ℝ,
        ∑ j, extensionDerivative f (flatGaussianBias k t G) (S j) ^ 2
      ∂Measure.pi (fun _ : Fin (k + 1) × Fin (4 ^ t) => gaussianReal 0 1)) ≤
    ∑ a, gaussianLaw k t a *
      ∑ j, extensionDerivative f (fun i => bitSign (a i)) (S j) ^ 2 := by
  rw [integral_finsetSum _
    (fun j _ => integrable_sq_extensionDerivative_gaussian k t f (S j))]
  calc
    _ ≤ ∑ j, ∑ a, gaussianLaw k t a *
        extensionDerivative f (fun i => bitSign (a i)) (S j) ^ 2 :=
      Finset.sum_le_sum (fun j _ => integral_sq_extensionDerivative_le_gaussianLaw k t f (S j))
    _ = _ := by rw [Finset.sum_comm]; simp only [Finset.mul_sum]

/-- Coordinate energy can be bounded using only discrete half-differences of the test. -/
theorem integral_coordinate_energy_le (k t : ℕ) (f : Input k t → ℝ) :
    (∫ G : Fin (k + 1) × Fin (4 ^ t) → ℝ,
        ∑ i : Fin ((k + 2) * 4 ^ t),
          extensionDerivative f (flatGaussianBias k t G) {i} ^ 2
      ∂Measure.pi (fun _ : Fin (k + 1) × Fin (4 ^ t) => gaussianReal 0 1)) ≤
    ∑ a, gaussianLaw k t a * ∑ i : Fin ((k + 2) * 4 ^ t),
      ((f (Function.update a i false) - f (Function.update a i true)) / 2) ^ 2 := by
  simpa only [extensionDerivative_singleton_vertex] using
    integral_sum_sq_extensionDerivative_le_gaussianLaw k t f (fun i => {i})

end Submission.Obl.Forrelation__gaussian_block_gradient_moment.RoundingJensen
