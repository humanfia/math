import Submission.Varnavides

open scoped BigOperators

namespace Submission.APSimplex

open Submission.FiniteAverage
open Submission.Varnavides

def simplexStart {rank modulus : ℕ}
    (point : Fin (rank + 2) → ZMod modulus) : ZMod modulus :=
  ∑ index, (index.val : ZMod modulus) * point index

def simplexStep {rank modulus : ℕ}
    (point : Fin (rank + 2) → ZMod modulus) : ZMod modulus :=
  -∑ index, point index

def simplexValue {rank modulus : ℕ} (omitted : Fin (rank + 2))
    (point : Fin (rank + 2) → ZMod modulus) : ZMod modulus :=
  ∑ index, ((index.val : ZMod modulus) - omitted.val) * point index

lemma simplexValue_eq_progression {rank modulus : ℕ}
    (omitted : Fin (rank + 2)) (point : Fin (rank + 2) → ZMod modulus) :
    simplexValue omitted point =
      simplexStart point + (omitted.val : ZMod modulus) * simplexStep point := by
  simp only [simplexValue, simplexStart, simplexStep, mul_neg]
  simp_rw [sub_mul]
  rw [Finset.sum_sub_distrib, Finset.mul_sum]
  ring

def tailPoint {rank modulus : ℕ} (point : Fin (rank + 2) → ZMod modulus) :
    Fin rank → ZMod modulus :=
  fun index => point index.succ.succ

def pointOfProgression {rank modulus : ℕ}
    (data : (ZMod modulus × ZMod modulus) × (Fin rank → ZMod modulus)) :
    Fin (rank + 2) → ZMod modulus :=
  let tail := data.2
  let second := data.1.1 -
    ∑ index, ((index.val + 2 : ℕ) : ZMod modulus) * tail index
  let first := -data.1.2 - second - ∑ index, tail index
  Fin.cases first (Fin.cases second tail)

lemma sum_pointOfProgression {rank modulus : ℕ}
    (data : (ZMod modulus × ZMod modulus) × (Fin rank → ZMod modulus)) :
    ∑ index, pointOfProgression data index = -data.1.2 := by
  simp only [pointOfProgression, Fin.sum_univ_succ, Fin.cases_zero, Fin.cases_succ]
  ring

lemma weightedSum_pointOfProgression {rank modulus : ℕ}
    (data : (ZMod modulus × ZMod modulus) × (Fin rank → ZMod modulus)) :
    ∑ index, (index.val : ZMod modulus) * pointOfProgression data index = data.1.1 := by
  simp only [pointOfProgression, Fin.sum_univ_succ, Fin.cases_zero, Fin.cases_succ,
    Fin.val_zero, Nat.cast_zero, zero_mul, Fin.val_succ, Nat.cast_add, Nat.cast_one]
  ring

def progressionPointEquiv (rank modulus : ℕ) :
    (Fin (rank + 2) → ZMod modulus) ≃
      (ZMod modulus × ZMod modulus) × (Fin rank → ZMod modulus) where
  toFun point := ((simplexStart point, simplexStep point), tailPoint point)
  invFun := pointOfProgression
  left_inv point := by
    funext index
    refine Fin.cases ?_ (fun next => Fin.cases ?_ (fun tail => ?_) next) index
    · simp only [pointOfProgression, simplexStart, simplexStep, tailPoint,
        Fin.sum_univ_succ, Fin.cases_zero, Fin.val_zero, Nat.cast_zero,
        zero_mul, Fin.val_succ, Nat.cast_add, Nat.cast_one]
      ring
    · simp only [pointOfProgression, simplexStart, simplexStep, tailPoint,
        Fin.sum_univ_succ, Fin.cases_zero, Fin.cases_succ, Fin.val_zero, Nat.cast_zero,
        zero_mul, Fin.val_succ, Nat.cast_add, Nat.cast_one]
      ring
    · rfl
  right_inv data := by
    apply Prod.ext
    · apply Prod.ext
      · exact weightedSum_pointOfProgression data
      · simp only [simplexStep, sum_pointOfProgression, neg_neg]
    · rfl

noncomputable def progressionConfigurationAverage {length modulus : ℕ}
    (hModulus : 0 < modulus) (functions : Fin length → ZMod modulus → ℝ) : ℝ :=
  zmodProductAverage hModulus fun start step =>
    ∏ index, functions index (start + (index.val : ZMod modulus) * step)

noncomputable def simplexConfigurationAverage {rank modulus : ℕ}
    (hModulus : 0 < modulus)
    (functions : Fin (rank + 2) → ZMod modulus → ℝ) : ℝ :=
  configurationAverage hModulus fun point =>
    ∏ omitted, functions omitted (simplexValue omitted point)

theorem simplexConfigurationAverage_eq_progressionConfigurationAverage
    {rank modulus : ℕ} (hModulus : 0 < modulus)
    (functions : Fin (rank + 2) → ZMod modulus → ℝ) :
    simplexConfigurationAverage hModulus functions =
      progressionConfigurationAverage hModulus functions := by
  letI : NeZero modulus := ⟨hModulus.ne'⟩
  let pointEquiv := progressionPointEquiv rank modulus
  have hReindex := typeAverage_equiv Fintype.card_pos Fintype.card_pos pointEquiv
    (fun data => ∏ omitted, functions omitted
      (data.1.1 + (omitted.val : ZMod modulus) * data.1.2))
  have hProduct := typeAverage_product
    (show 0 < Fintype.card (ZMod modulus × ZMod modulus) from Fintype.card_pos)
    (show 0 < Fintype.card (Fin rank → ZMod modulus) from Fintype.card_pos)
    (fun data : ZMod modulus × ZMod modulus =>
      fun _tail : Fin rank → ZMod modulus =>
        ∏ omitted, functions omitted
          (data.1 + (omitted.val : ZMod modulus) * data.2))
  rw [show simplexConfigurationAverage hModulus functions =
      typeAverage Fintype.card_pos (fun point =>
        ∏ omitted, functions omitted (simplexValue omitted point)) by rfl]
  rw [show (fun point => ∏ omitted, functions omitted (simplexValue omitted point)) =
      (fun point => ∏ omitted, functions omitted
        ((pointEquiv point).1.1 +
          (omitted.val : ZMod modulus) * (pointEquiv point).1.2)) by
    funext point
    apply Finset.prod_congr rfl
    intro omitted _
    rw [simplexValue_eq_progression]
    rfl]
  rw [hReindex]
  rw [hProduct]
  simp only [typeAverage_const]
  have hPair := typeAverage_product
    (show 0 < Fintype.card (ZMod modulus) from Fintype.card_pos)
    (show 0 < Fintype.card (ZMod modulus) from Fintype.card_pos)
    (fun start step => ∏ omitted, functions omitted
      (start + (omitted.val : ZMod modulus) * step))
  simpa only [progressionConfigurationAverage, zmodProductAverage, zmodAverage] using hPair

theorem weightedProgressionCount_eq_simplexConfigurationAverage
    {rank modulus : ℕ} (hModulus : 0 < modulus) (weight : ZMod modulus → ℝ) :
    weightedProgressionCount hModulus (rank + 2) weight =
      simplexConfigurationAverage (rank := rank) hModulus
        (fun _ : Fin (rank + 2) => weight) := by
  rw [simplexConfigurationAverage_eq_progressionConfigurationAverage]
  rfl

end Submission.APSimplex
