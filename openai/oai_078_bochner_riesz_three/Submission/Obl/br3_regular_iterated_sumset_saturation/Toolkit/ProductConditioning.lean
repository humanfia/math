import Submission.Obl.br3_isotropic_uniform_rate_gap.ObsEntropy

-- Adapted from the same LOT tree: obligation o185 (`br3_regular_small_sum_tree_inverse`),
-- session x0675, branch x0675, commit 6dbba09, file `Submission/Obl/br3_regular_small_sum_tree_inverse/ProductConditioning.lean`
-- (that session's own original code). Only the namespace and imports were renamed.

namespace Submission.Obl.br3_regular_iterated_sumset_saturation

open Finset
open Submission.Lib.BR3Transport
open Submission.Obl.br3_isotropic_uniform_rate_gap

variable {I Ω κ : Type*} [Fintype I] [DecidableEq I] [Fintype Ω] [DecidableEq κ]

/-- The mass of a coordinatewise observation factors over the product law. -/
theorem product_fiberMass (p : I → Ω → ℝ) (Q : I → Ω → κ) (z : I → κ) :
    fiberMass (fun w : I → Ω => ∏ i, p i (w i)) (fun w i => Q i (w i)) z =
      ∏ i, fiberMass (p i) (Q i) (z i) := by
  classical
  unfold fiberMass
  rw [Fintype.prod_sum]
  apply sum_congr rfl
  intro w _
  by_cases h : (fun i => Q i (w i)) = z
  · simp only [h, ↓reduceIte]
    apply prod_congr rfl
    intro i _
    simp only [congrFun h i, ↓reduceIte]
  · simp only [h, ↓reduceIte]
    symm
    obtain ⟨i, hi⟩ : ∃ i, Q i (w i) ≠ z i := by
      by_contra hn
      apply h
      funext i
      exact not_ne_iff.mp (not_exists.mp hn i)
    exact prod_eq_zero (mem_univ i) (ite_eq_right hi)

/-- Conditioning a product on all coordinate tags leaves a product of the
individual conditional laws. -/
theorem product_condLaw (p : I → Ω → ℝ) (Q : I → Ω → κ) (z : I → κ) (w : I → Ω) :
    Obs.condLaw (fun w : I → Ω => ∏ i, p i (w i)) (fun w i => Q i (w i)) z w =
      ∏ i, Obs.condLaw (p i) (Q i) (z i) (w i) := by
  classical
  rw [Obs.condLaw, product_fiberMass]
  by_cases h : (fun i => Q i (w i)) = z
  · simp only [h, ↓reduceIte]
    rw [← prod_div_distrib]
    apply prod_congr rfl
    intro i _
    simp only [Obs.condLaw, congrFun h i, ↓reduceIte]
  · simp only [h, ↓reduceIte]
    symm
    obtain ⟨i, hi⟩ : ∃ i, Q i (w i) ≠ z i := by
      by_contra hn
      apply h
      funext i
      exact not_ne_iff.mp (not_exists.mp hn i)
    apply prod_eq_zero (mem_univ i)
    simp only [Obs.condLaw, hi, ↓reduceIte]

/-- A positive-mass product tag has positive mass in every coordinate. -/
theorem product_tag_coordinate_pos (p : I → Ω → ℝ) (hp : ∀ i a, 0 ≤ p i a)
    (Q : I → Ω → κ) (z : I → κ)
    (hz : 0 < fiberMass (fun w : I → Ω => ∏ i, p i (w i)) (fun w i => Q i (w i)) z)
    (i : I) : 0 < fiberMass (p i) (Q i) (z i) := by
  rw [product_fiberMass] at hz
  have hne := (prod_ne_zero_iff.mp hz.ne') i (mem_univ i)
  exact lt_of_le_of_ne (fiberMass_nonneg (p i) (Q i) (hp i) (z i)) (Ne.symm hne)

end Submission.Obl.br3_regular_iterated_sumset_saturation
