/-
Adapted from: here:o063
Finite root composition on the original particle law, written in this workspace.
-/

import Submission.Lib.BR3RootSupremum.Mixtures
import Submission.Lib.BR3RootSupremum.ApertureData

namespace Submission.Lib.BR3RootSupremum

open Finset
open Submission.Lib.BR3Transport

/-- Exact finite recoding preserves every actual-time fiber, including
repeated time values. -/
theorem fiberMass_comp_equiv {A B X : Type*} [Fintype A] [Fintype B] [DecidableEq X]
    (E : A ≃ B) (p : B → ℝ) (c : B → X) (x : X) :
    fiberMass (fun a => p (E a)) (fun a => c (E a)) x = fiberMass p c x :=
  E.sum_comp (fun b => if c b = x then p b else 0)

theorem tableInformation_comp_equiv {I A B : Type*} [Fintype I] [Fintype A] [Fintype B]
    (E : A ≃ B) (p : I → B → ℝ) :
    tableInformation (fun i a => p i (E a)) = tableInformation p := by
  have hrow (i : I) := E.sum_comp (p i)
  have hjoint (i : I) := E.sum_comp (fun b => Real.negMulLog (p i b))
  have hcol := E.sum_comp (fun b => Real.negMulLog (∑ i, p i b))
  unfold tableInformation massEntropy
  simp only [Fintype.sum_prod_type, Function.uncurry_apply_pair]
  simp_rw [hrow, hjoint]
  rw [hcol]

theorem transportScore_comp_equiv {I A B X : Type*}
    [Fintype I] [Fintype A] [Fintype B] [DecidableEq X]
    (E : A ≃ B) (ρ : ℝ) (ω : B → ℝ) (p : I → B → ℝ) (μ : I → ℝ) (c : B → X) :
    transportScore ρ (fun a => ω (E a)) (fun i a => p i (E a)) μ (fun a => c (E a)) =
      transportScore ρ ω p μ c := by
  unfold transportScore
  simp_rw [fiberMass_comp_equiv E]
  rw [tableInformation_comp_equiv E]
  have hweight (i : I) := E.sum_comp (fun b => p i b * ω b)
  have htime (i : I) := E.sum_comp (fun b => p i b * Real.log (fiberMass (p i) c (c b) / μ i))
  simp_rw [hweight, htime]

/-- Adding local root labels does not change the actual-time conditional
entropy: time is still the original coarse time of the conditioning part. -/
theorem conditional_time_join_eq {I J X : Type*} [Fintype I] [Fintype J]
    {K : J → Type*} [∀ j, Fintype (K j)] [DecidableEq X]
    (π : J → ℝ) (p : ∀ j, I → K j → ℝ) (μ : I → ℝ) (c : J → X) :
    (∑ i, ∑ jk : Sigma K, (π jk.1 * p jk.1 i jk.2) *
      Real.log (fiberMass (fun jk : Sigma K => π jk.1 * p jk.1 i jk.2)
        (fun jk => c jk.1) (c jk.1) / μ i)) =
    (∑ i, ∑ j, (π j * ∑ k, p j i k) *
      Real.log (fiberMass (fun j => π j * ∑ k, p j i k) c (c j) / μ i)) := by
  classical
  have hfiber (i : I) (x : X) :
      fiberMass (fun jk : Sigma K => π jk.1 * p jk.1 i jk.2) (fun jk => c jk.1) x =
        fiberMass (fun j => π j * ∑ k, p j i k) c x := by
    unfold fiberMass
    rw [Fintype.sum_sigma]
    apply sum_congr rfl
    intro j _
    by_cases hj : c j = x <;> simp [hj, ← mul_sum]
  simp_rw [hfiber]
  simp only [Fintype.sum_sigma, ← sum_mul, ← mul_sum]

/-- Exact score of conditional root composition. Both information and time
contributions are calculated on the retained conditioning law. -/
theorem root_mixture_transportScore {I J X : Type*} [Fintype I] [Fintype J]
    {K : J → Type*} [∀ j, Fintype (K j)] [DecidableEq X]
    (ρ W : ℝ) (π : J → ℝ) (p : ∀ j, I → K j → ℝ)
    (ω : ∀ j, K j → ℝ) (μ : I → ℝ) (c : J → X)
    (hπsum : ∑ j, π j = 1) (hprob : ∀ j, ∑ i, ∑ k, p j i k = 1) :
    transportScore ρ (fun jk : Sigma K => W + ω jk.1 jk.2)
      (fun i jk => π jk.1 * p jk.1 i jk.2) μ (fun jk => c jk.1) =
      W + (∑ j, π j * ((∑ i, ∑ k, p j i k * ω j k) -
        tableInformation (p j) / Real.log (1 / ρ))) -
        tableInformation (fun i j => π j * ∑ k, p j i k) / Real.log (1 / ρ) -
        2 * (∑ i, ∑ j, (π j * ∑ k, p j i k) *
          Real.log (fiberMass (fun j => π j * ∑ k, p j i k) c (c j) / μ i)) / Real.log (1 / ρ) := by
  have hsum : (∑ i, ∑ jk : Sigma K, π jk.1 * p jk.1 i jk.2) = 1 := by
    simp only [Fintype.sum_sigma]
    rw [sum_comm]
    simp_rw [← mul_sum, hprob, mul_one]
    exact hπsum
  have hw : (∑ i, ∑ jk : Sigma K, (π jk.1 * p jk.1 i jk.2) * ω jk.1 jk.2) =
      ∑ j, π j * ∑ i, ∑ k, p j i k * ω j k := by
    simp only [Fintype.sum_sigma, mul_assoc]
    rw [sum_comm]
    simp_rw [← mul_sum]
  have hweight : (∑ i, ∑ jk : Sigma K, (π jk.1 * p jk.1 i jk.2) * (W + ω jk.1 jk.2)) =
      W + ∑ j, π j * ∑ i, ∑ k, p j i k * ω j k := by
    simp_rw [mul_add, sum_add_distrib]
    simp only [← sum_mul]
    rw [hsum, one_mul, hw]
  unfold transportScore
  rw [hweight, tableInformation_join π p hprob, conditional_time_join_eq]
  simp only [mul_sub, ← mul_div_assoc, sum_sub_distrib, ← sum_div, add_div]
  ring

/-- The exact frozen aperture score is the canonical information/time score. -/
theorem ApertureData.score_eq_transportScore {ρ t L γ : ℝ} (F : ApertureData ρ t L) :
    F.score γ = transportScore ρ (fun j => apertureWeight γ (F.b j) (F.a j)) F.p F.μ F.c := by
  have hweight : (∑ j, (∑ i, F.p i j) * apertureWeight γ (F.b j) (F.a j)) =
      ∑ i, ∑ j, F.p i j * apertureWeight γ (F.b j) (F.a j) := by
    simp_rw [sum_mul]
    rw [sum_comm]
  unfold ApertureData.score apertureTableScore transportScore
  rw [hweight, tableInformation_eq_sum F.p F.nonneg]
  simp_rw [F.row]
  unfold Submission.Lib.BR3RateModel.logTransport fiberMass
  simp only [mul_add, mul_left_comm, sum_add_distrib, ← mul_sum, add_div]
  ring

end Submission.Lib.BR3RootSupremum
