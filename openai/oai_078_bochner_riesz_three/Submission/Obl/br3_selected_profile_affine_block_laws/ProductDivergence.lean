/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 921bfed240d12d589ba770fc0ea8c1a92265b9a6.
Source: Submission/Obl/br3_selected_critical_information_profile/ProductDivergence.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0559, commit 4f318fa8331db569ae5f96df32cb75d5695cb7c0.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/ProductDivergence.lean. All previous attributions retained below.
Relocated to o134 by x0483.
-/

/-
Adapted from this LOT tree, obligation o040, branch x0145, commit 1b85da7461792b52846f51f5ea9054f641124932.
Source: Submission/Obl/br3_transport_of_cap_bounds/ProductDivergence.lean.
Relocated into o080; all previous provenance comments retained.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.FiniteProductReferences
import Submission.Lib.BR3PacketFinite.RelativeEntropy

namespace Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile

open Finset
open Submission.Lib.BR3FiniteCore
open Submission.Lib.BR3PacketFinite.Information
open scoped Classical

variable {Ω : Type*} [Fintype Ω]

theorem observationDivergence_eq_expectation {S : Type*} [Fintype S] [DecidableEq S]
    (p : Ω → ℝ) (x : Ω → S) (Λ : S → ℝ) :
    observationDivergence p x Λ =
      ∑ ω, p ω * (Real.log (fiberIn p univ x (x ω)) - Real.log (Λ (x ω))) := by
  unfold observationDivergence
  simpa only [← finiteCore_fiberIn_eq_information] using
    fiber_sum_mul p x (fun s => Real.log (fiberIn p univ x s) - Real.log (Λ s))

/-- Gibbs' inequality for an actual finite observed law and a probability
reference, including null observed symbols. -/
theorem observationDivergence_nonneg {S : Type*} [Fintype S] [DecidableEq S]
    (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1)
    (x : Ω → S) (Λ : S → ℝ) (hΛ : ∀ s, 0 ≤ Λ s) (hΛ1 : ∑ s, Λ s = 1)
    (hac : ∀ s, Λ s = 0 → fiberIn p univ x s = 0) :
    0 ≤ observationDivergence p x Λ := by
  apply relativeEntropy_nonneg Λ (fun s => fiberIn p univ x s) hΛ
    (fun s => fiberIn_nonneg hp _ _ s) hΛ1 ((finiteCore_fiber_total p x).trans hp1)
  intro s hs
  exact lt_of_le_of_ne (hΛ s) (fun h => hs.ne' (hac s h.symm))

section Information

variable [MeasurableSpace Ω] [MeasurableSingletonClass Ω]

theorem pairProductReference_divergence
    {P Θ : Type*} [Fintype P] [Fintype Θ] [DecidableEq P] [DecidableEq Θ]
    [MeasurableSpace P] [MeasurableSingletonClass P]
    [MeasurableSpace Θ] [MeasurableSingletonClass Θ]
    (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1)
    (particle : Ω → P) (θ : Ω → Θ) :
    observationDivergence p (fun ω => (particle ω, θ ω)) (pairProductReference p particle θ) =
      mutualInformation (tableMeasure p) particle θ := by
  rw [observationDivergence_eq_expectation, mutual_table_eq_sum p hp hp1]
  simp only [← finiteCore_fiberIn_eq_information]
  apply sum_congr rfl
  intro ω _
  by_cases hzero : p ω = 0
  · simp only [hzero, zero_mul]
  · have hpos : 0 < p ω := lt_of_le_of_ne (hp ω) (Ne.symm hzero)
    have hjoint : 0 < fiberIn p univ (fun ω => (particle ω, θ ω)) (particle ω, θ ω) := by
      rw [finiteCore_fiberIn_eq_information]
      exact fiber_mass_pos p hp _ ω hpos
    have hP : 0 < fiberIn p univ particle (particle ω) := by
      rw [finiteCore_fiberIn_eq_information]
      exact fiber_mass_pos p hp _ ω hpos
    have hθ : 0 < fiberIn p univ θ (θ ω) := by
      rw [finiteCore_fiberIn_eq_information]
      exact fiber_mass_pos p hp _ ω hpos
    rw [Real.log_div hjoint.ne' (mul_pos hP hθ).ne']
    rfl

lemma conditional_table_fiberIn
    {S T : Type*} [Fintype S] [Fintype T] [DecidableEq S] [DecidableEq T]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace T] [MeasurableSingletonClass T]
    (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1)
    (x : Ω → S) (θ : Ω → T) :
    conditional (tableMeasure p) x θ =
      ∑ ω, p ω * (Real.log (fiberIn p univ θ (θ ω)) -
        Real.log (fiberIn p univ (fun ω => (θ ω, x ω)) (θ ω, x ω))) := by
  rw [conditional_table_eq_sum p hp hp1]
  simp only [← finiteCore_fiberIn_eq_information]
  apply sum_congr rfl
  intro ω _
  have hswap : fiberIn p univ (fun ω => (x ω, θ ω)) (x ω, θ ω) =
      fiberIn p univ (fun ω => (θ ω, x ω)) (θ ω, x ω) := by
    unfold fiberIn
    simp only [Prod.mk.injEq, and_comm]
  rw [hswap]

/-- The conditional-coordinate divergence is the AVERAGE multiinformation
under the original label law. No per-label divergence is asserted. -/
theorem coordinateProductReference_divergence
    {Θ Q : Type*} [Fintype Θ] [Fintype Q] [DecidableEq Θ] [DecidableEq Q]
    [MeasurableSpace Θ] [MeasurableSingletonClass Θ]
    [MeasurableSpace Q] [MeasurableSingletonClass Q] {k : ℕ}
    (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1)
    (θ : Ω → Θ) (C : Fin k → Ω → Q) :
    observationDivergence p (fun ω => (θ ω, fun j => C j ω)) (coordinateProductReference p θ C) =
      (∑ j, conditional (tableMeasure p) (C j) θ) -
        conditional (tableMeasure p) (fun ω j => C j ω) θ := by
  rw [observationDivergence_eq_expectation]
  simp_rw [conditional_table_fiberIn p hp hp1]
  rw [sum_comm, ← sum_sub_distrib]
  apply sum_congr rfl
  intro ω _
  by_cases hzero : p ω = 0
  · simp only [hzero, zero_mul, sum_const_zero, sub_self]
  · have hpos : 0 < p ω := lt_of_le_of_ne (hp ω) (Ne.symm hzero)
    have hθpos : 0 < fiberIn p univ θ (θ ω) := by
      rw [finiteCore_fiberIn_eq_information]
      exact fiber_mass_pos p hp _ ω hpos
    have hcoords : ∀ j, 0 < fiberIn p univ (fun ω => (θ ω, C j ω)) (θ ω, C j ω) := by
      intro j
      rw [finiteCore_fiberIn_eq_information]
      exact fiber_mass_pos p hp _ ω hpos
    have hlog : Real.log (coordinateProductReference p θ C (θ ω, fun j => C j ω)) =
        Real.log (fiberIn p univ θ (θ ω)) +
          ∑ j, (Real.log (fiberIn p univ (fun ω => (θ ω, C j ω)) (θ ω, C j ω)) -
            Real.log (fiberIn p univ θ (θ ω))) := by
      unfold coordinateProductReference
      dsimp only
      rw [Real.log_mul hθpos.ne' (prod_ne_zero_iff.mpr (fun j _ => (div_pos (hcoords j) hθpos).ne')),
        Real.log_prod (fun j _ => (div_pos (hcoords j) hθpos).ne')]
      simp_rw [Real.log_div (hcoords _).ne' hθpos.ne']
    rw [hlog]
    rw [← mul_sum]
    simp only [sum_sub_distrib]
    ring

end Information
end Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile
