/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/ConditionalMixture.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0448, commit 46fd597623c5.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/ConditionalMixture.lean.
The source includes the work of x0291 and the attributed x0237 standardization adapters.
Relocated to o134 by x0483; the imports and namespace now belong to this obligation.
-/

import Submission.Obl.br3_isotropic_uniform_rate_gap.Star

namespace Submission.Obl.br3_selected_profile_affine_block_laws

open Finset
open Submission.Lib.BR3Transport
open Submission.Obl.br3_isotropic_uniform_rate_gap

/-- Conditional arrays reconstruct the entire original law pointwise,
including samples whose conditioning cell has zero mass. -/
theorem conditional_law_mixture {Ω K : Type*} [Fintype Ω] [Fintype K] [DecidableEq K]
    (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (C : Ω → K) (ω : Ω) :
    (∑ q, fiberMass p C q * Obs.condLaw p C q ω) = p ω := by
  classical
  simp only [Obs.condLaw, mul_ite, mul_zero]
  rw [sum_eq_single (C ω)]
  · simp only [ite_true]
    simpa only [mul_comm] using Obs.div_fiberMass_mul hp C ω
  · intro q _ hq
    simp only [ite_eq_right (Ne.symm hq)]
  · simp

theorem conditional_cell_mass_sum {Ω K : Type*} [Fintype Ω] [Fintype K] [DecidableEq K]
    (p : Ω → ℝ) (C : Ω → K) : (∑ q, fiberMass p C q) = ∑ ω, p ω := by
  classical
  unfold fiberMass
  rw [sum_comm]
  simp

/-- The positive cells alone have full probability. This supplies the
finite conditioning index on which every conditional law is normalized. -/
theorem positive_conditional_cells_sum {Ω K : Type*} [Fintype Ω] [Fintype K] [DecidableEq K]
    (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1) (C : Ω → K) :
    (∑ q ∈ univ.filter (fun q => 0 < fiberMass p C q), fiberMass p C q) = 1 := by
  classical
  have hh : (∑ q ∈ univ.filter (fun q => 0 < fiberMass p C q), fiberMass p C q) =
      ∑ q, fiberMass p C q := by
    apply sum_subset (filter_subset _ _)
    intro q _ hq
    have hn : 0 ≤ fiberMass p C q := fiberMass_nonneg p C hp q
    have hnot : ¬0 < fiberMass p C q := by
      intro h
      exact hq (mem_filter.mpr ⟨mem_univ _, h⟩)
    exact le_antisymm (le_of_not_gt hnot) hn
  rw [hh, conditional_cell_mass_sum, hp1]

/-- The original particle marginal is the mixture of the actual
conditional particle marginals, with no independence assumption. -/
theorem conditional_particle_mixture {I J K : Type*}
    [Fintype I] [Fintype J] [Fintype K] [DecidableEq K]
    (p : I → J → ℝ) (hp : ∀ i j, 0 ≤ p i j) (C : I × J → K) (i : I) :
    (∑ q, fiberMass (Function.uncurry p) C q *
      (∑ j, Obs.condLaw (Function.uncurry p) C q (i, j))) = ∑ j, p i j := by
  simp_rw [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun j _ =>
    conditional_law_mixture (Function.uncurry p) (fun ω => hp ω.1 ω.2) C (i, j)

end Submission.Obl.br3_selected_profile_affine_block_laws
