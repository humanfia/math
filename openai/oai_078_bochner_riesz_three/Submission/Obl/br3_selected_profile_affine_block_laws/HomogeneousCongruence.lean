/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/HomogeneousCongruence.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.SurpriseComparison
import Submission.Lib.BR3Homogenization.ProfileSelection

namespace Submission.Obl.br3_selected_profile_affine_block_laws

open Finset Filter Topology
open Submission.Lib.BR3Homogenization.FiniteObservations
open Submission.Lib.BR3Homogenization.ProfileSelection
open Submission.Obl.br3_isotropic_uniform_rate_gap
open scoped Classical

/-- Sampled surprise depends only on the two actual observation
partitions, allowing different finite image alphabets and codings. -/
theorem finite_surprise_congr_partitions {Ω A B A' B' : Type*}
    [Fintype Ω] [Fintype A] [Fintype B] [Fintype A'] [Fintype B']
    (p : Ω → ℝ) (X : Ω → A) (Y : Ω → B) (X' : Ω → A') (Y' : Ω → B')
    (hX : ∀ ω ω', X ω' = X ω ↔ X' ω' = X' ω)
    (hY : ∀ ω ω', Y ω' = Y ω ↔ Y' ω' = Y' ω) (ρ : ℝ) (ω : Ω) :
    surprise ρ p X Y ω = surprise ρ p X' Y' ω := by
  have hp := Obs.fiberMass_congr p X X' hX ω
  have hj := Obs.fiberMass_congr p (fun ω => (X ω, Y ω)) (fun ω => (X' ω, Y' ω))
    (fun ω ω' => by simp only [Prod.mk.injEq]; exact and_congr (hX ω ω') (hY ω ω')) ω
  simp only [transport_fiberMass_eq_information] at hp hj
  simp only [surprise, Submission.Lib.BR3Homogenization.Homogenization.conditionalSurprise,
    table_row, table, hp, hj]

/-- Homogeneity survives an exact recoding of either observation, even
when the finite alphabets and their equality deciders change. -/
theorem homogeneous_congr_partitions {Ω A B A' B' : ℕ → Type*}
    [∀ n, Fintype (Ω n)] [∀ n, Fintype (A n)] [∀ n, Fintype (B n)]
    [∀ n, Fintype (A' n)] [∀ n, Fintype (B' n)]
    (ρ : ℕ → ℝ) (p : ∀ n, Ω n → ℝ)
    (X : ∀ n, Ω n → A n) (Y : ∀ n, Ω n → B n)
    (X' : ∀ n, Ω n → A' n) (Y' : ∀ n, Ω n → B' n)
    (hX : ∀ n ω ω', X n ω' = X n ω ↔ X' n ω' = X' n ω)
    (hY : ∀ n ω ω', Y n ω' = Y n ω ↔ Y' n ω' = Y' n ω) {d : ℝ}
    (H : Homogeneous ρ p X Y d) : Homogeneous ρ p X' Y' d := by
  have heq (n : ℕ) : (fun ω => surprise (ρ n) (p n) (X n) (Y n) ω) =
      (fun ω => surprise (ρ n) (p n) (X' n) (Y' n) ω) :=
    funext fun ω => finite_surprise_congr_partitions (p n) (X n) (Y n) (X' n) (Y' n) (hX n) (hY n) (ρ n) ω
  constructor
  · have hh := H.1
    simpa only [entropy_eq_expectation, heq] using hh
  · intro δ hδ
    simpa only [heq] using H.2 δ hδ

end Submission.Obl.br3_selected_profile_affine_block_laws
