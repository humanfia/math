/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/RootSupportCoordinates.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o040, branch x0145, commit 4a383b99e1e74ce3684d77a3eb25d0f4e324031b.
Source: Submission/Obl/br3_transport_of_cap_bounds/RootSupportCoordinates.lean. Written in this workspace by x0145.
Relocated to o134 by x0483; imports and namespace changed to this obligation.
-/

import Submission.Lib.BR3RootSupremum.Supremum

namespace Submission.Obl.br3_selected_profile_affine_block_laws

open Finset
open Submission.Lib.BR3RootSupremum

/-- Changing particle coordinates on zero rows leaves every stochastic root
test available, with exactly the same table, depths, labels and score. -/
noncomputable def rootObservation_change_coordinates {n : ℕ} {ρ γ L : ℝ}
    {μ : Fin n → ℝ} {V A V' A' : Fin n → ℂ}
    (O : RootObservation ρ γ L μ V A)
    (hV : ∀ i, 0 < μ i → V' i = V i) (hA : ∀ i, 0 < μ i → A' i = A i) :
    RootObservation ρ γ L μ V' A' := {
  O with
  compat := by
    intro i j hij
    have hi : 0 < μ i := by
      rw [← O.row]
      exact hij.trans_le (single_le_sum (fun k _ => O.nonneg i k) (mem_univ j))
    simpa only [hV i hi, hA i hi] using O.compat i j hij
}

lemma rootObservation_change_coordinates_score {n : ℕ} {ρ γ L : ℝ}
    {μ : Fin n → ℝ} {V A V' A' : Fin n → ℂ}
    (O : RootObservation ρ γ L μ V A)
    (hV : ∀ i, 0 < μ i → V' i = V i) (hA : ∀ i, 0 < μ i → A' i = A i) :
    (rootObservation_change_coordinates O hV hA).score = O.score := rfl

/-- The finite root supremum depends only on the coordinates of positive
particle rows, so support completion introduces no root-score error. -/
theorem rootSupremum_congr_coordinates {n : ℕ} {ρ γ L : ℝ}
    {μ : Fin n → ℝ} {V A V' A' : Fin n → ℂ}
    (hV : ∀ i, 0 < μ i → V' i = V i) (hA : ∀ i, 0 < μ i → A' i = A i) :
    rootSupremum ρ γ L μ V' A' = rootSupremum ρ γ L μ V A := by
  unfold rootSupremum
  congr 1
  ext x
  constructor
  · rintro ⟨O, rfl⟩
    exact ⟨rootObservation_change_coordinates O (fun i hi => (hV i hi).symm)
      (fun i hi => (hA i hi).symm), rfl⟩
  · rintro ⟨O, rfl⟩
    exact ⟨rootObservation_change_coordinates O hV hA, rfl⟩

end Submission.Obl.br3_selected_profile_affine_block_laws
