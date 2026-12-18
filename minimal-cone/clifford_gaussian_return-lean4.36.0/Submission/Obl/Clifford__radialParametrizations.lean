import Mathlib
import ChallengeDeps
import Submission.Lib.CliffordChart
import Submission.Lib.CliffordProfile
import Submission.Lib.CliffordReturn
import Submission.Obl.Clifford__radialParametrizations.Diagonal

/-!
# Radial parametrizations of transverse profiles

Use the compact section to choose a chart of the limit. Approximate it on
each compact part of the open ball by charts for the family, extending the
charts to the rim before lifting by weighted dilations. The diagonal choice
makes the derivatives converge on every compact part of the affine slice.
-/

open Filter Submission.Obl.Clifford__radialParametrizations

theorem Submission.Clifford.radialParametrizations : ∀ (H : Submission.Lib.CliffordProfile.Profile) (P : ℕ → Submission.Lib.CliffordProfile.Profile) (N : ℕ), Submission.Lib.CliffordProfile.Admissible H → Submission.Lib.CliffordReturn.Transverse H → (∀ k ≥ N, Submission.Lib.CliffordProfile.Admissible (P k) ∧ Submission.Lib.CliffordReturn.Transverse (P k)) → Submission.Lib.CliffordChart.SliceConvergence P H → ∃ (J : Submission.Lib.CliffordProfile.Param) (A : ℕ → Submission.Lib.CliffordProfile.Param), Submission.Lib.CliffordProfile.Parametrizes H J ∧ (∀ k ≥ N, Submission.Lib.CliffordProfile.Parametrizes (P k) (A k)) ∧ Submission.Lib.CliffordChart.ParamConvergence A J := by
  intro H P N h t hp hc
  obtain ⟨F,G,hf⟩ := wholeFlat h t
  obtain ⟨J,hJ,he⟩ := realize hf h
  obtain ⟨A,hA,ha⟩ := diagonal hp
    (approximate hf he h t ((eventually_ge_atTop N).mono hp) hc)
  exact ⟨J,A,hJ,hA,ha⟩
