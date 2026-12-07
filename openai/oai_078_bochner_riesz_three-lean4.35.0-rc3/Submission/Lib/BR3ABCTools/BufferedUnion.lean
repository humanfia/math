/- Adapted from: here:o088
Original-mass whole-fiber buffering, by x0331. -/
import Submission.Lib.BR3ABCTools.BufferedFibers
import Submission.Lib.BR3ABCTools.FiberMass

set_option autoImplicit false
set_option linter.unusedVariables false

namespace Submission.Lib.BR3ABCTools

/-- Buffering whole fibers retains a definite mass of their ACTUAL UNION under
the original point measure. No equal-degree or uniform-weight assumption is
needed; the source multiplicity is the only loss. -/
theorem exists_buffered_union {I X : Type*} [DecidableEq I] [DecidableEq X]
    (J : Finset I) (a : I → ℝ) (V : I → Finset X) (u : I → X → ℝ)
    (μ : X → ℝ) {r K : ℝ} (hr : 0 < r)
    (hμ : ∀ x ∈ J.biUnion V, 0 ≤ μ x)
    (hmult : ∀ x ∈ J.biUnion V, ((J.filter (fun j => x ∈ V j)).card : ℝ) ≤ K)
    (hclose : ∀ j ∈ J, ∀ x ∈ V j, |u j x - a j| ≤ r / 64) :
    ∃ (k : Fin 16) (A : Finset I), A ⊆ J ∧
      (3 / 4 : ℝ) * (∑ x ∈ J.biUnion V, μ x) ≤
        K * (∑ x ∈ A.biUnion V, μ x) ∧
      ∀ j ∈ A, ∃ n : ℤ, ∀ x ∈ V j,
        ⌊u j x / r - (k : ℕ) / (16 : ℝ)⌋ = n := by
  classical
  obtain ⟨k, A, hAJ, hmass, hbuffer⟩ := exists_buffered_whole_fibers J
    (fun j => ∑ x ∈ V j, μ x) a V u hr
    (fun j hj => Finset.sum_nonneg (fun x hx => hμ x
      (Finset.mem_biUnion.mpr ⟨j, hj, hx⟩))) hclose
  have hsub : A.biUnion V ⊆ J.biUnion V := by
    intro x hx
    obtain ⟨j, hj, hxV⟩ := Finset.mem_biUnion.mp hx
    exact Finset.mem_biUnion.mpr ⟨j, hAJ hj, hxV⟩
  have hmultA : ∀ x ∈ A.biUnion V, ((A.filter (fun j => x ∈ V j)).card : ℝ) ≤ K := by
    intro x hx
    exact (Nat.cast_le.mpr (Finset.card_le_card
      (Finset.filter_subset_filter _ hAJ))).trans (hmult x (hsub hx))
  refine ⟨k, A, hAJ, ?_, hbuffer⟩
  exact (mul_le_mul_of_nonneg_left (union_mass_le_sum_fiber_mass J V μ hμ)
    (by norm_num : (0 : ℝ) ≤ 3 / 4)).trans
      (hmass.trans (sum_fiber_mass_le_of_multiplicity A V μ
        (fun x hx => hμ x (hsub hx)) hmultA))

end Submission.Lib.BR3ABCTools
