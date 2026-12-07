import Mathlib
import ChallengeDeps
import Submission.Lib.ModTwoCech
import Submission.Obl.Weinstein__goodCoverModTwoPairing.Pairing
set_option linter.unusedVariables false

open Submission.Lib.ModTwoCech Submission.Lib.ModTwoSingularChains
open Submission.Lib.SmallSingularCochain (singular)
open Submission.Obl.Weinstein__goodCoverModTwoPairing

theorem Submission.Weinstein.goodCoverModTwoPairing : ∀ (X : Type*) [TopologicalSpace X] [T2Space X] [CompactSpace X] (V : Submission.Lib.ModTwoCech.Cover X) (w : Submission.Lib.ModTwoCech.Cover.TwoCochain V), Submission.Lib.ModTwoCech.Cover.IsGood V → Submission.Lib.ModTwoCech.Cover.IsTwoCocycle V w → ∃ L : Submission.Lib.ModTwoCech.H2 X →ₗ[ZMod 2] ZMod 2, (L = 0 → Submission.Lib.ModTwoCech.Cover.IsCoboundary V w) ∧ ∀ (s : Set X) [CompactSpace s], Submission.Lib.ModTwoCech.Cover.ExactOver V w (Subtype.val : s → X) → ∀ y : Submission.Lib.ModTwoCech.H2 s, L (Submission.Lib.ModTwoCech.inclusion s y) = 0 := by
  intro X _ _ _ V w hgood hw
  obtain ⟨L, hL⟩ := pairing_of_closed V (evaluate (singular V w)) (closed_on_small V w hw)
  refine ⟨L, ?_, ?_⟩
  · intro hzero
    obtain ⟨p, hp⟩ := primitive_of_pairing_zero V (evaluate (singular V w)) (by
      intro c hc
      rw [← hL c hc, hzero]
      rfl)
    exact cech_exact_of_primitive V w hw hgood p hp
  · intro s _ hex y
    exact pairing_inclusion V w hw L hL s hex y
