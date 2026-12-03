-- Adapted from this LOT tree, obligation o252, session x1228, branch x1228
-- at b2da1101; original endpoint and finite-chain assembly.
import Submission.Obl.hs304_reduced_stage_chain.Endpoint

set_option autoImplicit false

namespace Submission.Obl.hs304_reduced_stage_chain

open Submission.Lib.HS304SheafWitt Submission.Lib.HS304SphereWittInputs
open Submission.Lib.HS304PoleRowInputs Submission.Lib.HS304SupportedWittStages
open Submission.Lib.HS304CharacterLattice Submission.Lib.HS304FiniteAlgebra

noncomputable section

/-- Reversing the fixed stages gives the finite comparison chain. -/
theorem stage_chain {j : ℕ} (T : Geometry j)
    (h0 : Subsingleton (testWittGroup T TestSpace.point))
    (hbase : HasExponentBound (reducedStage T (2 * j + 3) (2 * j + 3)).map 1)
    (hstep : DenseDoubling → ∀ k : ℕ, k < 2 * j + 3 →
      Nonempty (DenseSquare (reducedStage T (2 * j + 3) (k + 1))
        (reducedStage T (2 * j + 3) k))) :
    ∃ E : ℕ → Comparison.{1}, HasExponentBound (E 0).map 1 ∧
      (DenseDoubling → Nonempty (∀ n : ℕ, n < 2 * j + 3 → DenseSquare (E n) (E (n + 1)))) ∧
      ∃ (a : (E (2 * j + 3)).source ≃+ SemialgebraicWittGroup T)
        (b : (E (2 * j + 3)).target ≃+ sphereGroup T),
        ∀ x, semialgebraicComparison T (a x) = b ((E (2 * j + 3)).map x) := by
  classical
  let d := 2 * j + 3
  let E : ℕ → Comparison.{1} := fun n => reducedStage T d (d - n)
  refine ⟨E, ?_, ?_, ?_⟩
  · simpa only [E, Nat.sub_zero] using hbase
  · intro doubling
    refine ⟨fun n hn => ?_⟩
    have hk : d - (n + 1) < 2 * j + 3 := by dsimp [d]; omega
    have hi : d - (n + 1) + 1 = d - n := by dsimp [d]; omega
    simpa only [E, hi] using Classical.choice (hstep doubling (d - (n + 1)) hk)
  · have hd : E (2 * j + 3) = reducedStage T (2 * j + 3) 0 := by
      dsimp only [E, d]
      rw [Nat.sub_self]
    rw [hd]
    exact reduced_endpoint T h0

end
end Submission.Obl.hs304_reduced_stage_chain
