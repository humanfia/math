import Submission.LocalBijection

open LeanEval.Combinatorics.HoneycombConnectiveConstant

namespace Submission.LocalPair

open Submission.Helpers Submission.MidEdge Submission.Phase Submission.Geometry Submission.Observable
  Submission.WalkOperations Submission.LocalCancellation Submission.LocalPartition
  Submission.LoopReversal Submission.LoopWinding Submission.MixedContour Submission.CycleTopology
  Submission.HoneycombCycleSupport Submission.LoopPartition Submission.LocalConfiguration
  Submission.LocalBijection

noncomputable instance (domain : FiniteDomain) (startEdge : HoneycombEdge)
    (vertex : HoneycombVertex) :
    Fintype (FinalLoopLocalWalk domain startEdge vertex) := Fintype.ofFinite _

noncomputable def finalLoopPivot (domain : FiniteDomain) (startEdge : HoneycombEdge)
    (vertex : HoneycombVertex) (pair : FinalLoopLocalWalk domain startEdge vertex) :
    Fin pair.1.2.1.1 :=
  Classical.choose (exists_finalLoopClosesAt_of_not_avoids domain startEdge vertex
    pair.1.2.2.1 pair.1.1 pair.1.2.2.2 pair.2.1 pair.2.2)

lemma finalLoopPivot_closesAt (domain : FiniteDomain) (startEdge : HoneycombEdge)
    (vertex : HoneycombVertex) (pair : FinalLoopLocalWalk domain startEdge vertex) :
    FinalLoopClosesAt startEdge pair.1.2.2.1
      (finalLoopPivot domain startEdge vertex pair) := by
  exact (Classical.choose_spec (exists_finalLoopClosesAt_of_not_avoids domain startEdge vertex
    pair.1.2.2.1 pair.1.1 pair.1.2.2.2 pair.2.1 pair.2.2)).1

lemma finalLoopPivot_at (domain : FiniteDomain) (startEdge : HoneycombEdge)
    (vertex : HoneycombVertex) (pair : FinalLoopLocalWalk domain startEdge vertex) :
    vertexAtFrom (pair.1.2.2.1.startVertex startEdge) pair.1.2.2.1.directions
        (finalLoopPivot domain startEdge vertex pair).castSucc = vertex := by
  exact (Classical.choose_spec (exists_finalLoopClosesAt_of_not_avoids domain startEdge vertex
    pair.1.2.2.1 pair.1.1 pair.1.2.2.2 pair.2.1 pair.2.2)).2

lemma step_ne_self (vertex : HoneycombVertex) (direction : Fin 3) :
    step vertex direction ≠ vertex := by
  intro step_eq
  have sides_eq := congrArg HoneycombVertex.side step_eq
  rw [Submission.CycleTopology.step_side] at sides_eq
  cases vertex.side <;> simp at sides_eq

lemma localWalkConfiguration_ext {domain : FiniteDomain} {startEdge : HoneycombEdge}
    {vertex : HoneycombVertex}
    (left right : LocalWalkConfiguration domain startEdge vertex)
    (target_eq : left.1 = right.1) (length_eq : left.2.1 = right.2.1)
    (walk_eq : left.2.2.1 ≍ right.2.2.1) :
    left = right := by
  rcases left with ⟨leftTarget, leftLength, leftWalk, leftMem⟩
  rcases right with ⟨rightTarget, rightLength, rightWalk, rightMem⟩
  simp only at target_eq length_eq walk_eq
  subst rightTarget
  subst rightLength
  have walks_eq : leftWalk = rightWalk := heq_iff_eq.mp walk_eq
  subst rightWalk
  rfl

noncomputable def reverseFinalLoopLocalWalk (domain : FiniteDomain)
    (startEdge : HoneycombEdge) (vertex : HoneycombVertex)
    (pair : FinalLoopLocalWalk domain startEdge vertex) :
    FinalLoopLocalWalk domain startEdge vertex := by
  let pivot := finalLoopPivot domain startEdge vertex pair
  let reversedWalk := reverseFinalLoop pair.1.2.2.1 pivot
  have closureData := reverseFinalLoop_closure_data domain startEdge vertex pair.1.2.2.1
    pair.1.1 pivot pair.1.2.2.2
    (finalLoopPivot_closesAt domain startEdge vertex pair)
    (finalLoopPivot_at domain startEdge vertex pair)
  let configuration : LocalWalkConfiguration domain startEdge vertex :=
    ⟨pair.1.2.2.1.directions pivot, pair.1.2.1, ⟨reversedWalk, closureData.1⟩⟩
  refine ⟨configuration, ?_, ?_⟩
  · intro endVertex_eq
    have reverseClosing := closureData.2.1
    unfold FinalLoopClosesAt at reverseClosing
    rw [closureData.2.2, endVertex_eq] at reverseClosing
    exact step_ne_self vertex reversedWalk.endDirection reverseClosing
  · intro reverseAvoids
    exact reverseAvoids pivot.castSucc closureData.2.2

lemma reverseFinalLoopLocalWalk_pivot (domain : FiniteDomain)
    (startEdge : HoneycombEdge) (vertex : HoneycombVertex)
    (pair : FinalLoopLocalWalk domain startEdge vertex) :
    finalLoopPivot domain startEdge vertex (reverseFinalLoopLocalWalk domain startEdge vertex pair) =
      finalLoopPivot domain startEdge vertex pair := by
  let pivot := finalLoopPivot domain startEdge vertex pair
  let reversedPair := reverseFinalLoopLocalWalk domain startEdge vertex pair
  apply finalLoopPivot_unique startEdge reversedPair.1.2.2.1 vertex
    (mem_domainMidEdgeWalksTo_iff.mp reversedPair.1.2.2.2).1
  · exact finalLoopPivot_at domain startEdge vertex reversedPair
  · change vertexAtFrom
      ((reverseFinalLoop pair.1.2.2.1 pivot).startVertex startEdge)
      (reverseFinalLoop pair.1.2.2.1 pivot).directions pivot.castSucc = vertex
    exact reverseFinalLoop_pivot_at startEdge pair.1.2.2.1 vertex pivot
      (finalLoopPivot_at domain startEdge vertex pair)

@[simp]
theorem reverseFinalLoopLocalWalk_involutive (domain : FiniteDomain)
    (startEdge : HoneycombEdge) (vertex : HoneycombVertex)
    (pair : FinalLoopLocalWalk domain startEdge vertex) :
    reverseFinalLoopLocalWalk domain startEdge vertex
        (reverseFinalLoopLocalWalk domain startEdge vertex pair) = pair := by
  apply Subtype.ext
  apply localWalkConfiguration_ext
  · change
      (reverseFinalLoop pair.1.2.2.1 (finalLoopPivot domain startEdge vertex pair)).directions
          (finalLoopPivot domain startEdge vertex
            (reverseFinalLoopLocalWalk domain startEdge vertex pair)) = pair.1.1
    rw [reverseFinalLoopLocalWalk_pivot]
    rw [reverseFinalLoop_direction_pivot]
    exact endDirection_eq_of_endEdge_eq_incident startEdge pair.1.2.2.1 vertex pair.1.1
      (mem_domainMidEdgeWalksTo_iff.mp pair.1.2.2.2).2.2
  · apply Fin.ext
    rfl
  · apply heq_iff_eq.mpr
    change reverseFinalLoop
      (reverseFinalLoop pair.1.2.2.1 (finalLoopPivot domain startEdge vertex pair))
      (finalLoopPivot domain startEdge vertex
        (reverseFinalLoopLocalWalk domain startEdge vertex pair)) = pair.1.2.2.1
    rw [reverseFinalLoopLocalWalk_pivot]
    exact reverseFinalLoop_involutive pair.1.2.2.1
      (finalLoopPivot domain startEdge vertex pair)

noncomputable def finalLoopReversalEquiv (domain : FiniteDomain)
    (startEdge : HoneycombEdge) (vertex : HoneycombVertex) :
    FinalLoopLocalWalk domain startEdge vertex ≃ FinalLoopLocalWalk domain startEdge vertex where
  toFun := reverseFinalLoopLocalWalk domain startEdge vertex
  invFun := reverseFinalLoopLocalWalk domain startEdge vertex
  left_inv := reverseFinalLoopLocalWalk_involutive domain startEdge vertex
  right_inv := reverseFinalLoopLocalWalk_involutive domain startEdge vertex

noncomputable def finalLoopBaseWinding (domain : FiniteDomain)
    (startEdge : HoneycombEdge) (vertex : HoneycombVertex)
    (pair : FinalLoopLocalWalk domain startEdge vertex) : ℝ :=
  directionWinding (reversalPrefix startEdge pair.1.2.2.1
    (finalLoopPivot domain startEdge vertex pair))

def FinalLoopPairingLaw (domain : FiniteDomain) (startEdge : HoneycombEdge)
    (vertex : HoneycombVertex) (pair : FinalLoopLocalWalk domain startEdge vertex) : Prop :=
  let reversedPair := reverseFinalLoopLocalWalk domain startEdge vertex pair
  let incoming := reversalIncoming startEdge pair.1.2.2.1
    (finalLoopPivot domain startEdge vertex pair)
  let baseWinding := finalLoopBaseWinding domain startEdge vertex pair
  (pair.1.2.2.1.endDirection = nextDirection incoming ∧
      reversedPair.1.2.2.1.endDirection = previousDirection incoming ∧
      midEdgeWinding startEdge pair.1.2.2.1 = baseWinding - 4 * Real.pi / 3 ∧
      midEdgeWinding startEdge reversedPair.1.2.2.1 = baseWinding + 4 * Real.pi / 3) ∨
    (reversedPair.1.2.2.1.endDirection = nextDirection incoming ∧
      pair.1.2.2.1.endDirection = previousDirection incoming ∧
      midEdgeWinding startEdge reversedPair.1.2.2.1 = baseWinding - 4 * Real.pi / 3 ∧
      midEdgeWinding startEdge pair.1.2.2.1 = baseWinding + 4 * Real.pi / 3)

def FinalLoopOrientationLaw (domain : FiniteDomain) (startEdge : HoneycombEdge)
    (vertex : HoneycombVertex) (pair : FinalLoopLocalWalk domain startEdge vertex) : Prop :=
  let pivot := finalLoopPivot domain startEdge vertex pair
  let incoming := reversalIncoming startEdge pair.1.2.2.1 pivot
  (pair.1.2.2.1.directions pivot = nextDirection incoming ∧
      pair.1.2.2.1.endDirection = previousDirection incoming ∧
      cyclicHeadingTurnCount (reversalCycleHeadingCode startEdge pair.1.2.2.1 pivot) = 12) ∨
    (pair.1.2.2.1.directions pivot = previousDirection incoming ∧
      pair.1.2.2.1.endDirection = nextDirection incoming ∧
      cyclicHeadingTurnCount (reversalCycleHeadingCode startEdge pair.1.2.2.1 pivot) = -12)

def FinalLoopHasMismatchedOrientation (domain : FiniteDomain) (startEdge : HoneycombEdge)
    (vertex : HoneycombVertex) (pair : FinalLoopLocalWalk domain startEdge vertex) : Prop :=
  let pivot := finalLoopPivot domain startEdge vertex pair
  let incoming := reversalIncoming startEdge pair.1.2.2.1 pivot
  (pair.1.2.2.1.directions pivot = nextDirection incoming ∧
      pair.1.2.2.1.endDirection = previousDirection incoming ∧
      cyclicHeadingTurnCount (reversalCycleHeadingCode startEdge pair.1.2.2.1 pivot) = -12) ∨
    (pair.1.2.2.1.directions pivot = previousDirection incoming ∧
      pair.1.2.2.1.endDirection = nextDirection incoming ∧
      cyclicHeadingTurnCount (reversalCycleHeadingCode startEdge pair.1.2.2.1 pivot) = 12)

theorem finalLoopOrientationLaw_of_not_mismatched (domain : FiniteDomain)
    (startEdge : HoneycombEdge) (vertex : HoneycombVertex)
    (pair : FinalLoopLocalWalk domain startEdge vertex)
    (notMismatched : ¬FinalLoopHasMismatchedOrientation domain startEdge vertex pair) :
    FinalLoopOrientationLaw domain startEdge vertex pair := by
  let pivot := finalLoopPivot domain startEdge vertex pair
  have closing := finalLoopPivot_closesAt domain startEdge vertex pair
  have valid := (mem_domainMidEdgeWalksTo_iff.mp pair.1.2.2.2).1
  have terminalCases := finalLoop_terminal_direction_cases startEdge pair.1.2.2.1 pivot
    closing valid
  have signedRotation := exists_signed_cycle_rotation startEdge pair.1.2.2.1 pivot closing valid
  change ¬FinalLoopHasMismatchedOrientation domain startEdge vertex pair at notMismatched
  dsimp only [FinalLoopHasMismatchedOrientation] at notMismatched
  change FinalLoopOrientationLaw domain startEdge vertex pair
  dsimp only [FinalLoopOrientationLaw]
  rcases terminalCases with firstCase | secondCase
  · rcases signedRotation with positiveRotation | negativeRotation
    · exact Or.inl ⟨firstCase.1, firstCase.2, positiveRotation⟩
    · exact False.elim (notMismatched (Or.inl
        ⟨firstCase.1, firstCase.2, negativeRotation⟩))
  · rcases signedRotation with positiveRotation | negativeRotation
    · exact False.elim (notMismatched (Or.inr
        ⟨secondCase.1, secondCase.2, positiveRotation⟩))
    · exact Or.inr ⟨secondCase.1, secondCase.2, negativeRotation⟩

theorem finalLoopPairingLaw_of_orientation (domain : FiniteDomain)
    (startEdge : HoneycombEdge) (vertex : HoneycombVertex)
    (pair : FinalLoopLocalWalk domain startEdge vertex)
    (orientation : FinalLoopOrientationLaw domain startEdge vertex pair) :
    FinalLoopPairingLaw domain startEdge vertex pair := by
  let pivot := finalLoopPivot domain startEdge vertex pair
  let walk := pair.1.2.2.1
  have closing := finalLoopPivot_closesAt domain startEdge vertex pair
  have valid := (mem_domainMidEdgeWalksTo_iff.mp pair.1.2.2.2).1
  change FinalLoopOrientationLaw domain startEdge vertex pair at orientation
  dsimp only [FinalLoopOrientationLaw] at orientation
  change FinalLoopPairingLaw domain startEdge vertex pair
  dsimp only [FinalLoopPairingLaw, finalLoopBaseWinding]
  rcases orientation with
    ⟨firstDirection, lastDirection, positiveRotation⟩ |
      ⟨firstDirection, lastDirection, negativeRotation⟩
  · right
    have windingShifts := paired_winding_shifts_of_positive_cycle_rotation closing valid
      firstDirection lastDirection positiveRotation
    refine ⟨?_, lastDirection, ?_, windingShifts.1⟩
    · change (reverseFinalLoop walk pivot).endDirection =
        nextDirection (reversalIncoming startEdge walk pivot)
      rw [reverseFinalLoop_endDirection]
      exact firstDirection
    · change midEdgeWinding startEdge (reverseFinalLoop walk pivot) = _
      exact windingShifts.2
  · left
    have windingShifts := paired_winding_shifts_of_negative_cycle_rotation closing valid
      firstDirection lastDirection negativeRotation
    refine ⟨lastDirection, ?_, windingShifts.1, ?_⟩
    · change (reverseFinalLoop walk pivot).endDirection =
        previousDirection (reversalIncoming startEdge walk pivot)
      rw [reverseFinalLoop_endDirection]
      exact firstDirection
    · change midEdgeWinding startEdge (reverseFinalLoop walk pivot) = _
      exact windingShifts.2

lemma finalLoop_target_eq_endDirection (domain : FiniteDomain) (startEdge : HoneycombEdge)
    (vertex : HoneycombVertex) (pair : FinalLoopLocalWalk domain startEdge vertex) :
    pair.1.1 = pair.1.2.2.1.endDirection := by
  exact (endDirection_eq_of_endEdge_eq_incident startEdge pair.1.2.2.1 vertex pair.1.1
    (mem_domainMidEdgeWalksTo_iff.mp pair.1.2.2.2).2.2).symm

lemma localWalkContribution_eq_endDirection (domain : FiniteDomain)
    (startEdge : HoneycombEdge) (vertex : HoneycombVertex)
    (configuration : LocalWalkConfiguration domain startEdge vertex) :
    localWalkContribution domain startEdge vertex configuration =
      localDisplacement vertex configuration.2.2.1.endDirection *
        walkWeight startEdge configuration.2.2.1 := by
  unfold localWalkContribution
  have endDirection_eq := endDirection_eq_of_endEdge_eq_incident startEdge
    configuration.2.2.1 vertex configuration.1
    (mem_domainMidEdgeWalksTo_iff.mp configuration.2.2.2).2.2
  rw [endDirection_eq]

theorem finalLoop_pair_contribution_cancellation (domain : FiniteDomain)
    (startEdge : HoneycombEdge) (vertex : HoneycombVertex)
    (pair : FinalLoopLocalWalk domain startEdge vertex)
    (pairingLaw : FinalLoopPairingLaw domain startEdge vertex pair) :
    localWalkContribution domain startEdge vertex pair.1 +
      localWalkContribution domain startEdge vertex
        (reverseFinalLoopLocalWalk domain startEdge vertex pair).1 = 0 := by
  let reversedPair := reverseFinalLoopLocalWalk domain startEdge vertex pair
  let pivot := finalLoopPivot domain startEdge vertex pair
  let incoming := reversalIncoming startEdge pair.1.2.2.1 pivot
  let baseWinding := finalLoopBaseWinding domain startEdge vertex pair
  rw [localWalkContribution_eq_endDirection domain startEdge vertex pair.1,
    localWalkContribution_eq_endDirection domain startEdge vertex reversedPair.1]
  change
    localDisplacement vertex pair.1.2.2.1.endDirection *
        (((criticalFugacity ^ (pair.1.2.1.1 + 1) : ℝ) : ℂ) *
          cis (-(5 / 8 : ℝ) * midEdgeWinding startEdge pair.1.2.2.1)) +
      localDisplacement vertex reversedPair.1.2.2.1.endDirection *
        (((criticalFugacity ^ (pair.1.2.1.1 + 1) : ℝ) : ℂ) *
          cis (-(5 / 8 : ℝ) * midEdgeWinding startEdge reversedPair.1.2.2.1)) = 0
  change FinalLoopPairingLaw domain startEdge vertex pair at pairingLaw
  dsimp only [FinalLoopPairingLaw, reversedPair, incoming, baseWinding] at pairingLaw
  rcases pairingLaw with
    ⟨pairDirection, reversedDirection, pairWinding, reversedWinding⟩ |
      ⟨reversedDirection, pairDirection, reversedWinding, pairWinding⟩
  · rw [pairDirection, reversedDirection, pairWinding, reversedWinding]
    exact local_pair_cancellation vertex incoming baseWinding
      (criticalFugacity ^ (pair.1.2.1.1 + 1))
  · rw [pairDirection, reversedDirection, pairWinding, reversedWinding]
    simpa only [add_comm] using local_pair_cancellation vertex incoming baseWinding
      (criticalFugacity ^ (pair.1.2.1.1 + 1))

theorem finalLoopContribution_sum_eq_zero (domain : FiniteDomain)
    (startEdge : HoneycombEdge) (vertex : HoneycombVertex)
    (pairingLaws : ∀ pair : FinalLoopLocalWalk domain startEdge vertex,
      FinalLoopPairingLaw domain startEdge vertex pair) :
    ∑ pair : FinalLoopLocalWalk domain startEdge vertex,
      localWalkContribution domain startEdge vertex pair.1 = 0 := by
  let contribution : FinalLoopLocalWalk domain startEdge vertex → ℂ :=
    fun pair => localWalkContribution domain startEdge vertex pair.1
  let reversal := finalLoopReversalEquiv domain startEdge vertex
  have reindexed : (∑ pair, contribution (reversal pair)) = ∑ pair, contribution pair :=
    reversal.sum_comp contribution
  have doubled : (∑ pair, contribution pair) + ∑ pair, contribution pair = 0 := by
    calc
      (∑ pair, contribution pair) + ∑ pair, contribution pair =
          (∑ pair, contribution pair) + ∑ pair, contribution (reversal pair) := by
            rw [reindexed]
      _ = ∑ pair, (contribution pair + contribution (reversal pair)) := by
        rw [Finset.sum_add_distrib]
      _ = 0 := by
        apply Finset.sum_eq_zero
        intro pair _
        exact finalLoop_pair_contribution_cancellation domain startEdge vertex pair
          (pairingLaws pair)
  change ∑ pair, contribution pair = 0
  linear_combination (1 / 2 : ℂ) * doubled

end Submission.LocalPair
