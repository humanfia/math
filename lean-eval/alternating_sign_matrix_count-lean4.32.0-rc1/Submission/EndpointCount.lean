import Submission.EndpointFiberInverse

open scoped BigOperators

namespace Submission.Helpers

lemma card_extendedStrictChain_unreindexed (n R : ℕ) :
    Fintype.card (StrictSubsetChain (extendedBottom n R)) =
      ∑ k : Fin (n + 1),
        topRefinedCount n k *
          Nat.multichoose (R + 1) (n - k.1) := by
  rw [show
    Fintype.card (StrictSubsetChain (extendedBottom n R)) =
      Fintype.card (ExtendedChainFiber n R) by
        exact Fintype.card_congr (extendedChainFiberEquiv n R)]
  rw [Fintype.card_sigma]
  apply Finset.sum_congr rfl
  intro k _
  rw [Fintype.card_prod, card_rightRefinedASM,
    card_weakSequence]

lemma card_extendedStrictChain (n R : ℕ) :
    Fintype.card (StrictSubsetChain (extendedBottom n R)) =
      ∑ k : Fin (n + 1),
        topRefinedCount n k * Nat.multichoose (R + 1) k.1 := by
  rw [card_extendedStrictChain_unreindexed]
  calc
    (∑ k : Fin (n + 1),
        topRefinedCount n k *
          Nat.multichoose (R + 1) (n - k.1)) =
        ∑ k : Fin (n + 1),
          topRefinedCount n k.rev *
            Nat.multichoose (R + 1) (n - k.rev.1) := by
      simpa only [Fin.revPerm_apply] using
        (Equiv.sum_comp Fin.revPerm
          (fun k : Fin (n + 1) =>
            topRefinedCount n k *
              Nat.multichoose (R + 1) (n - k.1))).symm
    _ = ∑ k : Fin (n + 1),
          topRefinedCount n k *
            Nat.multichoose (R + 1) k.1 := by
      apply Finset.sum_congr rfl
      intro k _
      rw [← topRefinedCount_reflection n k]
      congr 2
      simp only [Fin.val_rev]
      omega

lemma extendedBottom_endpointRow (n R : ℕ) :
    addConst
        (finRowToInt (sortedPositions (extendedBottom n R))) 1 =
      Fin.snoc (consecutiveIntRow n)
        ((n + R + 1 : ℕ) : ℤ) := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [addConst, finRowToInt, sortedPositions_extendedBottom,
      extendedBottomRow]
  · have hj : j.1 < n := j.2
    simp [addConst, finRowToInt, sortedPositions_extendedBottom,
      extendedBottomRow, consecutiveIntRow, hj]

lemma refinedEndpointValue_nat_add (n R : ℕ) :
    refinedEndpointValue n ((n + R + 1 : ℕ) : ℤ) =
      (∑ k : Fin (n + 1),
        topRefinedCount n k * Nat.multichoose (R + 1) k.1 : ℕ) := by
  let row :=
    finRowToInt (sortedPositions (extendedBottom n R))
  calc
    refinedEndpointValue n ((n + R + 1 : ℕ) : ℤ) =
        generalizedTriangleCount (n + 1)
          (Fin.snoc (consecutiveIntRow n)
            ((n + R + 1 : ℕ) : ℤ)) := rfl
    _ = generalizedTriangleCount (n + 1) (addConst row 1) := by
      rw [extendedBottom_endpointRow]
    _ = generalizedTriangleCount (n + 1) row :=
      generalizedTriangleCount_addConst (n + 1) row 1
    _ = (Fintype.card
          (SubsetChain (n + R + 1) (n + 1)
            (extendedBottom n R)) : ℤ) :=
      generalizedTriangleCount_sortedPositions_eq_card_subsetChain
        (n + 1) (extendedBottom n R)
    _ = (Fintype.card
          (StrictSubsetChain (extendedBottom n R)) : ℤ) := by
      exact_mod_cast Fintype.card_congr
        (subsetStrictChainEquiv (extendedBottom n R))
    _ = (∑ k : Fin (n + 1),
          topRefinedCount n k *
            Nat.multichoose (R + 1) k.1 : ℕ) := by
      exact_mod_cast card_extendedStrictChain n R

end Submission.Helpers
