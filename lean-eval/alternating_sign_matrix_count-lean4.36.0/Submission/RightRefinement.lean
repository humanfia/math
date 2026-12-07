import Submission.RefinedNewton

open LeanEval.Combinatorics.AlternatingSignMatrix
open Matrix
open scoped BigOperators

namespace Submission.Helpers

def transposeASM {n : ℕ} (A : ASMatrix n) : ASMatrix n :=
  ⟨fun i j => A.1 j i, by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro i j
      exact A.property.1 j i
    · intro i k
      exact A.property.2.2.1 i k
    · intro j k
      exact A.property.2.1 j k
    · intro i
      exact A.property.2.2.2.2 i
    · intro j
      exact A.property.2.2.2.1 j⟩

@[simp]
lemma transposeASM_apply {n : ℕ} (A : ASMatrix n) (i j : Fin n) :
    (transposeASM A).1 i j = A.1 j i :=
  rfl

@[simp]
lemma transposeASM_involutive {n : ℕ} (A : ASMatrix n) :
    transposeASM (transposeASM A) = A := by
  apply Subtype.ext
  rfl

def RightRefinedASM (n : ℕ) (k : Fin (n + 1)) :=
  { A : ASMatrix (n + 1) // A.1 k (Fin.last n) = 1 }

instance instFiniteRightRefinedASM (n : ℕ) (k : Fin (n + 1)) :
    Finite (RightRefinedASM n k) :=
  Finite.of_injective (fun A => A.1) Subtype.val_injective

noncomputable instance instFintypeRightRefinedASM
    (n : ℕ) (k : Fin (n + 1)) :
    Fintype (RightRefinedASM n k) :=
  Fintype.ofFinite _

def rightBottomRefinedASMEquiv (n : ℕ) (k : Fin (n + 1)) :
    RightRefinedASM n k ≃ BottomRefinedASM n k where
  toFun A := ⟨transposeASM A.1, A.property⟩
  invFun A := ⟨transposeASM A.1, A.property⟩
  left_inv A := by
    apply Subtype.ext
    exact transposeASM_involutive A.1
  right_inv A := by
    apply Subtype.ext
    exact transposeASM_involutive A.1

def rightTopRefinedASMEquiv (n : ℕ) (k : Fin (n + 1)) :
    RightRefinedASM n k ≃ TopRefinedASM n k :=
  (rightBottomRefinedASMEquiv n k).trans
    (topBottomRefinedASMEquiv n k).symm

lemma card_rightRefinedASM (n : ℕ) (k : Fin (n + 1)) :
    Fintype.card (RightRefinedASM n k) = topRefinedCount n k := by
  calc
    Fintype.card (RightRefinedASM n k) =
        Fintype.card (TopRefinedASM n k) :=
      Fintype.card_congr (rightTopRefinedASMEquiv n k)
    _ = Fintype.card (TopRefinedPattern n k) :=
      Fintype.card_congr (topRefinedPatternASMEquiv n k).symm
    _ = topRefinedCount n k := rfl

end Submission.Helpers
