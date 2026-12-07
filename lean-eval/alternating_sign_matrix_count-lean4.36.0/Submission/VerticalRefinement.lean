import Submission.RefinedSymmetry

open LeanEval.Combinatorics.AlternatingSignMatrix
open Matrix
open scoped BigOperators

namespace Submission.Helpers

def reverseRowsMatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) :
    Matrix (Fin n) (Fin n) ℤ :=
  fun i j => A i.rev j

lemma colPartialSum_reverseRows_isZeroOrOne {n : ℕ}
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ)
    (j k : Fin (n + 1))
    (hpref : ∀ k, IsZeroOrOne (colPartialSum A j k))
    (hsum : ∑ i, A i j = 1) :
    IsZeroOrOne (colPartialSum (reverseRowsMatrix A) j k) := by
  change IsZeroOrOne
    (rowPartialSum
      (fun r c : Fin (n + 1) => (fun x y => A y x) r c.rev) j k)
  exact rowPartialSum_reverse_isZeroOrOne (fun x y => A y x) j k hpref hsum

def reverseRowsASM {n : ℕ} (A : ASMatrix (n + 1)) : ASMatrix (n + 1) :=
  ⟨reverseRowsMatrix A.1, by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro i j
      exact A.property.1 i.rev j
    · intro i k
      exact A.property.2.1 i.rev k
    · intro j k
      exact colPartialSum_reverseRows_isZeroOrOne A.1 j k
        (A.property.2.2.1 j) (A.property.2.2.2.2 j)
    · intro i
      exact A.property.2.2.2.1 i.rev
    · intro j
      change (∑ i : Fin (n + 1), A.1 i.rev j) = 1
      calc
        (∑ i : Fin (n + 1), A.1 i.rev j) = ∑ i : Fin (n + 1), A.1 i j :=
          by
            simpa only [Fin.revPerm_apply] using
              (Equiv.sum_comp Fin.revPerm (fun i : Fin (n + 1) => A.1 i j))
        _ = 1 := A.property.2.2.2.2 j⟩

@[simp]
lemma reverseRowsASM_apply {n : ℕ} (A : ASMatrix (n + 1))
    (i j : Fin (n + 1)) :
    (reverseRowsASM A).1 i j = A.1 i.rev j :=
  rfl

@[simp]
lemma reverseRowsASM_involutive {n : ℕ} (A : ASMatrix (n + 1)) :
    reverseRowsASM (reverseRowsASM A) = A := by
  apply Subtype.ext
  funext i j
  simp

def verticalReflectionEquiv (n : ℕ) : ASMatrix (n + 1) ≃ ASMatrix (n + 1) where
  toFun := reverseRowsASM
  invFun := reverseRowsASM
  left_inv := reverseRowsASM_involutive
  right_inv := reverseRowsASM_involutive

def TopRefinedASM (n : ℕ) (k : Fin (n + 1)) :=
  { A : ASMatrix (n + 1) // A.1 0 k = 1 }

def BottomRefinedASM (n : ℕ) (k : Fin (n + 1)) :=
  { A : ASMatrix (n + 1) // A.1 (Fin.last n) k = 1 }

instance instFiniteTopRefinedASM (n : ℕ) (k : Fin (n + 1)) :
    Finite (TopRefinedASM n k) :=
  Finite.of_injective (fun A => A.1) Subtype.val_injective

noncomputable instance instFintypeTopRefinedASM (n : ℕ) (k : Fin (n + 1)) :
    Fintype (TopRefinedASM n k) :=
  Fintype.ofFinite _

instance instFiniteBottomRefinedASM (n : ℕ) (k : Fin (n + 1)) :
    Finite (BottomRefinedASM n k) :=
  Finite.of_injective (fun A => A.1) Subtype.val_injective

noncomputable instance instFintypeBottomRefinedASM (n : ℕ) (k : Fin (n + 1)) :
    Fintype (BottomRefinedASM n k) :=
  Fintype.ofFinite _

lemma colPartialSum_zero {n : ℕ}
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) (j : Fin (n + 1)) :
    colPartialSum A j 0 = A 0 j := by
  unfold colPartialSum
  rw [show Finset.univ.filter (fun i : Fin (n + 1) => i ≤ 0) = {0} by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro h
      apply Fin.ext
      exact Nat.eq_zero_of_le_zero h
    · rintro rfl
      exact le_rfl]
  simp

def topRefinedPatternASMEquiv (n : ℕ) (k : Fin (n + 1)) :
    TopRefinedPattern n k ≃ TopRefinedASM n k where
  toFun C :=
    ⟨(asmEquivInterlacing (n + 1)).symm C.1, by
      change patternMatrix C.1.1 0 k = 1
      simpa [patternMatrix, C.1.property.2.1 k] using C.property⟩
  invFun A :=
    ⟨asmEquivInterlacing (n + 1) A.1, by
      change cumulativeColumns A.1.1 1 k = 1
      change colPartialSum A.1.1 k 0 = 1
      rw [colPartialSum_zero]
      exact A.property⟩
  left_inv C := by
    apply Subtype.ext
    exact (asmEquivInterlacing (n + 1)).apply_symm_apply C.1
  right_inv A := by
    apply Subtype.ext
    exact (asmEquivInterlacing (n + 1)).symm_apply_apply A.1

def topBottomRefinedASMEquiv (n : ℕ) (k : Fin (n + 1)) :
    TopRefinedASM n k ≃ BottomRefinedASM n k where
  toFun A :=
    ⟨reverseRowsASM A.1, by
      simpa [reverseRowsASM, reverseRowsMatrix] using A.property⟩
  invFun A :=
    ⟨reverseRowsASM A.1, by
      simpa [reverseRowsASM, reverseRowsMatrix] using A.property⟩
  left_inv A := by
    apply Subtype.ext
    exact reverseRowsASM_involutive A.1
  right_inv A := by
    apply Subtype.ext
    exact reverseRowsASM_involutive A.1

def BottomRefinedPattern (n : ℕ) (k : Fin (n + 1)) :=
  { C : InterlacingPattern (n + 1) //
      C.1 (Fin.last n).castSucc k = 0 }

instance instFiniteBottomRefinedPattern
    (n : ℕ) (k : Fin (n + 1)) :
    Finite (BottomRefinedPattern n k) :=
  Finite.of_injective (fun C => C.1) Subtype.val_injective

noncomputable instance instFintypeBottomRefinedPattern
    (n : ℕ) (k : Fin (n + 1)) :
    Fintype (BottomRefinedPattern n k) :=
  Fintype.ofFinite _

lemma bottomEntry_eq_one_iff_penultimate_zero
    {n : ℕ} (C : InterlacingPattern (n + 1)) (k : Fin (n + 1)) :
    patternMatrix C.1 (Fin.last n) k = 1 ↔
      C.1 (Fin.last n).castSucc k = 0 := by
  change
    C.1 (Fin.last n).succ k - C.1 (Fin.last n).castSucc k = 1 ↔ _
  rw [show (Fin.last n).succ = Fin.last (n + 1) by rfl,
    C.property.2.2.1 k]
  constructor <;> omega

def bottomRefinedPatternASMEquiv (n : ℕ) (k : Fin (n + 1)) :
    BottomRefinedPattern n k ≃ BottomRefinedASM n k where
  toFun C :=
    ⟨(asmEquivInterlacing (n + 1)).symm C.1,
      (bottomEntry_eq_one_iff_penultimate_zero C.1 k).2 C.property⟩
  invFun A :=
    ⟨asmEquivInterlacing (n + 1) A.1, by
      apply (bottomEntry_eq_one_iff_penultimate_zero
        (asmEquivInterlacing (n + 1) A.1) k).1
      show patternMatrix (cumulativeColumns A.1.1) (Fin.last n) k = 1
      rw [patternMatrix_cumulativeColumns]
      exact A.property⟩
  left_inv C := by
    apply Subtype.ext
    exact (asmEquivInterlacing (n + 1)).apply_symm_apply C.1
  right_inv A := by
    apply Subtype.ext
    exact (asmEquivInterlacing (n + 1)).symm_apply_apply A.1

def topBottomRefinedPatternEquiv (n : ℕ) (k : Fin (n + 1)) :
    TopRefinedPattern n k ≃ BottomRefinedPattern n k :=
  (topRefinedPatternASMEquiv n k).trans
    ((topBottomRefinedASMEquiv n k).trans
      (bottomRefinedPatternASMEquiv n k).symm)

lemma topRefinedCount_eq_bottomRefinedPatternCard
    (n : ℕ) (k : Fin (n + 1)) :
    topRefinedCount n k = Fintype.card (BottomRefinedPattern n k) := by
  exact Fintype.card_congr (topBottomRefinedPatternEquiv n k)

end Submission.Helpers
