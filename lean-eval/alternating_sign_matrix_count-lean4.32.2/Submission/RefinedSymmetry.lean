import Submission.Helpers

open LeanEval.Combinatorics.AlternatingSignMatrix
open Matrix
open scoped BigOperators

namespace Submission.Helpers

lemma suffixSum_isZeroOrOne {n : ℕ}
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ)
    (i : Fin (n + 1))
    (hpref : ∀ k, IsZeroOrOne (rowPartialSum A i k))
    (hsum : ∑ j, A i j = 1)
    (r : Fin (n + 1)) :
    IsZeroOrOne
      (∑ j ∈ Finset.univ.filter (fun j : Fin (n + 1) => r ≤ j), A i j) := by
  refine Fin.cases ?_ (fun t => ?_) r
  · simp [IsZeroOrOne, hsum]
  · have hcomplement :
        Finset.univ.filter (fun j : Fin (n + 1) => ¬j ≤ t.castSucc) =
          Finset.univ.filter (fun j : Fin (n + 1) => t.succ ≤ j) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      simp only [Fin.le_iff_val_le_val, Fin.val_castSucc, Fin.val_succ]
      omega
    have hsplit := Finset.sum_filter_add_sum_filter_not
      (s := Finset.univ) (p := fun j : Fin (n + 1) => j ≤ t.castSucc)
      (f := fun j => A i j)
    rw [hcomplement, hsum] at hsplit
    have hprefix := hpref t.castSucc
    unfold rowPartialSum at hprefix
    rcases hprefix with hprefix | hprefix
    · exact Or.inr (by omega)
    · exact Or.inl (by omega)

lemma rowPartialSum_reverse_isZeroOrOne {n : ℕ}
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ)
    (i k : Fin (n + 1))
    (hpref : ∀ k, IsZeroOrOne (rowPartialSum A i k))
    (hsum : ∑ j, A i j = 1) :
    IsZeroOrOne (rowPartialSum (fun r c => A r c.rev) i k) := by
  unfold rowPartialSum
  rw [Finset.sum_equiv Fin.revPerm]
  · exact suffixSum_isZeroOrOne A i hpref hsum k.rev
  · intro j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.revPerm_apply]
    exact Fin.rev_le_rev.symm
  · intro j hj
    simp

def reversePatternData {n : ℕ}
    (C : Fin (n + 2) → Fin (n + 1) → ℤ) :
    Fin (n + 2) → Fin (n + 1) → ℤ :=
  fun r j => C r j.rev

@[simp]
lemma patternMatrix_reversePatternData {n : ℕ}
    (C : Fin (n + 2) → Fin (n + 1) → ℤ)
    (i j : Fin (n + 1)) :
    patternMatrix (reversePatternData C) i j = patternMatrix C i j.rev := by
  rfl

def reverseInterlacingPattern {n : ℕ}
    (C : InterlacingPattern (n + 1)) : InterlacingPattern (n + 1) :=
  ⟨reversePatternData C.1, by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro r j
      exact C.property.1 r j.rev
    · intro j
      exact C.property.2.1 j.rev
    · intro j
      exact C.property.2.2.1 j.rev
    · intro i k
      exact rowPartialSum_reverse_isZeroOrOne (patternMatrix C.1) i k
        (C.property.2.2.2.1 i) (C.property.2.2.2.2 i)
    · intro i
      change (∑ j : Fin (n + 1), patternMatrix C.1 i j.rev) = 1
      calc
        (∑ j : Fin (n + 1), patternMatrix C.1 i j.rev) =
            ∑ j : Fin (n + 1), patternMatrix C.1 i j :=
          Equiv.sum_comp Fin.revPerm _
        _ = 1 := C.property.2.2.2.2 i⟩

@[simp]
lemma reverseInterlacingPattern_data {n : ℕ}
    (C : InterlacingPattern (n + 1)) (r : Fin (n + 2)) (j : Fin (n + 1)) :
    (reverseInterlacingPattern C).1 r j = C.1 r j.rev :=
  rfl

@[simp]
lemma reverseInterlacingPattern_involutive {n : ℕ}
    (C : InterlacingPattern (n + 1)) :
    reverseInterlacingPattern (reverseInterlacingPattern C) = C := by
  apply Subtype.ext
  funext r j
  simp

def reverseTopRefined {n : ℕ} {k : Fin (n + 1)}
    (C : TopRefinedPattern n k) : TopRefinedPattern n k.rev :=
  ⟨reverseInterlacingPattern C.1, by
    change C.1.1 1 (k.rev.rev) = 1
    simpa using C.property⟩

def reverseTopRefinedBack {n : ℕ} {k : Fin (n + 1)}
    (C : TopRefinedPattern n k.rev) : TopRefinedPattern n k :=
  ⟨reverseInterlacingPattern C.1, by
    change C.1.1 1 k.rev = 1
    exact C.property⟩

def topRefinedReflectionEquiv (n : ℕ) (k : Fin (n + 1)) :
    TopRefinedPattern n k ≃ TopRefinedPattern n k.rev where
  toFun := reverseTopRefined
  invFun := reverseTopRefinedBack
  left_inv C := by
    apply Subtype.ext
    exact reverseInterlacingPattern_involutive C.1
  right_inv C := by
    apply Subtype.ext
    exact reverseInterlacingPattern_involutive C.1

lemma topRefinedCount_reflection (n : ℕ) (k : Fin (n + 1)) :
    topRefinedCount n k = topRefinedCount n k.rev := by
  exact Fintype.card_congr (topRefinedReflectionEquiv n k)

end Submission.Helpers
