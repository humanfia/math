import Submission.SubsetTriangles

open LeanEval.Combinatorics.AlternatingSignMatrix
open Matrix
open scoped BigOperators

namespace Submission.Helpers

def fullSubset (N : ℕ) : SizedSubset N N :=
  ⟨Finset.univ, by simp⟩

def subsetIndicator {N m : ℕ} (s : SizedSubset N m) (j : Fin N) : ℤ :=
  if j ∈ s.1 then 1 else 0

lemma subsetIndicator_zero_or_one {N m : ℕ}
    (s : SizedSubset N m) (j : Fin N) :
    subsetIndicator s j = 0 ∨ subsetIndicator s j = 1 := by
  simp only [subsetIndicator]
  split <;> simp_all

lemma subsetIndicator_sum {N m : ℕ} (s : SizedSubset N m) :
    ∑ j, subsetIndicator s j = (m : ℤ) := by
  calc
    (∑ j, subsetIndicator s j) = (s.1.card : ℤ) := by
      simp [subsetIndicator]
    _ = (m : ℤ) := by rw [s.property]

lemma subsetIndicator_prefixSum {N m : ℕ}
    (s : SizedSubset N m) (k : Fin N) :
    (∑ j ∈ Finset.univ.filter (fun j : Fin N => j ≤ k), subsetIndicator s j) =
      (prefixCard s k : ℤ) := by
  calc
    (∑ j ∈ Finset.univ.filter (fun j : Fin N => j ≤ k), subsetIndicator s j) =
        ((Finset.univ.filter (fun j : Fin N => j ≤ k)).filter
          (fun j => j ∈ s.1)).card := by
      simp [subsetIndicator]
      apply congrArg Finset.card
      ext j
      simp
    _ = (s.1.filter fun j => j ≤ k).card := by
      exact_mod_cast congrArg Finset.card (by
        ext j
        simp [and_comm])
    _ = (prefixCard s k : ℤ) := rfl

def subsetRowsData {N : ℕ}
    (rows : (r : Fin (N + 1)) → SizedSubset N r.1) :
    Fin (N + 1) → Fin N → ℤ :=
  fun r j => subsetIndicator (rows r) j

lemma subsetRowsData_zero {N : ℕ}
    (rows : (r : Fin (N + 1)) → SizedSubset N r.1) (j : Fin N) :
    subsetRowsData rows 0 j = 0 := by
  have hcard := (rows 0).property
  simp only [Fin.val_zero] at hcard
  have hempty : (rows 0).1 = ∅ := Finset.card_eq_zero.mp hcard
  simp [subsetRowsData, subsetIndicator, hempty]

lemma subsetRowsData_last {N : ℕ}
    (rows : (r : Fin (N + 1)) → SizedSubset N r.1) (j : Fin N) :
    subsetRowsData rows (Fin.last N) j = 1 := by
  have hcard : (rows (Fin.last N)).1.card = Fintype.card (Fin N) := by
    have h := (rows (Fin.last N)).property
    simpa only [Fin.val_last, Fintype.card_fin] using h
  have huniv : (rows (Fin.last N)).1 = Finset.univ :=
    (Finset.card_eq_iff_eq_univ _).1 hcard
  simp [subsetRowsData, subsetIndicator, huniv]

def interlacingPatternOfSubsetRows {N : ℕ}
    (rows : (r : Fin (N + 1)) → SizedSubset N r.1)
    (hinter : ∀ i : Fin N, SubsetInterlaces (rows i.castSucc) (rows i.succ)) :
    InterlacingPattern N :=
  ⟨subsetRowsData rows, by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro r j
      exact subsetIndicator_zero_or_one (rows r) j
    · exact subsetRowsData_zero rows
    · exact subsetRowsData_last rows
    · intro i k
      unfold rowPartialSum
      simp only [patternMatrix, subsetRowsData, Finset.sum_sub_distrib]
      rw [subsetIndicator_prefixSum, subsetIndicator_prefixSum]
      rcases hinter i k with hzero | hone
      · left
        have hzero' :
            (prefixCard (rows i.succ) k : ℤ) =
              (prefixCard (rows i.castSucc) k : ℤ) := by
          exact_mod_cast hzero
        rw [hzero']
        simp
      · right
        have hone' :
            (prefixCard (rows i.succ) k : ℤ) =
              (prefixCard (rows i.castSucc) k : ℤ) + 1 := by
          exact_mod_cast hone
        rw [hone']
        ring
    · intro i
      simp only [patternMatrix, subsetRowsData, Finset.sum_sub_distrib]
      rw [subsetIndicator_sum, subsetIndicator_sum]
      simp⟩

lemma omittedSubset_interlaces_full (n : ℕ) (k : Fin (n + 1)) :
    SubsetInterlaces (omittedSubset n k) (fullSubset (n + 1)) := by
  intro q
  let p := Finset.univ.filter (fun j : Fin (n + 1) => j ≤ q)
  have homit :
      ((omittedSubset n k).1.filter fun j => j ≤ q) = p.erase k := by
    ext j
    simp [p, omittedSubset]
  have hfull :
      ((fullSubset (n + 1)).1.filter fun j => j ≤ q) = p := by
    ext j
    simp [p, fullSubset]
  unfold prefixCard
  rw [homit, hfull]
  by_cases hk : k ≤ q
  · right
    exact (Finset.card_erase_add_one (by simp [p, hk])).symm
  · left
    rw [Finset.erase_eq_of_notMem]
    simpa [p] using hk

def extendSubsetChainRows {n : ℕ} {k : Fin (n + 1)}
    (T : SubsetChain (n + 1) n (omittedSubset n k)) :
    (r : Fin (n + 2)) → SizedSubset (n + 1) r.1 :=
  fun r =>
    Fin.lastCases (motive := fun r => SizedSubset (n + 1) r.1)
      (fullSubset (n + 1)) (fun q => T.1 q) r

@[simp]
lemma extendSubsetChainRows_castSucc {n : ℕ} {k : Fin (n + 1)}
    (T : SubsetChain (n + 1) n (omittedSubset n k)) (r : Fin (n + 1)) :
    extendSubsetChainRows T r.castSucc = T.1 r := by
  simp [extendSubsetChainRows]

@[simp]
lemma extendSubsetChainRows_last {n : ℕ} {k : Fin (n + 1)}
    (T : SubsetChain (n + 1) n (omittedSubset n k)) :
    extendSubsetChainRows T (Fin.last (n + 1)) = fullSubset (n + 1) := by
  simp [extendSubsetChainRows]

@[simp]
lemma extendSubsetChainRows_castSucc_succ {n : ℕ} {k : Fin (n + 1)}
    (T : SubsetChain (n + 1) n (omittedSubset n k)) (r : Fin n) :
    extendSubsetChainRows T r.castSucc.succ = T.1 r.succ := by
  change extendSubsetChainRows T r.succ.castSucc = T.1 r.succ
  exact extendSubsetChainRows_castSucc T r.succ

lemma extendSubsetChainRows_interlaces {n : ℕ} {k : Fin (n + 1)}
    (T : SubsetChain (n + 1) n (omittedSubset n k))
    (i : Fin (n + 1)) :
    SubsetInterlaces
      (extendSubsetChainRows T i.castSucc) (extendSubsetChainRows T i.succ) := by
  refine Fin.lastCases
    (motive := fun i =>
      SubsetInterlaces
        (extendSubsetChainRows T i.castSucc) (extendSubsetChainRows T i.succ))
    ?_ (fun q => ?_) i
  · have h := omittedSubset_interlaces_full n k
    rw [← T.property.1] at h
    simpa [extendSubsetChainRows] using h
  · rw [extendSubsetChainRows_castSucc, extendSubsetChainRows_castSucc_succ]
    exact T.property.2 q

def subsetChainPattern {n : ℕ} {k : Fin (n + 1)}
    (T : SubsetChain (n + 1) n (omittedSubset n k)) :
    InterlacingPattern (n + 1) :=
  interlacingPatternOfSubsetRows (extendSubsetChainRows T)
    (extendSubsetChainRows_interlaces T)

@[simp]
lemma subsetChainPattern_castSucc {n : ℕ} {k : Fin (n + 1)}
    (T : SubsetChain (n + 1) n (omittedSubset n k))
    (r : Fin (n + 1)) (j : Fin (n + 1)) :
    (subsetChainPattern T).1 r.castSucc j = subsetIndicator (T.1 r) j := by
  simp [subsetChainPattern, interlacingPatternOfSubsetRows, subsetRowsData]

@[simp]
lemma subsetChainPattern_last {n : ℕ} {k : Fin (n + 1)}
    (T : SubsetChain (n + 1) n (omittedSubset n k)) (j : Fin (n + 1)) :
    (subsetChainPattern T).1 (Fin.last (n + 1)) j = 1 :=
  (subsetChainPattern T).property.2.2.1 j

def subsetChainToBottomPattern {n : ℕ} {k : Fin (n + 1)}
    (T : SubsetChain (n + 1) n (omittedSubset n k)) :
    BottomRefinedPattern n k :=
  ⟨subsetChainPattern T, by
    rw [subsetChainPattern_castSucc]
    rw [T.property.1]
    simp [subsetIndicator, omittedSubset]⟩

@[simp]
lemma subsetIndicator_stageSubset {N : ℕ} (C : InterlacingPattern N)
    (r : Fin (N + 1)) (j : Fin N) :
    subsetIndicator (stageSubset C r) j = C.1 r j := by
  rcases C.property.1 r j with hzero | hone
  · simp [subsetIndicator, stageSubset, stageSupport, hzero]
  · simp [subsetIndicator, stageSubset, stageSupport, hone]

def bottomPatternSubsetChainEquiv (n : ℕ) (k : Fin (n + 1)) :
    BottomRefinedPattern n k ≃
      SubsetChain (n + 1) n (omittedSubset n k) where
  toFun := bottomPatternToSubsetChain
  invFun := subsetChainToBottomPattern
  left_inv C := by
    apply Subtype.ext
    apply Subtype.ext
    change
      (subsetChainPattern (bottomPatternToSubsetChain C)).1 = C.1.1
    funext r j
    refine Fin.lastCases ?_ (fun q => ?_) r
    · rw [subsetChainPattern_last]
      exact (C.1.property.2.2.1 j).symm
    · rw [subsetChainPattern_castSucc]
      exact subsetIndicator_stageSubset C.1 q.castSucc j
  right_inv T := by
    apply Subtype.ext
    change bottomPatternSubsetRows (subsetChainToBottomPattern T) = T.1
    funext r
    apply Subtype.ext
    ext j
    simp only [bottomPatternSubsetRows, stageSubset, stageSupport,
      Finset.mem_filter, Finset.mem_univ, true_and]
    change (subsetChainPattern T).1 r.castSucc j = 1 ↔ j ∈ (T.1 r).1
    rw [subsetChainPattern_castSucc]
    simp [subsetIndicator]

lemma topRefinedCount_eq_subsetChainCard (n : ℕ) (k : Fin (n + 1)) :
    topRefinedCount n k =
      Fintype.card (SubsetChain (n + 1) n (omittedSubset n k)) := by
  rw [topRefinedCount_eq_bottomRefinedPatternCard]
  exact Fintype.card_congr (bottomPatternSubsetChainEquiv n k)

end Submission.Helpers
