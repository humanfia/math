import Submission.SubsetPatternEquiv

open scoped BigOperators

namespace Submission.Helpers

def sortedPositions {N m : ℕ} (s : SizedSubset N m) : Fin m → Fin N :=
  s.1.orderEmbOfFin s.property

lemma sortedPositions_strictMono {N m : ℕ} (s : SizedSubset N m) :
    StrictMono (sortedPositions s) :=
  (s.1.orderEmbOfFin s.property).strictMono

@[simp]
lemma sortedPositions_mem {N m : ℕ} (s : SizedSubset N m) (i : Fin m) :
    sortedPositions s i ∈ s.1 :=
  Finset.orderEmbOfFin_mem s.1 s.property i

lemma sortedPositions_image_univ {N m : ℕ} (s : SizedSubset N m) :
    Finset.image (sortedPositions s) Finset.univ = s.1 :=
  Finset.image_orderEmbOfFin_univ s.1 s.property

lemma prefixCard_eq_sorted_filter_card {N m : ℕ}
    (s : SizedSubset N m) (k : Fin N) :
    prefixCard s k =
      (Finset.univ.filter fun i : Fin m => sortedPositions s i ≤ k).card := by
  unfold prefixCard
  rw [← sortedPositions_image_univ]
  rw [Finset.filter_image]
  · rw [Finset.card_image_of_injective]
    exact sortedPositions_strictMono s |>.injective

lemma index_lt_prefixCard_iff {N m : ℕ}
    (s : SizedSubset N m) (i : Fin m) (k : Fin N) :
    i.1 < prefixCard s k ↔ sortedPositions s i ≤ k := by
  rw [prefixCard_eq_sorted_filter_card]
  exact Tuple.lt_card_le_iff_apply_le_of_monotone
    (sortedPositions_strictMono s).monotone

def CoordinateInterlaces {N m : ℕ}
    (upper : Fin m → Fin N) (lower : Fin (m + 1) → Fin N) : Prop :=
  ∀ i, lower i.castSucc ≤ upper i ∧ upper i ≤ lower i.succ

lemma subsetInterlaces_iff_coordinateInterlaces {N m : ℕ}
    (upper : SizedSubset N m) (lower : SizedSubset N (m + 1)) :
    SubsetInterlaces upper lower ↔
      CoordinateInterlaces (sortedPositions upper) (sortedPositions lower) := by
  constructor
  · intro hinter i
    constructor
    · have hu :
          i.1 < prefixCard upper (sortedPositions upper i) :=
        (index_lt_prefixCard_iff upper i (sortedPositions upper i)).2 le_rfl
      rcases hinter (sortedPositions upper i) with heq | heq
      · have hl : i.1 < prefixCard lower (sortedPositions upper i) := by omega
        exact (index_lt_prefixCard_iff lower i.castSucc
          (sortedPositions upper i)).1 hl
      · have hl : i.1 < prefixCard lower (sortedPositions upper i) := by omega
        exact (index_lt_prefixCard_iff lower i.castSucc
          (sortedPositions upper i)).1 hl
    · have hl :
          i.succ.1 < prefixCard lower (sortedPositions lower i.succ) :=
        (index_lt_prefixCard_iff lower i.succ (sortedPositions lower i.succ)).2 le_rfl
      rcases hinter (sortedPositions lower i.succ) with heq | heq
      · have hu : i.1 < prefixCard upper (sortedPositions lower i.succ) := by
          simp only [Fin.val_succ] at hl
          omega
        exact (index_lt_prefixCard_iff upper i
          (sortedPositions lower i.succ)).1 hu
      · have hu : i.1 < prefixCard upper (sortedPositions lower i.succ) := by
          simp only [Fin.val_succ] at hl
          omega
        exact (index_lt_prefixCard_iff upper i
          (sortedPositions lower i.succ)).1 hu
  · intro hinter k
    have hle : prefixCard upper k ≤ prefixCard lower k := by
      by_contra hnot
      have hlt : prefixCard lower k < prefixCard upper k := by omega
      have hi : prefixCard lower k < m := by
        have hupper : prefixCard upper k ≤ m := by
          unfold prefixCard
          calc
            (upper.1.filter fun j => j ≤ k).card ≤ upper.1.card :=
              Finset.card_le_card (Finset.filter_subset _ _)
            _ = m := upper.property
        omega
      let i : Fin m := ⟨prefixCard lower k, hi⟩
      have hu : sortedPositions upper i ≤ k :=
        (index_lt_prefixCard_iff upper i k).1 (by simp [i]; omega)
      have hl : sortedPositions lower i.castSucc ≤ k :=
        le_trans (hinter i).1 hu
      have := (index_lt_prefixCard_iff lower i.castSucc k).2 hl
      simp [i] at this
    have hupper : prefixCard lower k ≤ prefixCard upper k + 1 := by
      by_contra hnot
      have hlt : prefixCard upper k + 1 < prefixCard lower k := by omega
      have hi : prefixCard upper k < m := by
        have hlower : prefixCard lower k ≤ m + 1 := by
          unfold prefixCard
          calc
            (lower.1.filter fun j => j ≤ k).card ≤ lower.1.card :=
              Finset.card_le_card (Finset.filter_subset _ _)
            _ = m + 1 := lower.property
        omega
      let i : Fin m := ⟨prefixCard upper k, hi⟩
      have hl : sortedPositions lower i.succ ≤ k :=
        (index_lt_prefixCard_iff lower i.succ k).1 (by
          simp [i]
          omega)
      have hu : sortedPositions upper i ≤ k :=
        le_trans (hinter i).2 hl
      have := (index_lt_prefixCard_iff upper i k).2 hu
      simp [i] at this
    omega

lemma sortedPositions_omittedSubset (n : ℕ) (k : Fin (n + 1)) :
    sortedPositions (omittedSubset n k) = Fin.succAbove k := by
  change
    ({k}ᶜ : Finset (Fin (n + 1))).orderEmbOfFin
        (omittedSubset n k).property = Fin.succAbove k
  have h := Finset.orderEmbOfFin_compl_singleton_eq_succAboveOrderEmb k
  exact congrArg
    (fun e : Fin n ↪o Fin (n + 1) => (e : Fin n → Fin (n + 1))) h

end Submission.Helpers
