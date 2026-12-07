import Submission.SortedSubsets

namespace Submission.Helpers

def FinStrictRow (N m : ℕ) :=
  { row : Fin m → Fin N // StrictMono row }

instance instFiniteFinStrictRow (N m : ℕ) : Finite (FinStrictRow N m) :=
  Finite.of_injective (fun row => row.1) Subtype.val_injective

noncomputable instance instFintypeFinStrictRow (N m : ℕ) :
    Fintype (FinStrictRow N m) :=
  Fintype.ofFinite _

def subsetToStrictRow {N m : ℕ} (s : SizedSubset N m) : FinStrictRow N m :=
  ⟨sortedPositions s, sortedPositions_strictMono s⟩

def strictRowToSubset {N m : ℕ} (row : FinStrictRow N m) : SizedSubset N m :=
  ⟨Finset.image row.1 Finset.univ, by
    rw [Finset.card_image_of_injective]
    · exact Finset.card_fin m
    · exact row.property.injective⟩

@[simp]
lemma strictRowToSubset_val {N m : ℕ} (row : FinStrictRow N m) :
    (strictRowToSubset row).1 = Finset.image row.1 Finset.univ :=
  rfl

lemma sortedPositions_strictRowToSubset {N m : ℕ} (row : FinStrictRow N m) :
    sortedPositions (strictRowToSubset row) = row.1 := by
  symm
  apply Finset.orderEmbOfFin_unique
  · intro i
    simp [strictRowToSubset]
  · exact row.property

def sizedSubsetStrictRowEquiv (N m : ℕ) : SizedSubset N m ≃ FinStrictRow N m where
  toFun := subsetToStrictRow
  invFun := strictRowToSubset
  left_inv s := by
    apply Subtype.ext
    exact sortedPositions_image_univ s
  right_inv row := by
    apply Subtype.ext
    exact sortedPositions_strictRowToSubset row

def FinInterlacingRow {N m : ℕ} (bottom : Fin (m + 1) → Fin N) :=
  { row : FinStrictRow N m // CoordinateInterlaces row.1 bottom }

instance instFiniteFinInterlacingRow {N m : ℕ}
    (bottom : Fin (m + 1) → Fin N) :
    Finite (FinInterlacingRow bottom) :=
  Finite.of_injective (fun row => row.1) Subtype.val_injective

noncomputable instance instFintypeFinInterlacingRow {N m : ℕ}
    (bottom : Fin (m + 1) → Fin N) :
    Fintype (FinInterlacingRow bottom) :=
  Fintype.ofFinite _

def InterlacingSubset {N m : ℕ} (bottom : SizedSubset N (m + 1)) :=
  { upper : SizedSubset N m // SubsetInterlaces upper bottom }

instance instFiniteInterlacingSubset {N m : ℕ}
    (bottom : SizedSubset N (m + 1)) :
    Finite (InterlacingSubset bottom) :=
  Finite.of_injective (fun upper => upper.1) Subtype.val_injective

noncomputable instance instFintypeInterlacingSubset {N m : ℕ}
    (bottom : SizedSubset N (m + 1)) :
    Fintype (InterlacingSubset bottom) :=
  Fintype.ofFinite _

def interlacingSubsetRowEquiv {N m : ℕ} (bottom : SizedSubset N (m + 1)) :
    InterlacingSubset bottom ≃ FinInterlacingRow (sortedPositions bottom) where
  toFun upper :=
    ⟨subsetToStrictRow upper.1,
      (subsetInterlaces_iff_coordinateInterlaces upper.1 bottom).1 upper.property⟩
  invFun row :=
    ⟨strictRowToSubset row.1, by
      apply (subsetInterlaces_iff_coordinateInterlaces
        (strictRowToSubset row.1) bottom).2
      simpa [sortedPositions_strictRowToSubset] using row.property⟩
  left_inv upper := by
    apply Subtype.ext
    exact (sizedSubsetStrictRowEquiv N m).left_inv upper.1
  right_inv row := by
    apply Subtype.ext
    exact (sizedSubsetStrictRowEquiv N m).right_inv row.1

end Submission.Helpers
