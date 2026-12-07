-- Adapted from: here:o003
-- Adapted from this LOT tree, o003, session x0032, commit 8e14f3d.
-- Source: Submission/Obl/dsol_m_cw_comparison/CellGeometry.lean.
import Mathlib
import ChallengeDeps
import Submission.Lib.CWSubcomplex
import Submission.Lib.CellAttachment
import Submission.Lib.CWCellInduction.CompactImage

/-! Finite cell presentations and removal of a cell of greatest dimension. -/

noncomputable section

open Topology TopologicalSpace Set Metric CategoryTheory CategoryTheory.Limits

namespace Submission.Lib.CWCellInduction

variable {X : Type*} [TopologicalSpace X] {C : Set X} [CWComplex C]

abbrev CellIndex (C : Set X) [CWComplex C] := Σ n, RelCWComplex.cell C n

abbrev CellDisks (C : Set X) [CWComplex C] :=
  Σ a : CellIndex C, closedBall (0 : Fin a.1 → ℝ) 1

/-- The disjoint union of the characteristic disks maps onto the CW space. -/
def cellPresentation : C(CellDisks C, C) where
  toFun a := ⟨RelCWComplex.map a.1.1 a.1.2 a.2,
    CWComplex.closedCell_subset_complex (C := C) a.1.1 a.1.2 ⟨a.2, a.2.property, rfl⟩⟩
  continuous_toFun := by
    apply continuous_sigma
    intro a
    exact ((RelCWComplex.continuousOn a.1 a.2).domRestrict).subtype_mk _

lemma cellPresentation_surjective : Function.Surjective (cellPresentation (C := C)) := by
  intro x
  have hx := (CWComplex.union (C := C)).symm.subset x.property
  obtain ⟨n, i, y, hy, hxy⟩ := by
    simpa only [mem_iUnion, RelCWComplex.closedCell, mem_image] using hx
  exact ⟨⟨⟨n, i⟩, ⟨y, hy⟩⟩, Subtype.ext hxy⟩

lemma finiteCW_compact [CWComplex.Finite C] : CompactSpace C := by
  letI : Finite (CellIndex C) := CWComplex.finite_cells_of_finite
  apply isCompact_univ_iff.mp
  show IsCompact (univ : Set C)
  rw [← Set.range_eq_univ.mpr (cellPresentation_surjective (C := C))]
  exact isCompact_range (cellPresentation (C := C)).continuous

variable [T2Space X]

lemma finiteCW_secondCountable [CWComplex.Finite C] : SecondCountableTopology C := by
  letI : Finite (CellIndex C) := CWComplex.finite_cells_of_finite
  exact secondCountable_of_compact_surjective (cellPresentation (C := C)).continuous
    (cellPresentation_surjective (C := C))

lemma finiteCW_metrizable [CWComplex.Finite C] : MetrizableSpace C := by
  letI := finiteCW_compact (C := C)
  letI := finiteCW_secondCountable (C := C)
  infer_instance

lemma finiteCW_presentation_quotient [CWComplex.Finite C] :
    IsQuotientMap (cellPresentation (C := C)) := by
  letI : Finite (CellIndex C) := CWComplex.finite_cells_of_finite
  exact (cellPresentation (C := C)).continuous.isClosedMap.isQuotientMap
    (cellPresentation (C := C)).continuous (cellPresentation_surjective (C := C))

/-- A cell of greatest dimension cannot occur on the frontier of another cell. -/
lemma frontier_subset_other_cells (a : CellIndex C)
    (ha : ∀ b : CellIndex C, b.1 ≤ a.1) (b : CellIndex C) :
    CWComplex.cellFrontier b.1 b.2 ⊆
      ⋃ (c : {c : CellIndex C // c ≠ a}), CWComplex.openCell c.1.1 c.1.2 := by
  obtain ⟨I, hI⟩ := CWComplex.cellFrontier_subset_finite_openCell b.1 b.2
  intro x hx
  obtain ⟨m, hm, i, hi, hxi⟩ := by
    simpa only [mem_iUnion, exists_prop] using hI hx
  have hne : (⟨m, i⟩ : CellIndex C) ≠ a := by
    intro he
    have he' := congrArg Sigma.fst he
    exact (not_lt_of_ge (ha b)) (he' ▸ hm)
  exact mem_iUnion.mpr ⟨⟨⟨m, i⟩, hne⟩, hxi⟩

def otherCells (a : CellIndex C) : Set X :=
  ⋃ (b : {b : CellIndex C // b ≠ a}), CWComplex.openCell b.1.1 b.1.2

lemma closedCell_subset_otherCells (a : CellIndex C)
    (ha : ∀ b : CellIndex C, b.1 ≤ a.1) (b : CellIndex C) (hb : b ≠ a) :
    CWComplex.closedCell b.1 b.2 ⊆ otherCells a := by
  rw [← CWComplex.cellFrontier_union_openCell_eq_closedCell]
  exact union_subset (frontier_subset_other_cells a ha b)
    (subset_iUnion (fun b : {b : CellIndex C // b ≠ a} =>
      CWComplex.openCell b.1.1 b.1.2) ⟨b, hb⟩)

/-- Removing an open cell of greatest dimension leaves a subcomplex. -/
def removeTopCell (a : CellIndex C) (ha : ∀ b : CellIndex C, b.1 ≤ a.1) :
    CWComplex.Subcomplex C :=
  CWComplex.Subcomplex.mk' C (otherCells a)
    (fun n => {i | (⟨n, i⟩ : CellIndex C) ≠ a})
    (fun n i => closedCell_subset_otherCells a ha ⟨n, i.1⟩ i.2) (by
      ext x
      simp only [otherCells, mem_iUnion]
      constructor
      · rintro ⟨n, i, hxi⟩
        exact ⟨⟨⟨n, i.1⟩, i.2⟩, hxi⟩
      · rintro ⟨⟨⟨n, i⟩, hi⟩, hxi⟩
        exact ⟨n, ⟨i, hi⟩, hxi⟩)

lemma otherCells_disjoint (a : CellIndex C) :
    Disjoint (otherCells a) (CWComplex.openCell a.1 a.2) := by
  apply disjoint_iUnion_left.mpr
  intro b
  exact CWComplex.disjoint_openCell_of_ne b.property

lemma otherCells_eq_diff (a : CellIndex C) :
    otherCells a = C \ CWComplex.openCell a.1 a.2 := by
  ext x
  constructor
  · intro hx
    obtain ⟨b, hb⟩ := mem_iUnion.mp hx
    exact ⟨CWComplex.openCell_subset_complex _ _ hb,
      (otherCells_disjoint a).notMem_of_mem_left hx⟩
  · rintro ⟨hxC, hxa⟩
    have hx := (CWComplex.iUnion_openCell_eq_complex (C := C)).symm.subset hxC
    obtain ⟨n, i, hxi⟩ := by simpa only [mem_iUnion] using hx
    exact mem_iUnion.mpr ⟨⟨⟨n, i⟩, fun he => hxa (he ▸ hxi)⟩, hxi⟩

lemma otherCells_union_closedCell (a : CellIndex C) :
    otherCells a ∪ CWComplex.closedCell a.1 a.2 = C := by
  rw [otherCells_eq_diff]
  exact subset_antisymm
    (union_subset diff_subset (CWComplex.closedCell_subset_complex _ _))
    (fun x hx => by
      by_cases hxa : x ∈ CWComplex.openCell a.1 a.2
      · exact Or.inr (CWComplex.openCell_subset_closedCell _ _ hxa)
      · exact Or.inl ⟨hx, hxa⟩)

end Submission.Lib.CWCellInduction
