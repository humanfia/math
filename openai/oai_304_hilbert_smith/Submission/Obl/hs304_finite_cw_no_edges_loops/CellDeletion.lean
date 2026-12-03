import Mathlib.Topology.CWComplex.Classical.Subcomplex
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Lattice
import Mathlib.SetTheory.Cardinal.Finite

namespace Submission.Obl.hs304_finite_cw_no_edges_loops

open Set

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y]
variable (C : Set Y) [Topology.CWComplex C]

/-- A cell of dimension at most `n` meets another open `n`-cell only when they coincide. -/
theorem disjoint_closedCell_topCell {m n : ℕ} (j : Topology.CWComplex.cell C m)
    (i : Topology.CWComplex.cell C n) (hmn : m ≤ n)
    (hne : (⟨m, j⟩ : Σ k, Topology.CWComplex.cell C k) ≠ ⟨n, i⟩) :
    Disjoint (Topology.CWComplex.closedCell (C := C) m j) (Topology.CWComplex.openCell (C := C) n i) := by
  rw [← Topology.CWComplex.cellFrontier_union_openCell_eq_closedCell (C := C)]
  apply Disjoint.union_left
  · exact (Topology.CWComplex.disjoint_skeletonLT_openCell (C := C)
      (n := (m : ℕ∞)) (j := i) (ENat.natCast_le_natCast.mpr hmn)).mono_left
        (Topology.CWComplex.cellFrontier_subset_skeletonLT (C := C) m j)
  · exact Topology.CWComplex.disjoint_openCell_of_ne (C := C) hne

/-- Deleting the interior of a cell of maximal dimension leaves a subcomplex. -/
noncomputable def deleteTopCell (a : Σ n, Topology.CWComplex.cell C n)
    (htop : ∀ b : Σ n, Topology.CWComplex.cell C n, b.1 ≤ a.1) : Topology.CWComplex.Subcomplex C :=
  Topology.CWComplex.Subcomplex.mk' C (C \ Topology.CWComplex.openCell (C := C) a.1 a.2)
    (fun n => {j | (⟨n, j⟩ : Σ k, Topology.CWComplex.cell C k) ≠ a})
    (by
      intro n j x hx
      refine ⟨Topology.CWComplex.closedCell_subset_complex (C := C) n j.1 hx, ?_⟩
      exact (disjoint_closedCell_topCell C j.1 a.2 (htop ⟨n, j.1⟩) j.2).notMem_of_mem_left hx)
    (by
      ext x
      simp only [mem_iUnion, mem_sdiff]
      constructor
      · rintro ⟨n, j, hx⟩
        exact ⟨Topology.CWComplex.openCell_subset_complex (C := C) n j.1 hx,
          (Topology.CWComplex.disjoint_openCell_of_ne (C := C) j.2).notMem_of_mem_left hx⟩
      · rintro ⟨hxC, hxa⟩
        rw [← Topology.CWComplex.iUnion_openCell_eq_complex (C := C)] at hxC
        obtain ⟨n, hj⟩ := mem_iUnion.mp hxC
        obtain ⟨j, hxj⟩ := mem_iUnion.mp hj
        refine ⟨n, ⟨j, ?_⟩, hxj⟩
        rintro rfl
        exact hxa hxj)

@[simp]
theorem coe_deleteTopCell (a : Σ n, Topology.CWComplex.cell C n)
    (htop : ∀ b : Σ n, Topology.CWComplex.cell C n, b.1 ≤ a.1) :
    (deleteTopCell C a htop : Set Y) = C \ Topology.CWComplex.openCell (C := C) a.1 a.2 := rfl

@[simp]
theorem deleteTopCell_I (a : Σ n, Topology.CWComplex.cell C n)
    (htop : ∀ b : Σ n, Topology.CWComplex.cell C n, b.1 ≤ a.1) (n : ℕ) :
    (deleteTopCell C a htop).I n = {j | (⟨n, j⟩ : Σ k, Topology.CWComplex.cell C k) ≠ a} := rfl

theorem topCell_frontier_subset_delete (a : Σ n, Topology.CWComplex.cell C n)
    (htop : ∀ b : Σ n, Topology.CWComplex.cell C n, b.1 ≤ a.1) :
    Topology.CWComplex.cellFrontier (C := C) a.1 a.2 ⊆ (deleteTopCell C a htop : Set Y) := by
  intro x hx
  refine ⟨Topology.CWComplex.cellFrontier_subset_complex (C := C) _ _ hx, ?_⟩
  exact (Topology.CWComplex.disjoint_skeletonLT_openCell (C := C)
    (n := (a.1 : ℕ∞)) (j := a.2) le_rfl).notMem_of_mem_left
      (Topology.CWComplex.cellFrontier_subset_skeletonLT (C := C) _ _ hx)

theorem delete_union_closedCell (a : Σ n, Topology.CWComplex.cell C n)
    (htop : ∀ b : Σ n, Topology.CWComplex.cell C n, b.1 ≤ a.1) :
    (deleteTopCell C a htop : Set Y) ∪ Topology.CWComplex.closedCell (C := C) a.1 a.2 = C := by
  rw [coe_deleteTopCell]
  apply subset_antisymm
  · exact union_subset sdiff_subset (Topology.CWComplex.closedCell_subset_complex (C := C) _ _)
  · intro x hx
    by_cases h : x ∈ Topology.CWComplex.openCell (C := C) a.1 a.2
    · exact Or.inr (Topology.CWComplex.openCell_subset_closedCell (C := C) _ _ h)
    · exact Or.inl ⟨hx, h⟩

/-- The deleted cell is absent from the total cell type of the remainder. -/
theorem deleteTopCell_card_lt [Topology.CWComplex.Finite C]
    (a : Σ n, Topology.CWComplex.cell C n)
    (htop : ∀ b : Σ n, Topology.CWComplex.cell C n, b.1 ≤ a.1) :
    Nat.card (Σ n, Topology.CWComplex.cell (deleteTopCell C a htop : Set Y) n) <
      Nat.card (Σ n, Topology.CWComplex.cell C n) := by
  classical
  let E := deleteTopCell C a htop
  letI := Topology.CWComplex.finite_cells_of_finite (C := C)
  letI := Topology.CWComplex.finite_cells_of_finite (C := (E : Set Y))
  letI := Fintype.ofFinite (Σ n, Topology.CWComplex.cell C n)
  letI := Fintype.ofFinite (Σ n, Topology.CWComplex.cell (E : Set Y) n)
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  let f : (Σ n, Topology.CWComplex.cell (E : Set Y) n) →
      (Σ n, Topology.CWComplex.cell C n) := fun b => ⟨b.1, b.2.1⟩
  apply Fintype.card_lt_of_injective_of_notMem f
    (Function.injective_id.sigma_map (fun _ => Subtype.val_injective)) (b := a)
  rintro ⟨⟨n, j⟩, h⟩
  exact j.2 h

/-- A nonzero-dimensional cell has a boundary point in the remainder. -/
theorem deleteTopCell_nonempty (a : Σ n, Topology.CWComplex.cell C n)
    (htop : ∀ b : Σ n, Topology.CWComplex.cell C n, b.1 ≤ a.1) (ha : a.1 ≠ 0) :
    Nonempty (deleteTopCell C a htop : Set Y) := by
  obtain ⟨x, hx⟩ := Topology.RelCWComplex.nonempty_cellFrontier ha a.2
  exact ⟨⟨x, topCell_frontier_subset_delete C a htop hx⟩⟩

/-- With only zero-dimensional cells, an at-most-one-vertex complex is a subsingleton. -/
theorem subsingleton_of_cells_zero [Subsingleton (Topology.CWComplex.cell C 0)]
    (hzero : ∀ a : Σ n, Topology.CWComplex.cell C n, a.1 = 0) : Subsingleton C := by
  have hvertex (x : C) : ∃ j : Topology.CWComplex.cell C 0,
      (x : Y) = Topology.CWComplex.map (C := C) 0 j ![] := by
    have hx := x.2
    simp only [← Topology.CWComplex.iUnion_openCell_eq_complex (C := C)] at hx
    obtain ⟨n, hx⟩ := mem_iUnion.mp hx
    obtain ⟨j, hx⟩ := mem_iUnion.mp hx
    obtain rfl := hzero ⟨n, j⟩
    exact ⟨j, by simpa only [Topology.CWComplex.openCell_zero_eq_singleton,
      mem_singleton_iff, Topology.CWComplex.map_def] using hx⟩
  constructor
  intro x y
  obtain ⟨i, hi⟩ := hvertex x
  obtain ⟨j, hj⟩ := hvertex y
  apply Subtype.ext
  rw [hi, hj, Subsingleton.elim i j]

end Submission.Obl.hs304_finite_cw_no_edges_loops
