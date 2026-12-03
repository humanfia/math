-- Adapted from: here:o004
import Mathlib.Topology.Separation.DisjointCover
import Mathlib.Order.Filter.Bases.Finite

/-!
# Disjoint open refinements around compact zero-dimensional subsets

The neighborhood version of a profinite clopen partition is useful when
lifting sheaf sections near a compact orbit: disjoint pieces on the fiber
can be replaced by disjoint ambient opens, subordinate to prescribed opens.
-/

namespace Submission.Lib.HS304SheafCharacters

open scoped Submission.Lib.HS304SheafCharacters

open Set TopologicalSpace Topology
open scoped Function

set_option backward.isDefEq.respectTransparency false

variable {X : Type*} [TopologicalSpace X] [T2Space X]

/-- A finite disjoint family of compact sets has disjoint open neighborhoods,
which can simultaneously be kept in prescribed open supersets. -/
theorem disjoint_compact_open_neighborhoods {ι : Type*} [Finite ι]
    (C : ι → Set X) (hC : ∀ i, IsCompact (C i)) (hd : Pairwise (Disjoint on C))
    (U : ι → Opens X) (hCU : ∀ i, C i ⊆ U i) :
    ∃ V : ι → Opens X, (∀ i, C i ⊆ V i) ∧ (∀ i, V i ≤ U i) ∧
      Pairwise (Disjoint on V) := by
  have hfilters : Pairwise (Disjoint on fun i => 𝓝ˢ (C i)) := by
    intro i j hij
    exact (SeparatedNhds.of_isCompact_isCompact_isClosed
      (hC i) (hC j) (hC j).isClosed (hd hij)).disjoint_nhdsSet
  obtain ⟨W, hW, hWd⟩ := hfilters.exists_mem_filter_basis_of_disjoint
    (fun i => hasBasis_nhdsSet (C i))
  refine ⟨fun i => ⟨W i ∩ U i, (hW i).1.inter (U i).isOpen⟩,
    fun i x hx => ⟨(hW i).2 hx, hCU i hx⟩, fun i => inter_subset_right, ?_⟩
  intro i j hij
  have h : Disjoint (W i ∩ (U i : Set X)) (W j ∩ (U j : Set X)) :=
    (show Disjoint (W i) (W j) from hWd hij).mono inter_subset_left inter_subset_left
  exact Opens.coe_disjoint.mp h

/-- Any open cover of a compact totally disconnected subset can be refined,
on a neighborhood of that subset, by finitely many disjoint ambient opens. -/
theorem disjoint_open_refinement_near_compact {ι : Type*}
    (C : Set X) (hC : IsCompact C) [TotallyDisconnectedSpace C]
    (U : ι → Opens X) (hcov : C ⊆ ⋃ i, (U i : Set X)) :
    ∃ (n : ℕ) (V : Fin n → Opens X) (r : Fin n → ι),
      (∀ j, V j ≤ U (r j)) ∧ C ⊆ ⋃ j, (V j : Set X) ∧ Pairwise (Disjoint on V) := by
  classical
  have : CompactSpace C := isCompact_iff_compactSpace.mp hC
  let UC : ι → Opens C := fun i =>
    ⟨Subtype.val ⁻¹' (U i : Set X), (U i).isOpen.preimage continuous_subtype_val⟩
  have hUC : IsOpenCover UC := by
    apply top_le_iff.mp
    intro x _
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hcov x.2)
    exact Opens.mem_iSup.mpr ⟨i, hi⟩
  obtain ⟨n, P, hP, hPc, hPd⟩ := hUC.exists_finite_nonempty_disjoint_clopen_cover
  choose r hr using fun j => (hP j).2
  let D : Fin n → Set X := fun j => Subtype.val '' (P j : Set C)
  have hD (j) : IsCompact (D j) :=
    (P j).isClosed.isCompact.image continuous_subtype_val
  have hDd : Pairwise (Disjoint on D) := by
    intro i j hij
    change Disjoint (D i) (D j)
    rw [disjoint_left]
    rintro z ⟨a, ha, haz⟩ ⟨b, hb, hbz⟩
    have hab : a = b := Subtype.ext (haz.trans hbz.symm)
    subst b
    have h : Disjoint (P i) (P j) := hPd hij
    have hsets : Disjoint (P i : Set C) (P j : Set C) := Clopens.coe_disjoint.mpr h
    exact disjoint_left.mp hsets ha hb
  have hDU (j) : D j ⊆ U (r j) := by
    rintro _ ⟨x, hx, rfl⟩
    exact hr j hx
  obtain ⟨V, hDV, hVU, hVd⟩ :=
    disjoint_compact_open_neighborhoods D hD hDd (fun j => U (r j)) hDU
  refine ⟨n, V, r, hVU, ?_, hVd⟩
  intro x hx
  obtain ⟨j, hj⟩ := mem_iUnion.mp (hPc (mem_univ (⟨x, hx⟩ : C)))
  exact mem_iUnion.mpr ⟨j, hDV j ⟨⟨x, hx⟩, hj, rfl⟩⟩

end Submission.Lib.HS304SheafCharacters
