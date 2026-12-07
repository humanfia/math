-- Adapted from: here:o061
import Submission.Lib.AffineArrangement

/-! Compatible triangulations from cuts on the frontier.
On a relative open cell disjoint from the frontier, membership in a closed region
is constant. Passing to the closure of that cell gives the solid triangulation. -/

open Set LeanEval.KnotTheory Submission.Lib.AffineArrangement Geometry

namespace Submission.Lib.PolyhedralRegions

/-- A set contains the whole closed cell of each of its points. -/
def IsUnionOfCells (A : Arrangement) (S : Set R3) : Prop :=
  ∀ x ∈ S, Dc A x ⊆ S

/-- Finitely many cuts suffice, even after adding further planes to the arrangement. -/
def HasCutPlanes (S : Set R3) : Prop :=
  ∃ F : Finset (R3 →ᵃ[ℝ] ℝ), ∀ A : Arrangement, F ⊆ A.forms → IsUnionOfCells A S

theorem IsUnionOfCells.union {A : Arrangement} {S U : Set R3} (hS : IsUnionOfCells A S)
    (hU : IsUnionOfCells A U) : IsUnionOfCells A (S ∪ U) := by
  intro x hx y hy
  exact hx.elim (fun hs => Or.inl (hS x hs hy)) (fun hu => Or.inr (hU x hu hy))

theorem IsUnionOfCells.inter {A : Arrangement} {S U : Set R3} (hS : IsUnionOfCells A S)
    (hU : IsUnionOfCells A U) : IsUnionOfCells A (S ∩ U) :=
  fun x hx _ hy => ⟨hS x hx.1 hy, hU x hx.2 hy⟩

theorem HasCutPlanes.union {S U : Set R3} (hS : HasCutPlanes S) (hU : HasCutPlanes U) :
    HasCutPlanes (S ∪ U) := by
  classical
  obtain ⟨F, hF⟩ := hS
  obtain ⟨G, hG⟩ := hU
  exact ⟨F ∪ G, fun A h => (hF A (Finset.union_subset_iff.mp h).1).union
    (hG A (Finset.union_subset_iff.mp h).2)⟩

theorem HasCutPlanes.finite_family {ι : Type*} [Finite ι] (S : ι → Set R3)
    (hS : ∀ i, HasCutPlanes (S i)) :
    ∃ F : Finset (R3 →ᵃ[ℝ] ℝ), ∀ A : Arrangement, F ⊆ A.forms →
      ∀ i, IsUnionOfCells A (S i) := by
  classical
  let := Fintype.ofFinite ι
  choose F hF using hS
  exact ⟨Finset.univ.biUnion F, fun A h i =>
    hF i A ((Finset.subset_biUnion_of_mem F (Finset.mem_univ i)).trans h)⟩

theorem HasCutPlanes.iUnion {ι : Type*} [Finite ι] (S : ι → Set R3)
    (hS : ∀ i, HasCutPlanes (S i)) : HasCutPlanes (⋃ i, S i) := by
  obtain ⟨F, hF⟩ := HasCutPlanes.finite_family S hS
  refine ⟨F, fun A h x hx y hy => ?_⟩
  obtain ⟨i, hi⟩ := mem_iUnion.mp hx
  exact mem_iUnion.mpr ⟨i, hF A h i x hi hy⟩

theorem convex_open_cell (A : Arrangement) (x : R3) : Convex ℝ (Cc A x) := by
  intro y hy z hz a b ha hb hab
  rcases ha.eq_or_lt with rfl | h
  · simpa [show b = 1 by linarith] using hz
  · rw [show b = 1 - a by linarith]
    exact combo_mem_Cc hy (Cc_subset_Dc x hz) h (by linarith)

theorem closed_cell_subset_closure (A : Arrangement) (x : R3) :
    Dc A x ⊆ closure (Cc A x) := by
  intro y hy
  apply closure_mono (s := openSegment ℝ x y) _ (segment_subset_closure_openSegment
    (right_mem_segment ℝ x y))
  rintro _ ⟨a, b, ha, hb, hab, rfl⟩
  rw [show b = 1 - a by linarith]
  exact combo_mem_Cc (self_mem_Cc x) hy ha (by linarith)

/-- A triangulation adapted to the frontier of a closed set is adapted to the set. -/
theorem IsUnionOfCells.of_frontier {A : Arrangement} {S : Set R3} (hS : IsClosed S)
    (h : IsUnionOfCells A (frontier S)) : IsUnionOfCells A S := by
  intro x hx
  by_cases hxf : x ∈ frontier S
  · exact (h x hxf).trans hS.frontier_subset
  have hopen : Cc A x ⊆ interior S ∪ Sᶜ := by
    intro y hy
    by_cases hyS : y ∈ S
    · left
      by_contra hi
      have hf : y ∈ frontier S := hS.frontier_eq.symm ▸ ⟨hyS, hi⟩
      apply hxf
      apply h y hf
      rw [Dc_eq_of_mem_Cc hy]
      exact self_mem_Dc _
    · exact Or.inr hyS
  have hsub := (convex_open_cell A x).isPreconnected.subset_or_subset
    isOpen_interior hS.isOpen_compl (disjoint_compl_right.mono_left interior_subset) hopen
  rcases hsub with hint | hout
  · exact (closed_cell_subset_closure A x).trans (closure_minimal (hint.trans interior_subset) hS)
  · exact (hout (self_mem_Cc _) hx).elim

theorem HasCutPlanes.of_frontier {S : Set R3} (hS : IsClosed S)
    (h : HasCutPlanes (frontier S)) : HasCutPlanes S := by
  obtain ⟨F, hF⟩ := h
  exact ⟨F, fun A h => (hF A h).of_frontier hS⟩

/-- The same mesh triangulates a bounded closed region and its frontier as a subcomplex. -/
theorem triangulate_closed_region {A : Arrangement} {S : Set R3} (hS : IsCompact S)
    (h : IsUnionOfCells A (frontier S)) :
    (complex A S).space = S ∧ (complex A (frontier S)).space = frontier S ∧
      complex A (frontier S) ≤ complex A S := by
  have hs := hS.isClosed.frontier_subset
  refine ⟨space_eq_of_cells hS.isBounded (h.of_frontier hS.isClosed),
    space_eq_of_cells (hS.isBounded.subset hs) h, ?_⟩
  rintro s ⟨hne, hc, x, hx, hsub⟩
  exact ⟨hne, hc, x, hs hx, hsub⟩

section
variable {X : Type*} [TopologicalSpace X] {P D : Set X}

/-- The open exterior has both boundary surfaces in its closure. -/
theorem exterior_regular (hD : closure (interior D) = D) (hp : IsClosed P)
    (hin : P ⊆ interior D) : closure (interior (D \ interior P)) = D \ interior P := by
  have hcD : IsClosed D := hD ▸ isClosed_closure
  refine Subset.antisymm ((hcD.sdiff isOpen_interior).closure_interior_subset) ?_
  intro x hx
  have hsub : interior D ∩ Pᶜ ⊆ interior (D \ interior P) := by
    apply interior_maximal _ (isOpen_interior.inter hp.isOpen_compl)
    exact fun _ h => ⟨interior_subset h.1, fun hp' => h.2 (interior_subset hp')⟩
  apply closure_mono hsub
  by_cases h : x ∈ P
  · apply isOpen_interior.inter_closure
    exact ⟨hin h, by rw [closure_compl]; exact hx.2⟩
  · apply hp.isOpen_compl.closure_inter
    exact ⟨hD.symm ▸ hx.1, h⟩

/-- Regularity of the inner region identifies the two components of the boundary data. -/
theorem exterior_frontier (hcD : IsClosed D) (hr : closure (interior P) = P)
    (hin : P ⊆ interior D) : frontier (D \ interior P) = frontier D ∪ frontier P := by
  have hp : IsClosed P := hr ▸ isClosed_closure
  rw [(hcD.sdiff isOpen_interior).frontier_eq, hcD.frontier_eq, hp.frontier_eq,
    sdiff_eq D, interior_inter, interior_compl, hr]
  ext x
  simp only [mem_sdiff, mem_inter_iff, mem_compl_iff, mem_union]
  have h₁ : x ∈ interior P → x ∈ P := @interior_subset _ _ P x
  have h₂ : x ∈ P → x ∈ interior D := @hin x
  have h₃ : x ∈ interior D → x ∈ D := @interior_subset _ _ D x
  tauto

end

end Submission.Lib.PolyhedralRegions
