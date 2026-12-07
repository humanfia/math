-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/PiecewiseLinear/DerivedNeighborhoodCellBoundary.lean, DifferentialGeometry/Topology/PiecewiseLinear/DerivedNeighborhoodCellFrontier.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.PiecewiseLinear.BoundaryDerivedNeighborhood
import Submission.DG.Topology.PiecewiseLinear.ManifoldInteriorDensity
import Submission.DG.Topology.PiecewiseLinear.ManifoldSubcomplexBoundary

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/DerivedNeighborhoodCellBoundary.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

open Classical in
omit [FiniteDimensional ℝ E] in
theorem derivedNeighborhood_space_of_insert_face
    (K L : Geometry.SimplicialComplex ℝ E) (hLK : L.faces ⊆ K.faces)
    {s : Finset E} (hs : s ∈ K.faces)
    (hproper : ∀ t : Finset E, t.Nonempty → t ⊂ s → t ∈ L.faces) :
    (derivedNeighborhood K (subcomplexGeneratedBy K (insert s L.faces))).space =
      (derivedNeighborhoodCell K s).space ∪ (derivedNeighborhood K L).space := by
  classical
  have hfaces : (subcomplexGeneratedBy K (insert s L.faces)).faces = insert s L.faces := by
    ext t
    constructor
    · rintro ⟨u, ⟨_, hu⟩, htu, ht⟩
      rcases hu with hus | hu
      · subst u
        by_cases hts : t = s
        · exact Or.inl hts
        · exact Or.inr (hproper t ht (Finset.ssubset_iff_subset_ne.mpr ⟨htu, hts⟩))
      · exact Or.inr (L.down_closed hu htu ht)
    · rintro (ht | ht)
      · subst t
        exact ⟨s, ⟨hs, Or.inl rfl⟩, Finset.Subset.rfl, K.nonempty_of_mem_faces hs⟩
      · exact ⟨t, ⟨hLK ht, Or.inr ht⟩, Finset.Subset.rfl, L.nonempty_of_mem_faces ht⟩
  rw [← iUnion_derivedNeighborhoodCell_space K _ (subcomplexGeneratedBy_faces_subset K _),
    ← iUnion_derivedNeighborhoodCell_space K L hLK]
  ext x
  simp only [mem_iUnion, hfaces, mem_insert_iff, mem_union]
  aesop

open Classical in
theorem derivedNeighborhoodCell_inter_subset_boundary_derivedNeighborhood
    {n : ℕ} (K L : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary (n + 2) K) (hLK : L.faces ⊆ K.faces)
    {s : Finset E} (hs : s ∈ K.faces) (hsL : s ∉ L.faces) :
    (derivedNeighborhoodCell K s).space ∩ (derivedNeighborhood K L).space ⊆
      (boundaryComplex (n + 2) (derivedNeighborhood K L)).space := by
  classical
  let C := derivedNeighborhoodCell K s
  let N := derivedNeighborhood K L
  let _ : Finite C.faces := (derivedNeighborhoodCell_faces_finite K s).to_subtype
  let _ : Finite N.faces := (derivedNeighborhood_faces_finite K L).to_subtype
  have hC : IsCombinatorialManifoldWithBoundary (n + 2) C :=
    (hK.isPLBall_derivedNeighborhoodCell hs).isCombinatorialManifoldWithBoundary
  have hN : IsCombinatorialManifoldWithBoundary (n + 2) N := hK.derivedNeighborhood L
  have hI : C.space ∩ N.space ⊆ (boundaryComplex (n + 2) C).space := by
    rintro x ⟨hxC, hxN⟩
    change x ∈ (derivedNeighborhood K L).space at hxN
    rw [← iUnion_derivedNeighborhoodCell_space K L hLK] at hxN
    obtain ⟨t, ht, hxt⟩ := mem_iUnion₂.mp hxN
    exact hK.derivedNeighborhoodCell_inter_subset_boundaryComplex hs (hLK ht)
      (fun h => hsL (h.symm ▸ ht)) ⟨hxC, hxt⟩
  have hCclosure : C.space ⊆ closure (K.space \ N.space) := by
    apply hC.space_subset_closure_sdiff_boundaryComplex_space.trans
    apply closure_mono
    rintro x ⟨hxC, hxB⟩
    exact ⟨derivedNeighborhoodCell_space_subset K s hxC, fun hxN => hxB (hI ⟨hxC, hxN⟩)⟩
  rintro x ⟨hxC, hxN⟩
  exact inter_closure_sdiff_subset_boundaryComplex K N hK hN
    (derivedNeighborhood_space_subset K L) ⟨hxN, hCclosure hxC⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/DerivedNeighborhoodCellBoundary.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/DerivedNeighborhoodCellFrontier.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

open Classical in
theorem derivedNeighborhoodCell_inter_derivedNeighborhood_eq_iUnion
    (K L : Geometry.SimplicialComplex ℝ E) (hLK : L.faces ⊆ K.faces)
    {s : Finset E} (hs : s ∈ K.faces) (hsL : s ∉ L.faces)
    (hcard : ∀ t ∈ L.faces, t.card ≤ s.card)
    (hproper : ∀ t : Finset E, t.Nonempty → t ⊂ s → t ∈ L.faces) :
    (derivedNeighborhoodCell K s).space ∩ (derivedNeighborhood K L).space =
      ⋃ t ∈ (simplexBoundary s (K.indep hs)).faces,
        (derivedNeighborhoodCell K s).space ∩ (derivedNeighborhoodCell K t).space := by
  classical
  rw [← iUnion_derivedNeighborhoodCell_space K L hLK]
  apply Subset.antisymm
  · rintro x ⟨hxs, hxL⟩
    obtain ⟨t, ht, hxt⟩ := mem_iUnion₂.mp hxL
    have hne : t ≠ s := fun h => hsL (h ▸ ht)
    have hts : t ⊆ s := by
      rcases subset_or_subset_of_nonempty_derivedNeighborhoodCell_inter K
        (hLK ht) hs ⟨x, hxt, hxs⟩ with h | h
      · exact h
      · exact (hne (Finset.eq_of_subset_of_card_le h (hcard t ht)).symm).elim
    exact mem_iUnion₂.mpr
      ⟨t, ⟨hts, L.nonempty_of_mem_faces ht, hne⟩, hxs, hxt⟩
  · intro x hx
    obtain ⟨t, ht, hxs, hxt⟩ := mem_iUnion₂.mp hx
    exact ⟨hxs, mem_iUnion₂.mpr
      ⟨t, hproper t ht.2.1 (Finset.ssubset_iff_subset_ne.mpr ⟨ht.1, ht.2.2⟩), hxt⟩⟩

open Classical in
theorem boundaryComplex_derivedNeighborhoodCell_space
    [FiniteDimensional ℝ E] {n : ℕ} (K : Geometry.SimplicialComplex ℝ E)
    [Finite K.faces] (hK : IsCombinatorialManifold (n + 2) K)
    {s : Finset E} (hs : s ∈ K.faces) :
    (boundaryComplex (n + 2) (derivedNeighborhoodCell K s)).space =
      (derivedNeighborhoodCell K s).space ∩
        ⋃ t ∈ K.faces \ {s}, (derivedNeighborhoodCell K t).space := by
  classical
  let C := derivedNeighborhoodCell K s
  let R := ⋃ t ∈ K.faces \ {s}, (derivedNeighborhoodCell K t).space
  let _ : Finite C.faces := (derivedNeighborhoodCell_faces_finite K s).to_subtype
  have hKw := hK.isCombinatorialManifoldWithBoundary
  have hC := hKw.isPLBall_derivedNeighborhoodCell hs
  have hfin : (K.faces \ {s}).Finite := (Set.toFinite K.faces).subset sdiff_subset
  have hclosed : IsClosed R := hfin.isClosed_biUnion fun t ht =>
    (hKw.isPLBall_derivedNeighborhoodCell ht.1).isPolyhedron.isClosed
  have hsub : (secondDerived K).space \ C.space ⊆ R := by
    rintro x ⟨hxK, hxC⟩
    have hxK' : x ∈ K.space := (secondDerived_isSubdivision K).space_eq ▸ hxK
    obtain ⟨t, ht, hxt⟩ := mem_iUnion₂.mp
      (space_subset_iUnion_derivedNeighborhoodCell_space K K Subset.rfl hxK')
    have hne : t ≠ s := fun h =>
      hxC (show x ∈ (derivedNeighborhoodCell K s).space from h ▸ hxt)
    exact mem_iUnion₂.mpr ⟨t, ⟨ht, hne⟩, hxt⟩
  have hboundary : (boundaryComplex (n + 2) C).space ⊆ R :=
    (boundaryComplex_space_subset_closure_sdiff_of_isCombinatorialManifold
      (secondDerived K) C (hK.of_isSubdivision (secondDerived_isSubdivision K))
      hC.isCombinatorialManifoldWithBoundary (derivedNeighborhoodCell_faces_subset K s)).trans
        (closure_minimal hsub hclosed)
  apply Subset.antisymm
  · exact subset_inter (boundaryComplex_space_subset (n + 2) C) hboundary
  · rintro x ⟨hxs, hxR⟩
    obtain ⟨t, ht, hxt⟩ := mem_iUnion₂.mp hxR
    exact hKw.derivedNeighborhoodCell_inter_subset_boundaryComplex hs ht.1
        (fun h => ht.2 h.symm) ⟨hxs, hxt⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/DerivedNeighborhoodCellFrontier.lean ======
