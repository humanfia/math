-- Adapted from: here:o042
import Submission.Lib.PolyhedralPairs

namespace Submission.Lib.CubicalNeighborhood

open Set LeanEval.KnotTheory Submission.Lib.PolyhedralPairs

/-- The union of the four-vertex faces has the same ambient interior as the whole complex. -/
theorem full_faces_interior (K : Geometry.SimplicialComplex ℝ R3) (hK : K.faces.Finite) :
    ∃ T : Finset (Fin 4 → R3),
      interior (⋃ t ∈ T, solid t) = interior K.space ∧
      ∀ t ∈ T, AffineIndependent ℝ t ∧
        ∃ s ∈ K.faces, range t = (s : Set R3) := by
  classical
  let F : Set (Finset R3) := {s ∈ K.faces | s.card = 4}
  let G : Set (Finset R3) := {s ∈ K.faces | s.card ≠ 4}
  have hF : F.Finite := hK.subset fun _ hs => hs.1
  have hG : G.Finite := hK.subset fun _ hs => hs.1
  let := hF.fintype
  let v (s : F) : Fin 4 → R3 := Subtype.val ∘ (Finset.equivFinOfCardEq s.2.2).symm
  have hv (s : F) : range (v s) = (s.val : Set R3) :=
    (EquivLike.range_comp _ _).trans Subtype.range_coe
  let T := Finset.univ.image v
  have hT : (⋃ t ∈ T, solid t) = ⋃ s ∈ F, convexHull ℝ (s : Set R3) := by
    ext x
    unfold solid
    simp [T, hv]
  have hclosed (s : Finset R3) : IsClosed (convexHull ℝ (s : Set R3)) :=
    (s.finite_toSet.isCompact_convexHull ℝ).isClosed
  have hempty (s) (hs : s ∈ G) : interior (convexHull ℝ (s : Set R3)) = ∅ := by
    apply not_nonempty_iff_eq_empty.mp
    intro h
    have hspan := affineSpan_eq_top_of_nonempty_interior h
    have hi := K.indep hs.1
    apply hs.2
    have hrange : range ((↑) : s → R3) = (s : Set R3) := Subtype.range_coe
    have hc := hi.affineSpan_eq_top_iff_card_eq_finrank_add_one.mp
      (hrange.symm ▸ hspan)
    simpa [R3] using hc
  have hGe : interior (⋃ s ∈ G, convexHull ℝ (s : Set R3)) = ∅ := by
    apply (hG.isClosed_biUnion fun s _ => hclosed s).isNowhereDense_iff.mp
    rw [← hG.coe_toFinset, Finset.set_biUnion_coe]
    exact IsNowhereDense.biUnion fun s hs =>
      (hclosed s).isNowhereDense_iff.mpr (hempty _ (hG.mem_toFinset.mp hs))
  have hFG : F ∪ G = K.faces := by ext s; simp [F, G]; tauto
  refine ⟨T, ?_, ?_⟩
  · unfold Geometry.SimplicialComplex.space
    rw [hT, ← hFG, biUnion_union,
      interior_union_isClosed_of_interior_empty (hF.isClosed_biUnion fun s _ => hclosed s) hGe]
  · intro t ht
    obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp ht
    exact ⟨(affineIndependent_equiv _).mpr (K.indep s.2.1), s, s.2.1, hv s⟩

/-- On a regular closed carrier, a finite triangulation on whose simplices
f is affine supplies a cover by nondegenerate tetrahedra with those formulas. -/
theorem affineCover_of_triangulation {P : Set R3} {f : R3 → R3}
    (K : Geometry.SimplicialComplex ℝ R3) (hK : K.faces.Finite) (hP : K.space = P)
    (hreg : closure (interior P) = P)
    (hf : ∀ s ∈ K.faces, ∃ A : R3 →ᵃ[ℝ] R3, EqOn f A (convexHull ℝ (s : Set R3))) :
    AffineCoverOn f P := by
  obtain ⟨T, hint, hT⟩ := full_faces_interior K hK
  have hclosed : IsClosed (⋃ t ∈ T, solid t) := T.finite_toSet.isClosed_biUnion
    fun t _ => ((finite_range t).isCompact_convexHull ℝ).isClosed
  refine ⟨T, Subset.antisymm ?_ ?_, ?_⟩
  · refine iUnion₂_subset fun t ht => ?_
    obtain ⟨s, hs, hr⟩ := (hT t ht).2
    unfold solid
    rw [hr, ← hP]
    exact K.convexHull_subset_space hs
  · rw [← hreg, ← hP, ← hint]
    exact closure_minimal interior_subset hclosed
  · intro t ht
    obtain ⟨hi, s, hs, hr⟩ := hT t ht
    refine ⟨hi, ?_⟩
    unfold solid
    rw [hr]
    exact hf s hs

end Submission.Lib.CubicalNeighborhood
