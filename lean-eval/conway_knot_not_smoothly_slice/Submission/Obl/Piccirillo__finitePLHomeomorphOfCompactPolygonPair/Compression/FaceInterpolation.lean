-- Adapted from this LOT tree, o014 (x0096, x0043), f1bea47, Submission/Obl/Piccirillo__vertexMovesOfTopEquivalence/FaceInterpolation.lean.
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.GraphSkeleton

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression

open Set Geometry LeanEval.KnotTheory AffineMap

theorem interpolate_independent_points {s : Finset R3} (hs : AffineIndependent ℝ ((↑) : s → R3))
    (v : R3 → R3) : ∃ A : R3 →ᵃ[ℝ] R3, EqOn A v (s : Set R3) := by
  classical
  obtain ⟨U,hU,hi,hspan⟩ := exists_subset_affineIndependent_affineSpan_eq_top hs
  let B : AffineBasis U ℝ R3 := ⟨Subtype.val,hi,by rwa [Subtype.range_coe]⟩
  let := B.finite
  let := Fintype.ofFinite U
  let L (j : U) := (lineMap (k := ℝ) (0 : R3) (v j.val)).comp (B.coord j)
  refine ⟨∑ j, L j,fun p hp => ?_⟩
  let i : U := ⟨p,hU hp⟩
  change (∑ j, L j) (B i) = v i.val
  let ev : (R3 →ᵃ[ℝ] R3) →+ R3 := ⟨⟨fun A => A (B i),rfl⟩,fun _ _ => rfl⟩
  change ev (∑ j, L j) = v i.val
  rw [map_sum,Finset.sum_eq_single i]
  · change lineMap (k := ℝ) 0 (v i.val) (B.coord i (B i)) = v i.val
    simp
  · intro j _ h
    change lineMap (k := ℝ) 0 (v j.val) (B.coord j (B i)) = 0
    simp [B.coord_apply_ne h]
  · simp

/-- Affine interpolation of arbitrary vertex data on a simplicial complex.
All interpolation formulas are ambient affine maps, including on lower
dimensional simplices. -/
theorem interpolate_complex (K : SimplicialComplex ℝ R3) (v : R3 → R3) :
    ∃ f : R3 → R3, ∀ s ∈ K.faces, ∃ L : R3 →ᵃ[ℝ] R3,
      EqOn f L (convexHull ℝ (s : Set R3)) ∧ EqOn L v (s : Set R3) := by
  classical
  choose map agrees using fun s : K.faces => interpolate_independent_points (K.indep s.property) v
  let face (x : K.space) : K.faces :=
    ⟨(K.mem_space_iff.mp x.property).choose,(K.mem_space_iff.mp x.property).choose_spec.1⟩
  have loc (x : K.space) : x.val ∈ convexHull ℝ ((face x).val : Set R3) := (K.mem_space_iff.mp x.property).choose_spec.2
  let f (x : R3) := if hx : x ∈ K.space then map (face ⟨x,hx⟩) x else x
  refine ⟨f,fun s hs => ⟨map ⟨s,hs⟩,?_,agrees _⟩⟩
  intro x hx
  have hxK := K.convexHull_subset_space hs hx
  let t := face ⟨x,hxK⟩
  change f x = _
  rw [show f x = map t x from dite_eq_left hxK]
  have hint := K.inter_subset_convexHull t.property hs ⟨loc ⟨x,hxK⟩,hx⟩
  apply AffineMap.eqOn_affineSpan _ (convexHull_subset_affineSpan _ hint)
  intro p hp
  exact (agrees t hp.1).trans (agrees ⟨s,hs⟩ hp.2).symm

theorem affineOnPolytopes_of_faces {K : SimplicialComplex ℝ R3} (fin : K.faces.Finite) {f : R3 → R3}
    (form : ∀ s ∈ K.faces, ∃ L : R3 →ᵃ[ℝ] R3, EqOn f L (convexHull ℝ (s : Set R3))) :
    AffineOnPolytopes f K.space := by
  classical
  refine ⟨fin.toFinset,by simp [SimplicialComplex.space],?_⟩
  intro s hs
  obtain ⟨L,hL⟩ := form s (fin.mem_toFinset.mp hs)
  exact ⟨L,hL.mono inter_subset_right⟩

theorem graphSkeleton_subset_space (K : SimplicialComplex ℝ R3) : graphSkeleton K ⊆ K.space := by
  apply union_subset K.vertices_subset_space
  exact iUnion₂_subset (fun s hs => iUnion_subset (fun _ => K.convexHull_subset_space hs))

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression
