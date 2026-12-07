-- Adapted from o088, Piccirillo__plApproximationOnOpenSet/PolygonImages.lean.
import Submission.Obl.Piccirillo__collarTriangulatedRegion.Polygon.PolygonalSchoenflies

/-! The image of a polygon under an injective continuous selection of
finitely many affine formulas is a polygon. The subdivision is only made
at isolated equalities of formulas on the original edges. -/

noncomputable section
open Set Submission.Obl.Piccirillo__collarTriangulatedRegion
open LeanEval.Topology.ClassificationOfSurfaces.Moise (Plane)
namespace Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage

private theorem extend_edge_equality {a b x y : Plane} {L M : Plane →ᵃ[ℝ] Plane}
    (hx : x ∈ segment ℝ a b) (hy : y ∈ segment ℝ a b) (hne : x ≠ y)
    (ex : L x = M x) (ey : L y = M y) : EqOn L M (segment ℝ a b) := by
  have hline : segment ℝ a b ⊆ affineSpan ℝ ({a,b} : Set Plane) := by
    rw [← convexHull_pair]; exact convexHull_subset_affineSpan ..
  have he : EqOn L M ({x,y} : Set Plane) := by
    rintro w (rfl|h)
    · exact ex
    · exact (mem_singleton_iff.mp h) ▸ ey
  have eqLine := AffineMap.eqOn_affineSpan he
  rw [affineSpan_pair_eq_of_mem_of_mem_of_ne (hline hx) (hline hy) hne] at eqLine
  exact eqLine.mono hline

private theorem one_formula_on_edge {a b : Plane} {f : Plane → Plane}
    (hc : ContinuousOn f (segment ℝ a b)) (F : Finset (Plane →ᵃ[ℝ] Plane))
    (hf : ∀ x ∈ segment ℝ a b, ∃ L ∈ F, f x = L x)
    (htie : ∀ L ∈ F, ∀ M ∈ F, ∀ x ∈ openSegment ℝ a b, L x = M x → EqOn L M (segment ℝ a b)) :
    ∃ L ∈ F, EqOn f L (segment ℝ a b) := by
  classical
  let m := midpoint ℝ a b
  have hm : m ∈ openSegment ℝ a b := midpoint_mem_openSegment ..
  have hm' := openSegment_subset_segment ℝ a b hm
  obtain ⟨L,hL,he⟩ := hf m hm'
  let Z (A : Plane →ᵃ[ℝ] Plane) := {x ∈ segment ℝ a b | f x = A x}
  have hseg : IsClosed (segment ℝ a b) := by
    rw [← convexHull_pair]
    exact ((finite_singleton b).insert a).isCompact_convexHull ℝ |>.isClosed
  have hZ A : IsClosed (Z A) := hseg.isClosed_eq hc A.continuous_of_finiteDimensional.continuousOn
  let B := F.filter (fun A => A m ≠ L m)
  let V := ⋃ A ∈ B, Z A
  have hV : IsClosed V := B.finite_toSet.isClosed_biUnion (fun A _ => hZ A)
  have hcover : openSegment ℝ a b ⊆ Z L ∪ V := by
    intro x hx
    have hx' := openSegment_subset_segment ℝ a b hx
    obtain ⟨M,hM,e⟩ := hf x hx'
    by_cases h : M m = L m
    · exact Or.inl ⟨hx',e.trans (htie M hM L hL m hm h hx')⟩
    · exact Or.inr (mem_iUnion₂.mpr ⟨M,Finset.mem_filter.mpr ⟨hM,h⟩,hx',e⟩)
  have hsub : openSegment ℝ a b ⊆ Z L := by
    intro x hx
    by_contra hn
    obtain ⟨y,hy,hyL,hyV⟩ := isPreconnected_closed_iff.mp (convex_openSegment (𝕜 := ℝ) a b).isPreconnected
      (Z L) V (hZ L) hV hcover ⟨m,hm,hm',he⟩ ⟨x,hx,(hcover hx).resolve_left hn⟩
    obtain ⟨M,hM,hyM⟩ := mem_iUnion₂.mp hyV
    obtain ⟨hMF,hne⟩ := Finset.mem_filter.mp hM
    exact hne (htie M hMF L hL y hy (hyM.2.symm.trans hyL.2) hm')
  refine ⟨L,hL,fun x hx => ?_⟩
  exact ((closure_minimal hsub (hZ L)) (segment_subset_closure_openSegment hx)).2

/-- Subdivide the polygon at finitely many points so that the continuous
embedding is affine on each edge of the new presentation. -/
theorem polygon_image_of_formulas (J : Moise.PolygonalCircle) {f : Plane → Plane}
    (hc : ContinuousOn f J.carrier) (hi : InjOn f J.carrier)
    (F : Finset (Plane →ᵃ[ℝ] Plane)) (hf : ∀ x ∈ J.carrier, ∃ L ∈ F, f x = L x) :
    ∃ J' : Moise.PolygonalCircle, J'.carrier = f '' J.carrier := by
  classical
  let : NeZero J.n := ⟨by have := J.three_le; omega⟩
  let bad (i : ZMod J.n) (L M : Plane →ᵃ[ℝ] Plane) :=
    {x ∈ J.edgeSegment i | L x = M x ∧ ¬ EqOn L M (J.edgeSegment i)}
  have hfinite i L M : (bad i L M).Finite := by
    apply Subsingleton.finite
    intro x hx y hy
    by_contra hn
    exact hx.2.2 (extend_edge_equality hx.1 hy.1 hn hx.2.1 hy.2.1)
  let cuts := ⋃ i, ⋃ L ∈ F, ⋃ M ∈ F, bad i L M
  have hcuts : cuts.Finite := finite_iUnion fun i => F.finite_toSet.biUnion
    fun L _ => F.finite_toSet.biUnion fun M _ => hfinite i L M
  have hsub : cuts ⊆ J.carrier := by
    intro x hx
    obtain ⟨i,h⟩ := mem_iUnion.mp hx
    obtain ⟨L,_,h⟩ := mem_iUnion₂.mp h
    obtain ⟨M,_,h⟩ := mem_iUnion₂.mp h
    exact J.edgeSegment_subset_carrier i h.1
  obtain ⟨R,hR,hmark⟩ := J.exists_refinement_vertices hcuts.toFinset
    (fun x hx => hsub (hcuts.mem_toFinset.mp hx))
  have edge (i : ZMod R.n) : f '' R.edgeSegment i = segment ℝ (f (R.vertex i)) (f (R.vertex (i+1))) := by
    let a := R.vertex i
    let b := R.vertex (i+1)
    have hab : a ≠ b := R.adjacent_ne i
    have hbase : segment ℝ a b ⊆ J.carrier := hR ▸ R.edgeSegment_subset_carrier i
    obtain ⟨A,_,hA⟩ := one_formula_on_edge (hc.mono hbase) F (fun x hx => hf x (hbase hx))
      (fun L hL M hM x hx hLM => by
        have hx' := openSegment_subset_segment ℝ a b hx
        obtain ⟨j,hj⟩ := mem_iUnion.mp (hbase hx')
        have heq : EqOn L M (J.edgeSegment j) := by
          by_contra hn
          have hxc : x ∈ cuts := mem_iUnion.mpr ⟨j,mem_iUnion₂.mpr ⟨L,hL,
            mem_iUnion₂.mpr ⟨M,hM,hj,hLM,hn⟩⟩⟩
          have he := ((hmark x (hcuts.mem_toFinset.mpr hxc)).mem_edgeSegment_iff i).mp hx'
          rcases he with h|h
          · change x = a at h
            exact hab ((left_mem_openSegment_iff (𝕜 := ℝ)).mp (h ▸ hx))
          · change x = b at h
            exact hab ((right_mem_openSegment_iff (𝕜 := ℝ)).mp (h ▸ hx))
        obtain ⟨y,hyne,hyj,hy⟩ := J.exists_second_basePoint_of_edge_inter_openSegment hab hbase hj hx
        exact extend_edge_equality hx' hy hyne.symm hLM (heq hyj))
    change f '' segment ℝ a b = segment ℝ (f a) (f b)
    rw [hA.image_eq,hA (left_mem_segment ℝ a b),hA (right_mem_segment ℝ a b)]
    simp only [← convexHull_pair,A.image_convexHull,Set.image_insert_eq,Set.image_singleton]
  have hiR : InjOn f R.carrier := hR ▸ hi
  exact ⟨R.mapEmbedding f hiR edge,(R.mapEmbedding_carrier f hiR edge).trans (congrArg (f '' ·) hR)⟩

end Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage
