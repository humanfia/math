-- Adapted from this LOT tree, o014 (x0096, x0043), f1bea47, Submission/Obl/Piccirillo__vertexMovesOfTopEquivalence/SurfaceTransport.lean.
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.DiskExchange
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.FaceCuts
import Submission.Obl.Piccirillo__displacePolygonByTriangleMoves

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression

open LeanEval.KnotTheory Set
open Submission.Lib.PolygonalMoves Submission.Lib.KnotMotion
open Submission.Obl.Piccirillo__mapTriangleMoveThroughFinitePL

private theorem join_side_images {f : R3 → R3} {a b p : R3}
    (hp : p ∈ openSegment ℝ a b) (hab : a ≠ b) (hi : InjOn f (side a b))
    (hl : PolyArc (f a) (f p) (f '' side a p)) (hr : PolyArc (f p) (f b) (f '' side p b)) :
    PolyArc (f a) (f b) (f '' side a b) := by
  have h := openSegment_subset_segment ℝ _ _ hp
  have heq := split_side h
  have l : side a p ⊆ side a b := heq ▸ subset_union_left
  have r : side p b ⊆ side a b := heq ▸ subset_union_right
  rw [← heq,image_union]
  apply hl.join hr
  rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,hyx⟩
  exact congrArg f (disjoint_subsegments hab h x hx (hi (r hy) (l hx) hyx ▸ hy))

/-- A piecewise affine injection defined on the marked carrier sends every
straight segment in that carrier to a polygonal arc in traversal order. -/
theorem polyArc_image_segment {f : R3 → R3} {K : Set R3} (hi : InjOn f K)
    (h : AffineOnPolytopes f K) {a b : R3} (hk : side a b ⊆ K) (hab : a ≠ b) :
    PolyArc (f a) (f b) (f '' side a b) := by
  let C (S : Set R3) := ∀ x ∈ S, ∀ y ∈ S, x ≠ y → PolyArc (f x) (f y) (f '' side x y)
  have leaf (i j k : R3) (hD : disk i j k ⊆ K) (hA : ∃ A : R3 →ᵃ[ℝ] R3, EqOn f A (disk i j k)) :
      C {i,j,k} := by
    obtain ⟨A,ha⟩ := hA
    intro x hx y hy hn
    have hx' := subset_convexHull ℝ _ hx
    have hy' := subset_convexHull ℝ _ hy
    have hs : side x y ⊆ disk i j k := (convex_convexHull ℝ _).segment_subset hx' hy'
    rw [image_congr (ha.mono hs),side,image_segment,← ha hx',← ha hy']
    exact .edge fun e => hn (hi (hD hx') (hD hy') e)
  have cut (i j k p : R3) (hD : disk i j k ⊆ K) (hp : p ∈ openSegment ℝ i j)
      (left : C {i,p,k}) (right : C {p,j,k}) : C {i,j,k} := by
    have ab (hn : i ≠ j) : PolyArc (f i) (f j) (f '' side i j) := by
      have ap : i ≠ p := by
        rintro rfl
        exact hn ((left_mem_openSegment_iff (𝕜 := ℝ)).mp hp)
      have pb : p ≠ j := by
        rintro rfl
        exact hn ((right_mem_openSegment_iff (𝕜 := ℝ)).mp hp)
      exact join_side_images hp hn (hi.mono ((disk_sides i j k).1.trans hD))
        (left i (by simp) p (by simp) ap) (right p (by simp) j (by simp) pb)
    have ba (hn : j ≠ i) : PolyArc (f j) (f i) (f '' side j i) := by
      rw [show side j i = side i j from segment_symm ..]
      exact (ab hn.symm).symm
    rintro x (rfl|rfl|rfl) y (rfl|rfl|rfl) hn
    all_goals first
      | exact (hn rfl).elim
      | exact ab hn
      | exact ba hn
      | solve | apply left _ _ _ _ hn <;> simp
      | solve | apply right _ _ _ _ hn <;> simp
  have hs : disk a b b ⊆ K := by simpa [disk,side,convexHull_pair] using hk
  exact polytope_triangle_induction h C leaf cut hs a (by simp) b (by simp) hab

theorem polyArc_image_on {f : R3 → R3} {K : Set R3} (hi : InjOn f K)
    (h : AffineOnPolytopes f K) {a b C} (hC : PolyArc a b C) (hCK : C ⊆ K) :
    PolyArc (f a) (f b) (f '' C) := by
  obtain ⟨E,hE,hn,cover⟩ := polyArc_segment_cover hC
  apply cover f (hi.mono hCK)
  intro e he
  apply polyArc_image_segment hi h _ (hn e he)
  intro x hx
  exact hCK (hE ▸ mem_iUnion₂.mpr ⟨e,he,hx⟩)

theorem diskExchange_of_polytopes {f : R3 → R3} {K : Set R3} (hi : InjOn f K)
    (h : AffineOnPolytopes f K) {a b c : R3} (hD : disk a b c ⊆ K)
    (hind : Independent a b c) : DiskExchange f K a b c := by
  have leaf (u v w : R3) (hd : disk u v w ⊆ K) (hA : ∃ A : R3 →ᵃ[ℝ] R3, EqOn f A (disk u v w)) :
      FaceExchange f K {u,v,w} := by
    intro x y z he hil C hCK hpoly hAtt
    have heq : disk x y z = disk u v w := congrArg (convexHull ℝ) he
    have hsub : disk x y z ⊆ K := heq ▸ hd
    exact .rel _ _ (map_of_affine_triangle hil hAtt (hi.mono (union_subset hsub hCK))
      (polyArc_image_on hi h hpoly hCK) (heq ▸ hA))
  exact polytope_triangle_induction h (FaceExchange f K) leaf
    (fun u v w p hd hp left right => FaceExchange.cut hp hd left right) hD a b c rfl hind

private theorem support_of_move {S T : Set R3} (h : TriangleMove S T) :
    ∃ F : Finset (Set R3), TriangleFamily F ∧
      ∀ f : R3 → R3, InjOn f (faceUnion F) → AffineOnPolytopes f (faceUnion F) →
        Relation.EqvGen TriangleMove (f '' S) (f '' T) := by
  classical
  rcases move_data h with rfl | ⟨a,b,c,C,hind,hC,hclear,rfl,rfl⟩
  · exact ⟨∅,by simp [TriangleFamily],fun _ _ _ => .refl _⟩
  obtain ⟨E,hE,_,_⟩ := polyArc_segment_cover hC
  let F := insert (disk a b c) (E.image fun e => side e.1 e.2)
  have hd : disk a b c ∈ F := Finset.mem_insert_self ..
  refine ⟨F,?_,fun f hi h => diskExchange_of_polytopes hi h (subset_faceUnion hd) hind C ?_ hC hclear⟩
  · intro D hD
    rcases Finset.mem_insert.mp hD with rfl | hD
    · exact ⟨a,b,c,rfl⟩
    · obtain ⟨e,_,rfl⟩ := Finset.mem_image.mp hD
      exact ⟨e.1,e.2,e.2,by simp [disk,side,convexHull_pair]⟩
  · rw [hE]
    exact iUnion₂_subset fun e he => subset_faceUnion (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ he))

/-- The finite two-dimensional support of a chain is chosen before the map
or its subdivision. Every piecewise affine embedding of that support
transports the chain. -/
theorem triangleChain_surface_transport {S T : Set R3} (hST : Relation.EqvGen TriangleMove S T) :
    ∃ F : Finset (Set R3), TriangleFamily F ∧
      ∀ f : R3 → R3, InjOn f (faceUnion F) → AffineOnPolytopes f (faceUnion F) →
        Relation.EqvGen TriangleMove (f '' S) (f '' T) := by
  classical
  induction hST with
  | rel _ _ h => exact support_of_move h
  | refl _ => exact ⟨∅,by simp [TriangleFamily],fun _ _ _ => .refl _⟩
  | symm _ _ _ ih =>
    obtain ⟨F,hF,h⟩ := ih
    exact ⟨F,hF,fun f hi hf => .symm _ _ (h f hi hf)⟩
  | trans _ _ _ _ _ ih₁ ih₂ =>
    obtain ⟨F,hF,h₁⟩ := ih₁
    obtain ⟨G,hG,h₂⟩ := ih₂
    have l := faceUnion_mono (Finset.subset_union_left (s₁ := F) (s₂ := G))
    have r := faceUnion_mono (Finset.subset_union_right (s₁ := F) (s₂ := G))
    exact ⟨F ∪ G,hF.union hG,fun f hi hf =>
      .trans _ _ _ (h₁ f (hi.mono l) (hf.mono l)) (h₂ f (hi.mono r) (hf.mono r))⟩

/-- To recognize a marked polygon after displacement, only an embedded
piecewise affine realization of a finite union of triangles is necessary. -/
theorem displacement_faces (P : PLKnot) (hP : P.IsSimple) (K : Set R3) (hK : IsCompact K) :
    ∃ (v : R3) (F : Finset (Set R3)), Disjoint ((fun x : R3 => x+v) '' P.image) K ∧
      TriangleFamily F ∧ ∀ (Q : PLKnot), Q.IsSimple → ∀ f : R3 → R3,
        InjOn f (faceUnion F) → AffineOnPolytopes f (faceUnion F) → f '' P.image = Q.image →
        f '' ((fun x : R3 => x+v) '' P.image) = (fun x : R3 => x+v) '' P.image →
        Relation.EqvGen VertexStep P Q := by
  obtain ⟨v,hv,hmove⟩ := Piccirillo.displacePolygonByTriangleMoves P K hP hK
  obtain ⟨F,hF,transport⟩ := triangleChain_surface_transport hmove
  refine ⟨v,F,hv,hF,fun Q hQ f hi hf hQ' hfix => ?_⟩
  have hmap := transport f hi hf
  rw [hQ',hfix] at hmap
  exact vertexMoves_of_triangleMoves hP hQ (.trans _ _ _ hmove (.symm _ _ hmap))

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression
