-- Adapted from this LOT tree, o156/dad7e10, Submission/Obl/Piccirillo__plDiskSpanningTetrahedronMeridian/MarkedTower/CrossingDiagram.lean.
-- Adapted from o150/x0392 at 715ed45, CrossingDiagram.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.SegmentStrata

open Set Function Geometry LeanEval.KnotTheory

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.DoublePoints

/-- A pair of source triangles having a genuine coincidence in the projected space. -/
structure CrossingPair (K : SimplicialComplex ℝ R3) {Y : Type*} (f : R3 → Y) where
  s : Finset R3
  t : Finset R3
  hs : s ∈ K.faces
  ht : t ∈ K.faces
  sc : s.card = 3
  tc : t.card = 3
  hit : (orderedFacePoints f s t).Nonempty

theorem CrossingPair.eq_of_faces {K : SimplicialComplex ℝ R3} {Y : Type*} {f : R3 → Y}
    {e k : CrossingPair K f} (s : e.s = k.s) (t : e.t = k.t) : e = k := by
  cases e; cases k; congr

theorem CrossingPair.finite (K : SimplicialComplex ℝ R3) {Y : Type*} (f : R3 → Y) (fin : K.faces.Finite) :
    Finite (CrossingPair K f) := by
  let := fin.to_subtype
  let data (e : CrossingPair K f) : K.faces × K.faces := (⟨e.s,e.hs⟩,⟨e.t,e.ht⟩)
  exact Finite.of_injective data (fun e k eq => CrossingPair.eq_of_faces (congrArg (fun z : K.faces × K.faces => z.1.val) eq)
    (congrArg (fun z : K.faces × K.faces => z.2.val) eq))

/-- The finite-affine ordered diagram, with both endpoint labels and the exact two
source parameters along every segment. -/
structure CrossingDiagram (K : SimplicialComplex ℝ R3) {Y : Type*} (f : R3 → Y) where
  a : CrossingPair K f → R3 × R3
  b : CrossingPair K f → R3 × R3
  dis : ∀ i : CrossingPair K f, Disjoint i.s i.t
  ne₁ : ∀ i : CrossingPair K f, (a i).1 ≠ (b i).1
  ne₂ : ∀ i : CrossingPair K f, (a i).2 ≠ (b i).2
  points : ∀ i : CrossingPair K f, orderedFacePoints f i.s i.t = segment ℝ (a i) (b i)
  first : ∀ i : CrossingPair K f, ∃! j, omittedSourceVertex i.s i.t (a i) j
  last : ∀ i : CrossingPair K f, ∃! j, omittedSourceVertex i.s i.t (b i) j
  inner : ∀ (i : CrossingPair K f) z, z ∈ openSegment ℝ (a i) (b i) → ∀ j, ¬omittedSourceVertex i.s i.t z j

namespace CrossingDiagram

variable {K : SimplicialComplex ℝ R3} {Y : Type*} {f : R3 → Y}

/-- Physical affine general position on the active faces produces the marked diagram. -/
theorem of_general_position [TopologicalSpace Y] [T2Space Y] {q : Y → R3} (hq : IsLocallyInjective q)
    (cf : ContinuousOn f K.space) (loc : IsLocallyInjective (K.space.domRestrict f))
    (aff : ∀ s ∈ K.faces, ∃ A : R3 →ᵃ[ℝ] R3, EqOn (q ∘ f) A (sourceHull s))
    (general : ∀ i : CrossingPair K f, Disjoint i.s i.t ∧ ∀ u : Finset R3, u ⊆ i.s ∪ i.t →
      u.card ≤ 4 → AffineIndependent ℝ (fun v : u => q (f v))) : Nonempty (CrossingDiagram K f) := by
  classical
  choose L eqL using aff
  choose a b n₁ n₂ shape first last inner using fun i : CrossingPair K f =>
    ordered_crossing_segment hq cf loc i.hs i.ht (general i).1 i.sc i.tc (general i).2
      (L i.s i.hs) (L i.t i.ht) (eqL i.s i.hs) (eqL i.t i.ht) i.hit
  exact ⟨⟨a,b,fun i => (general i).1,n₁,n₂,shape,first,last,inner⟩⟩

variable (M : CrossingDiagram K f)

theorem exclusive_interior {e k : CrossingPair K f} {z : R3 × R3}
    (he : z ∈ openSegment ℝ (M.a e) (M.b e)) (hk : z ∈ orderedFacePoints f k.s k.t) : e = k := by
  have hz : z ∈ orderedFacePoints f e.s e.t := M.points e ▸ openSegment_subset_segment ℝ _ _ he
  obtain ⟨left,right⟩ := faces_inside_crossing e.hs e.ht hz (M.inner e z he)
  have ls := (carrierFace_spec K (K.convexHull_subset_space k.hs hk.1)).2.2 _ k.hs hk.1
  have rt := (carrierFace_spec K (K.convexHull_subset_space k.ht hk.2.1)).2.2 _ k.ht hk.2.1
  rw [left] at ls
  rw [right] at rt
  exact CrossingPair.eq_of_faces (Finset.eq_of_subset_of_card_le ls (e.sc ▸ k.sc.le))
    (Finset.eq_of_subset_of_card_le rt (e.tc ▸ k.tc.le))

/-- Distinct ordered segments meet only at a shared endpoint. -/
theorem meets_at_ends {e k : CrossingPair K f} (ne : e ≠ k) {z : R3 × R3}
    (he : z ∈ segment ℝ (M.a e) (M.b e)) (hk : z ∈ segment ℝ (M.a k) (M.b k)) :
    (z = M.a e ∨ z = M.b e) ∧ (z = M.a k ∨ z = M.b k) := by
  have bound {u v : CrossingPair K f} (uv : u ≠ v) (hu : z ∈ segment ℝ (M.a u) (M.b u))
      (hv : z ∈ segment ℝ (M.a v) (M.b v)) : z = M.a u ∨ z = M.b u := by
    by_contra! h
    exact uv (M.exclusive_interior (mem_openSegment_of_ne_left_right h.1.symm h.2.symm hu) (M.points v ▸ hv))
  exact ⟨bound ne he hk,bound ne.symm hk he⟩

/-- Distinct pairs cannot give two different edges with the same unordered endpoints. -/
theorem injective_ends : Injective (fun e : CrossingPair K f => ({M.a e,M.b e} : Set (R3 × R3))) := by
  intro e k eq
  have mid : midpoint ℝ (M.a e) (M.b e) ∈ openSegment ℝ (M.a e) (M.b e) := midpoint_mem_openSegment ..
  have both := openSegment_subset_segment ℝ (M.a e) (M.b e) mid
  apply M.exclusive_interior mid
  rw [M.points k]
  rcases Set.pair_eq_pair_iff.mp eq with h | h
  · rwa [← h.1,← h.2]
  · rwa [← h.1,← h.2,segment_symm]

/-- The ordered segments account for every nondiagonal coincidence when triangles cover
the source. -/
theorem covers (cover : ∀ x ∈ K.space, ∃ s ∈ K.faces, s.card = 3 ∧ x ∈ sourceHull s) (z : R3 × R3) :
    (z.1 ∈ K.space ∧ z.2 ∈ K.space ∧ z.1 ≠ z.2 ∧ f z.1 = f z.2) ↔
      ∃ i : CrossingPair K f, z ∈ segment ℝ (M.a i) (M.b i) := by
  constructor
  · rintro ⟨hx,hy,ne,eq⟩
    obtain ⟨s,hs,sc,xs⟩ := cover _ hx
    obtain ⟨t,ht,tc,yt⟩ := cover _ hy
    have h : z ∈ orderedFacePoints f s t := ⟨xs,yt,ne,eq⟩
    let i : CrossingPair K f := ⟨s,t,hs,ht,sc,tc,z,h⟩
    exact ⟨i,M.points i ▸ h⟩
  · rintro ⟨i,hi⟩
    have h : z ∈ orderedFacePoints f i.s i.t := M.points i ▸ hi
    exact ⟨K.convexHull_subset_space i.hs h.1,K.convexHull_subset_space i.ht h.2.1,h.2.2⟩

end CrossingDiagram
end Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.DoublePoints
