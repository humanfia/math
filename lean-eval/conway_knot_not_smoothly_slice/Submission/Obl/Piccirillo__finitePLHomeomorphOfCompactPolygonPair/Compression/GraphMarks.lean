-- Adapted from this LOT tree, o014 (x0096, x0043), f1bea47, Submission/Obl/Piccirillo__vertexMovesOfTopEquivalence/GraphMarks.lean.
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.GraphAssembly

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression

open Set LeanEval.KnotTheory AffineMap
open Submission.Lib.PolyhedralRegions
open Submission.Obl.Piccirillo__mapTriangleMoveThroughFinitePL

private theorem segment_of_compact_convex {S : Set R3} (hc : IsCompact S) (hv : Convex ℝ S)
    (hne : S.Nonempty) {a b : R3} (hs : S ⊆ side a b) :
    ∃ p q : R3, S = side p q := by
  let L : ℝ →ᵃ[ℝ] R3 := lineMap a b
  let I := Icc (0:ℝ) 1 ∩ L ⁻¹' S
  have hi : IsCompact I := isCompact_Icc.inter_right (hc.isClosed.preimage L.continuous_of_finiteDimensional)
  have im : L '' I = S := by
    rw [image_inter_preimage,show L '' Icc 0 1 = side a b from (segment_eq_image_lineMap _ _ _).symm,
      inter_eq_right.mpr hs]
  have hn : I.Nonempty := by
    obtain ⟨y,hy⟩ := hne
    obtain ⟨x,hx,_⟩ := (show y ∈ L '' I from im.symm ▸ hy)
    exact ⟨x,hx⟩
  obtain ⟨l,lI,hl⟩ := hi.exists_isLeast hn
  obtain ⟨r,rI,hr⟩ := hi.exists_isGreatest hn
  have hcv : Convex ℝ I := (convex_Icc ..).inter (hv.affine_preimage L)
  have eq : I = segment ℝ l r := by
    apply Subset.antisymm _ (hcv.segment_subset lI rI)
    rw [segment_eq_Icc (hl rI)]
    exact fun x hx => ⟨hl hx,hr hx⟩
  exact ⟨L l,L r,by rw [← im,eq,image_segment]⟩

/-- A map piecewise affine on a finite union of straight segments admits a
finite cover of that union by segments carrying a single formula each. -/
theorem segmentDrawing_of_polytope_formulas {f : R3 → R3} {S : Set R3}
    (pieces : SegmentDrawing id S) (hf : AffineOnPolytopes f S) : SegmentDrawing f S := by
  classical
  obtain ⟨E,hE,_⟩ := pieces
  obtain ⟨P,hP,form⟩ := hf
  let D (t : E × P) := side t.1.val.1 t.1.val.2 ∩ convexHull ℝ (t.2.val : Set R3)
  let J := {t : E × P // (D t).Nonempty}
  have part (j : J) : ∃ p q, D j.val = side p q := by
    rcases j with ⟨⟨e,v⟩,h⟩
    have compactSide : IsCompact (side e.val.1 e.val.2) := by
      rw [side,segment_eq_image_lineMap]
      exact isCompact_Icc.image (lineMap (k := ℝ) e.val.1 e.val.2).continuous_of_finiteDimensional
    exact segment_of_compact_convex (compactSide.inter_right
      (v.val.finite_toSet.isCompact_convexHull ℝ).isClosed)
      ((convex_segment ..).inter (convex_convexHull ..)) h inter_subset_left
  choose p q eq using part
  let pair (j : J) := (p j,q j)
  have left (e : E) : side e.val.1 e.val.2 ⊆ S := hE ▸ subset_iUnion₂_of_subset e.val e.property Subset.rfl
  refine ⟨Finset.univ.image pair,?_,?_⟩
  · ext x
    constructor
    · intro hx
      obtain ⟨e,he,hxE⟩ := mem_iUnion₂.mp (hE ▸ hx)
      obtain ⟨v,hv,hxP⟩ := mem_iUnion₂.mp (hP hx)
      let j : J := ⟨(⟨e,he⟩,⟨v,hv⟩),x,hxE,hxP⟩
      exact mem_iUnion₂.mpr ⟨pair j,Finset.mem_image_of_mem pair (Finset.mem_univ _),
        eq j ▸ (show x ∈ D j.val from ⟨hxE,hxP⟩)⟩
    · intro hx
      obtain ⟨v,hv,hx⟩ := mem_iUnion₂.mp hx
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hv
      exact left j.val.1 (show x ∈ D j.val from (eq j).symm ▸ hx).1
  · intro e he
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp he
    obtain ⟨A,hA⟩ := form j.val.2.val j.val.2.property
    refine ⟨A,hA.mono ?_⟩
    have sub : D j.val ⊆ S ∩ convexHull ℝ (j.val.2.val : Set R3) :=
      inter_subset_inter_left _ (left j.val.1)
    exact eq j ▸ sub

private theorem walk_drawing (l : List R3) (b : R3) : SegmentDrawing id (trace l b) := by
  induction l with
  | nil =>
    delta trace
    simpa [walk] using segmentDrawing_of_finite (id : R3 → R3) (finite_singleton b)
  | cons a l ih =>
    rw [show a::l = [a] ++ l from rfl,trace_append,trace_single]
    exact (SegmentDrawing.single (AffineMap.id ℝ R3) (fun _ _ => rfl)).union ih

theorem polygon_segmentDrawing (P : PLKnot) : SegmentDrawing id P.image :=
  image_eq_trace P ▸ walk_drawing P.vertices (P.vertices.headD 0)

theorem segmentUnion_cutPlanes (E : Finset (R3 × R3)) : HasCutPlanes (segmentUnion E) := by
  classical
  unfold segmentUnion
  rw [← iUnion_subtype (· ∈ E) (fun e => side e.val.1 e.val.2)]
  apply HasCutPlanes.iUnion
  intro e
  simpa only [Finset.coe_insert,Finset.coe_singleton,convexHull_pair] using
    cuts_convexHull ({e.val.1,e.val.2} : Finset R3)

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression
