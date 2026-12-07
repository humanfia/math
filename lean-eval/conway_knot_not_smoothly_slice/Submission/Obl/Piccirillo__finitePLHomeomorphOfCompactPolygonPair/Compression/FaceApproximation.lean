-- Adapted from this LOT tree, o014 (x0096, x0043), f1bea47, Submission/Obl/Piccirillo__vertexMovesOfTopEquivalence/FaceApproximation.lean.
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.GraphMesh
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.FaceInterpolation

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression

open Set Metric Geometry LeanEval.KnotTheory

/-- Extend a graph drawing to a piecewise affine map of the full carrier.
The graph values are exact. The extension on the faces stays uniformly close
to the reference map if the drawing does. -/
theorem approximate_faces_relative_graph {F : Finset (Set R3)} (hF : TriangleFamily F)
    {S : Set R3} (hin : S ⊆ faceUnion F) {h g : R3 → R3} (hc : Continuous h)
    (draw : SegmentDrawing g S) {r : ℝ} (hr : 0 < r) (near : ∀ x ∈ S, dist (g x) (h x) < r) :
    ∃ f : R3 → R3, EqOn f g S ∧ AffineOnPolytopes f (faceUnion F) ∧
      ∀ x ∈ faceUnion F, dist (f x) (h x) < 3*r := by
  classical
  obtain ⟨K,M,inc,fin,space,mark,_,_,small,aff⟩ := marked_face_mesh hF hin draw hc hr
  let v (x : R3) := if x ∈ S then g x else h x
  obtain ⟨f,fi⟩ := interpolate_complex K v
  have fg : EqOn f g S := by
    intro x hx
    obtain ⟨s,hs,hxs⟩ := M.mem_space_iff.mp (mark.symm ▸ hx)
    obtain ⟨A,fA,Av⟩ := fi s (inc hs)
    obtain ⟨B,gB⟩ := aff s hs
    have ab : EqOn A B (s : Set R3) := by
      intro y hy
      have ys : y ∈ S := mark ▸ M.subset_space hs hy
      exact (Av hy).trans ((ite_eq_left ys).trans (gB (subset_convexHull ℝ _ hy)))
    exact (fA hxs).trans ((AffineMap.eqOn_affineSpan ab (convexHull_subset_affineSpan _ hxs)).trans (gB hxs).symm)
  refine ⟨f,fg,space ▸ affineOnPolytopes_of_faces fin (fun s hs => (fi s hs).imp (fun _ p => p.1)),?_⟩
  intro x hx
  obtain ⟨s,hs,hxs⟩ := K.mem_space_iff.mp (space.symm ▸ hx)
  obtain ⟨z,hz⟩ := small s hs
  obtain ⟨A,fA,Av⟩ := fi s hs
  have vertex {y : R3} (hy : y ∈ s) : A y ∈ ball z (2*r) := by
    have hb := hz (subset_convexHull ℝ _ hy)
    rw [Av hy]
    change dist (v y) z < 2*r
    by_cases hys : y ∈ S
    · rw [show v y = g y from ite_eq_left hys]
      exact (dist_triangle (g y) (h y) z).trans_lt (by linarith [near y hys,mem_ball.mp hb])
    · rw [show v y = h y from ite_eq_right hys]
      linarith [mem_ball.mp hb]
  have hm : MapsTo A (convexHull ℝ (s : Set R3)) (ball z (2*r)) := by
    rw [mapsTo_iff_image_subset,A.image_convexHull]
    exact convexHull_min (image_subset_iff.mpr (fun _ hy => vertex hy)) (convex_ball ..)
  rw [fA hxs]
  exact (dist_triangle_right (A x) (h x) z).trans_lt (by linarith [mem_ball.mp (hm hxs),mem_ball.mp (hz hxs)])

/-- Approximate an ambient homeomorphism by a finite PL map on the swept
triangles relative to the polygonal markings, with the whole one-skeleton
embedded and with an arbitrarily small bound on the diameters of the fibers. -/
theorem approximate_faces_small_fibers {F : Finset (Set R3)} (hF : TriangleFamily F) {P R : PLKnot}
    (h : R3 ≃ₜ R3) (hin : P.image ∪ R.image ⊆ faceUnion F) (hpl : AffineOnPolytopes h (P.image ∪ R.image))
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ (K : SimplicialComplex ℝ R3) (f : R3 → R3), K.faces.Finite ∧ K.space = faceUnion F ∧
      P.image ∪ R.image ⊆ graphSkeleton K ∧ EqOn f h ((P.image ∪ R.image) ∪ K.vertices) ∧
      InjOn f (graphSkeleton K) ∧ SegmentDrawing f (graphSkeleton K) ∧ AffineOnPolytopes f (faceUnion F) ∧
      (∀ x ∈ faceUnion F, dist (f x) (h x) < ε) ∧
      ∀ x ∈ faceUnion F, ∀ y ∈ faceUnion F, f x = f y → dist x y < δ := by
  have hu := (hF.compact.image h.continuous).uniformContinuousOn_of_continuous h.symm.continuous.continuousOn
  obtain ⟨s,hs,hsep⟩ := Metric.uniformContinuousOn_iff.mp hu δ hδ
  let r := min ε s / 8
  have hr : 0 < r := div_pos (lt_min hε hs) (by norm_num)
  have he : 3*r < ε := by dsimp [r]; linarith [min_le_left ε s]
  have hss : 3*r+3*r < s := by dsimp [r]; linarith [min_le_right ε s]
  obtain ⟨K,M,g,_,fin,space,mark,sub,_,gh,gi,draw,near⟩ := approximate_marked_face_graph hF h hin hpl hr
  have subK : graphSkeleton K ⊆ faceUnion F := space ▸ graphSkeleton_subset_space K
  obtain ⟨f,fg,aff,close⟩ := approximate_faces_relative_graph hF subK h.continuous draw hr near
  have marks := mark ▸ sub
  have vin : K.vertices ⊆ graphSkeleton K := subset_union_left
  refine ⟨K,f,fin,space,marks,(fg.mono (union_subset marks vin)).trans gh,?_,draw.congr fg,aff,
    fun x hx => (close x hx).trans he,?_⟩
  · intro x hx y hy hf
    exact gi hx hy ((fg hx).symm.trans (hf.trans (fg hy)))
  · intro x hx y hy hxy
    have d : dist (h x) (h y) < s := by
      calc dist (h x) (h y) ≤ dist (f x) (h x) + dist (f x) (h y) := dist_triangle_left _ _ _
        _ < 3*r+3*r := add_lt_add (close x hx) (hxy.symm ▸ close y hy)
        _ < s := hss
    simpa only [h.symm_apply_apply] using hsep (h x) (mem_image_of_mem h hx) (h y) (mem_image_of_mem h hy) d

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression
