-- Adapted from o088, Piccirillo__plApproximationOnOpenSet/BandGraph.lean.
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.BandEdges
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.SegmentMovie

namespace Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Slab

open Set Geometry LeanEval.KnotTheory AffineMap
open Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Slicing
open Submission.Obl.Piccirillo__collarTriangulatedRegion
open scoped unitInterval

variable {B : Mesh} {l : R3 →ᵃ[ℝ] ℝ}

noncomputable def sectionLine (h : AvoidsVertices B l) (t : unitInterval)
    (e f : CutEdge B l 0) (u : ℝ) : R3 :=
  lineMap (position (transferEdge h 0 t e)) (position (transferEdge h 0 t f)) u

theorem section_height (h : AvoidsVertices B l) (t : unitInterval)
    (e f : CutEdge B l 0) (u : ℝ) : l (sectionLine h t e f u) = t := by
  simp only [sectionLine,apply_lineMap,position_height,lineMap_same_apply]

private theorem section_injective (h : AvoidsVertices B l) (t : unitInterval)
    {e f : CutEdge B l 0} (hef : (cutGraph B l 0).Adj e f) :
    Function.Injective (sectionLine h t e f) :=
  lineMap_injective ℝ ((position_injective (h.regular t)).ne ((transferEdge h 0 t).injective.ne hef.ne))

private theorem propagate_endpoint (h : AvoidsVertices B l) (t : unitInterval)
    {e f : CutEdge B l 0} (hef : (cutGraph B l 0).Adj e f)
    (u : unitInterval) {w : CutEdge B l t} (hw : w = transferEdge h 0 t e ∨ w = transferEdge h 0 t f)
    (hu : sectionLine h t e f u = position w) :
    (u = 0 ∨ u = 1) ∧ ∀ z : unitInterval, sectionLine h z e f u =
      position (transferEdge h 0 z ((transferEdge h 0 t).symm w)) := by
  rcases hw with rfl | rfl
  · have hu' : u = 0 := Subtype.ext (section_injective h t hef
      (hu.trans (lineMap_apply_zero _ _).symm))
    exact ⟨Or.inl hu',fun z => by simp [hu',sectionLine]⟩
  · have hu' : u = 1 := Subtype.ext (section_injective h t hef
      (hu.trans (lineMap_apply_one _ _).symm))
    exact ⟨Or.inr hu',fun z => by simp [hu',sectionLine]⟩

/-- Choose and orient the crossing triangle segments once for the entire
band. Every side of the crossing graph occurs, with its original vertex
trajectories marked. -/
theorem labelled_segment_graph (Q : R3 ≃ᵃ[ℝ] (ModelPlane × ℝ))
    (h : AvoidsVertices B (AffineMap.snd.comp Q.toAffineMap)) (hB : B.faces.Finite) :
    ∃ (n : ℕ) (m : Fin n → MovingSegment) (a b : Fin n → CutEdge B (AffineMap.snd.comp Q.toAffineMap) 0),
      EndpointsMatch m ∧ (∀ i, (cutGraph B (AffineMap.snd.comp Q.toAffineMap) 0).Adj (a i) (b i)) ∧
      (∀ d f, (cutGraph B (AffineMap.snd.comp Q.toAffineMap) 0).Adj d f →
        ∃ i, ({a i,b i} : Set _) = {d,f}) ∧
      ∀ i (t : unitInterval) (u : ℝ), (m i).point t u = (Q (sectionLine h t (a i) (b i) u)).1 := by
  classical
  let H : R3 →ᵃ[ℝ] ℝ := AffineMap.snd.comp Q.toAffineMap
  let E := CutEdge B H 0
  let G := cutGraph B H 0
  let L := {s : Set E // ∃ e f : E, G.Adj e f ∧ s = {e,f}}
  let _ : Finite E := finite_crossings hB
  let _ := Fintype.ofFinite L
  let N := Fintype.card L
  let enum : Fin N ≃ L := (Fintype.equivFin L).symm
  choose a b adj pair using (fun i : Fin N => (enum i).property)
  choose m hm using (fun i : Fin N => segment_of_crossing Q h (adj i))
  have point_eq (i : Fin N) (t : unitInterval) (u : ℝ) :
      (m i).point t u = (Q (sectionLine h t (a i) (b i) u)).1 := hm i t u
  refine ⟨N,m,a,b,?_,adj,?_,point_eq⟩
  · intro t i j u v he
    have hh : sectionLine h t (a i) (b i) u = sectionLine h t (a j) (b j) v := by
      apply Q.injective
      refine Prod.ext ((point_eq i t u).symm.trans (he.trans (point_eq j t v))) ?_
      exact (section_height h t _ _ u).trans (section_height h t _ _ v).symm
    by_cases hij : i = j
    · subst j
      exact Or.inl ⟨rfl,Subtype.ext (section_injective h t (adj i) hh)⟩
    let T := transferEdge h 0 t
    have hd : ({T (a i),T (b i)} : Set (CutEdge B H t)) ≠ {T (a j),T (b j)} := by
      intro hd
      apply hij
      apply enum.injective
      apply Subtype.ext
      rw [pair,pair]
      have heq := congrArg (Set.image T.symm) hd
      simpa only [image_pair,T.symm_apply_apply] using heq
    have hι := (transfer_adjacency h 0 t _ _).mpr (adj i)
    have hκ := (transfer_adjacency h 0 t _ _).mpr (adj j)
    have onSeg (k : Fin N) (u : unitInterval) : sectionLine h t (a k) (b k) u ∈
        segment ℝ (position (T (a k))) (position (T (b k))) := lineMap_mem_segment ℝ _ _ u.2
    obtain ⟨w,hwi,hwj,hw⟩ := segment_intersection (h.regular t) hι hκ hd
      (onSeg i u) (hh.symm ▸ onSeg j v)
    obtain ⟨hui,hi⟩ := propagate_endpoint h t (adj i) u hwi hw
    obtain ⟨hvj,hj⟩ := propagate_endpoint h t (adj j) v hwj (hh.symm.trans hw)
    exact Or.inr ⟨hui,hvj,fun z => (point_eq i z u).trans
      ((congrArg (fun x => (Q x).1) ((hi z).trans (hj z).symm)).trans (point_eq j z v).symm)⟩
  · intro d f had
    let lab : L := ⟨{d,f},d,f,had,rfl⟩
    exact ⟨enum.symm lab,(pair _).symm.trans (congrArg Subtype.val (enum.apply_symm_apply lab))⟩

/-- One moving graph simultaneously marks the full level section of every
individual triangular face. The ambient mesh can have any dimension. -/
theorem mesh_triangle_graph (Q : R3 ≃ᵃ[ℝ] (ModelPlane × ℝ))
    (h : AvoidsVertices B (AffineMap.snd.comp Q.toAffineMap)) (hB : B.faces.Finite) :
    ∃ (n : ℕ) (m : Fin n → MovingSegment) (patch : Fin n → Finset R3), EndpointsMatch m ∧
      (∀ i, patch i ∈ B.faces ∧ (patch i).card = 3) ∧
      ∀ s ∈ B.faces, s.card = 3 → ∀ (t : unitInterval) (v : ModelPlane),
        Q.symm (v,t.val) ∈ convexHull ℝ (s : Set R3) ↔
          ∃ (i : Fin n), patch i = s ∧ ∃ u : unitInterval, (m i).point t u = v := by
  classical
  let H : R3 →ᵃ[ℝ] ℝ := AffineMap.snd.comp Q.toAffineMap
  let G := cutGraph B H 0
  obtain ⟨N,m,a,b,hm,adj,full,point_eq⟩ := labelled_segment_graph Q h hB
  let patch (i : Fin N) := facet (a i) (b i)
  refine ⟨N,m,patch,hm,fun i => ⟨(facet_properties (adj i)).1,(facet_properties (adj i)).2.1⟩,fun s hs hcard t v => ?_⟩
  let x := Q.symm (v,t.val)
  let T := transferEdge h 0 t
  have hx : H x = t := congrArg Prod.snd (Q.apply_symm_apply (v,t.val))
  have hv : (Q x).1 = v := congrArg Prod.fst (Q.apply_symm_apply (v,t.val))
  change x ∈ convexHull ℝ (s : Set R3) ↔ _
  constructor
  · intro hp
    obtain ⟨d,f,had,hfacet,hseg⟩ := triangle_crossing_facet (h.regular t) hs hcard hp hx
    let d' := T.symm d
    let f' := T.symm f
    have ha : G.Adj d' f' := (transfer_adjacency h 0 t d' f').mp (by
      change (cutGraph B H t).Adj (T (T.symm d)) (T (T.symm f))
      simpa only [T.apply_symm_apply] using had)
    obtain ⟨i,hpairs⟩ := full d' f' ha
    have heq : ({T (a i),T (b i)} : Set (CutEdge B H t)) = {d,f} := by
      simpa only [image_pair,d',f',T.apply_symm_apply] using congrArg (Set.image T) hpairs
    have hpatch : patch i = s := by
      change facet (T (a i)) (T (b i)) = s
      rcases pair_eq_pair_iff.mp heq with ⟨he,hf⟩ | ⟨he,hf⟩
      · rwa [he,hf]
      · rw [he,hf,facet,Finset.union_comm]
        exact hfacet
    have hseg' : x ∈ segment ℝ (position (T (a i))) (position (T (b i))) := by
      rcases pair_eq_pair_iff.mp heq with ⟨he,hf⟩ | ⟨he,hf⟩
      · rwa [he,hf]
      · rwa [he,hf,segment_symm]
    rw [segment_eq_image_lineMap] at hseg'
    obtain ⟨u,hu,heu⟩ := hseg'
    exact ⟨i,hpatch,⟨u,hu⟩,(point_eq i t u).trans ((congrArg (fun y => (Q y).1) heu).trans hv)⟩
  · rintro ⟨i,hpatch,u,hi⟩
    have he : sectionLine h t (a i) (b i) u = x :=
      Q.injective (Prod.ext ((point_eq i t u).symm.trans (hi.trans hv.symm))
        ((section_height h t _ _ u).trans hx.symm))
    have hf := (facet_properties ((transfer_adjacency h 0 t _ _).mpr (adj i))).2.2
    have hpatch' : facet (T (a i)) (T (b i)) = s := hpatch
    rw [hpatch'] at hf
    exact (hf.symm.subset (he ▸ lineMap_mem_segment ℝ _ _ u.2)).1

/-- Every level section of a finite mesh in a vertex-free band is realized
by the same labelled graph of moving segments. -/
theorem surface_segment_graph (Q : R3 ≃ᵃ[ℝ] (ModelPlane × ℝ))
    (h : AvoidsVertices B (AffineMap.snd.comp Q.toAffineMap))
    (hT : SurfaceTriangles B) (hB : B.faces.Finite) :
    ∃ (n : ℕ) (m : Fin n → MovingSegment), EndpointsMatch m ∧
      ∀ (t : unitInterval) (v : ModelPlane), Q.symm (v,t.val) ∈ B.space ↔
        ∃ (i : Fin n) (u : unitInterval), (m i).point t u = v := by
  obtain ⟨n,m,patch,hm,hface,he⟩ := mesh_triangle_graph Q h hB
  refine ⟨n,m,hm,fun t v => ?_⟩
  constructor
  · intro hx
    obtain ⟨s,hs,hcard,hm'⟩ := hT.cover _ hx
    obtain ⟨i,_,u,hu⟩ := (he s hs hcard t v).mp hm'
    exact ⟨i,u,hu⟩
  · rintro ⟨i,u,hu⟩
    exact B.convexHull_subset_space (hface i).1 ((he _ (hface i).1 (hface i).2 t v).mpr ⟨i,rfl,u,hu⟩)

/-- Every level section of a finite mesh in a vertex-free band is realized
by the same labelled graph of moving segments. -/
theorem mesh_segment_graph {P : Set R3} (Q : R3 ≃ᵃ[ℝ] (ModelPlane × ℝ))
    (h : AvoidsVertices B (AffineMap.snd.comp Q.toAffineMap))
    (hr : closure (interior P) = P) (hB : B.faces.Finite) (hb : B.space = frontier P) :
    ∃ (n : ℕ) (m : Fin n → MovingSegment), EndpointsMatch m ∧
      ∀ (t : unitInterval) (v : ModelPlane), Q.symm (v,t.val) ∈ frontier P ↔
        ∃ (i : Fin n) (u : unitInterval), (m i).point t u = v := by
  simpa only [hb] using surface_segment_graph Q h (surfaceTriangles_of_frontier hr B hB hb) hB

end Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Slab
