-- Adapted from this LOT tree, o022/x0272 at 891cb6e, Submission/Lib/TriangulatedSurfaceSpheres/TriangulatedSphere.lean.
-- Adapted from: here:o022
import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.SphereLibrary.TriangulatedSurfaceSpheres.PlaneFacts
import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.SphereLibrary.TriangulatedSurfaceSpheres.TriangulatedFaceTree
import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.SphereLibrary.TriangulatedSurfaceSpheres.CyclicVertexRegions

open Submission.Lib.LiftedPolyhedra Submission.Lib.LiftedPolyhedra.MarkedWeights

open Set Function Topology LeanEval.Topology.ClassificationOfSurfaces Moise

open Submission.Lib
namespace Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.SphereLibrary.TriangulatedSurfaceSpheres

open MarkedWeights DiskRegions SurfaceCochains

variable {X : Type} [TopologicalSpace X] (T : GeometricTriangulation X)

private noncomputable def intrinsic : IntrinsicTwoComplex := ⟨T.Vertex,T.faces,T.faces_card⟩

private def asVertex (v : ↥(used T)) : (intrinsic T).UsedVertex :=
  ⟨v.val,Finset.mem_biUnion.mp v.property⟩

private noncomputable def barycentricRealization : body T.faces ≃ₜ (intrinsic T).realization :=
  Homeomorph.setCongr (geometric_body T.faces).symm

private theorem vertex_region_iff (P : Finset (Finset T.Vertex)) (v : ↥(used T)) (x : body T.faces) :
    x.val ∈ MarkedWeights.vertexPiece T.faces P v.val ↔
      barycentricRealization T x ∈ CyclicVertexRegions.vertexPiece (intrinsic T) (P : Set (Finset T.Vertex)) (asVertex T v) := by
  let K := intrinsic T
  let u := asVertex T v
  let z := barycentricRealization T x
  rw [vertexPiece_sorted T.faces P T.faces_card]
  constructor
  · rintro ⟨b,c,vb,vc,bc,_,xc,cb,bv,high⟩
    apply (CyclicVertexRegions.piece_on_flag K (P : Set (Finset T.Vertex)) u vb vc bc (x := z) xc.2 cb).mpr
    refine ⟨bv,?_⟩
    split <;> split at high <;> first | exact high | contradiction
  · intro h
    have pos := CyclicVertexRegions.piece_coordinate_pos K (P : Set (Finset T.Vertex)) u h
    obtain ⟨s,hs,xs⟩ := mem_iUnion₂.mp x.property
    have hv : v.val ∈ s := by_contra (fun hn => pos.ne' (xs.2 v.val hn))
    have mx (j : T.Vertex) (_ : j ∈ s) : x.val j ≤ x.val v.val := by
      by_cases eq : j = v.val
      · rw [eq]
      · exact (CyclicVertexRegions.le_otherMaximum K u z eq).trans h.1
    obtain ⟨b,c,vb,vc,bc,rfl,cb,bv⟩ := order_with_vertex (T.faces_card _ hs) hv x.val mx
    refine ⟨b,c,vb,vc,bc,hs,xs,cb,bv,?_⟩
    have high := ((CyclicVertexRegions.piece_on_flag K (P : Set (Finset T.Vertex)) u vb vc bc (x := z) xs.2 cb).mp h).2
    split <;> split at high <;> first | exact high | contradiction

private theorem primal_pair_iff (e : T.Edge) (v w : ↥(used T)) :
    primalEnds T e = {v,w} ↔ e.val = {v.val,w.val} := by
  classical
  have image : (primalEnds T e).image Subtype.val = e.val := by
    rw [T.edge_eq_pair e]
    simp [primalEnds,usedEnd]
  have pair : ({v,w} : Finset ↥(used T)).image Subtype.val = {v.val,w.val} := by simp
  rw [← image,← pair]
  exact (Finset.image_injective Subtype.val_injective).eq_iff.symm

private theorem disk_from_param {D Y : Type} [TopologicalSpace D] [CompactSpace D]
    [TopologicalSpace Y] [T2Space Y] {A : Set Y} (f : C(D,Y)) (jf : Injective f) (r : range f = A) :
    Nonempty (D ≃ₜ A) :=
  ⟨(f.continuous.isClosedEmbedding jf).isEmbedding.toHomeomorph.trans (Homeomorph.setCongr r)⟩

/-- The half-height region nearest the original vertices is a disk when the
marked primal edges form a spanning tree. -/
theorem lowerRegion_disk [PlaneFacts] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
    (two : ∀ e ∈ T.edges, (T.faces.filter (fun t => e ⊆ t)).card = 2)
    (strong : TriangleFamily.IsStrongVertexStarConnected T.faces)
    (P : Finset T.Edge) (tree : GrowingTree (primalEnds T) Finset.univ P) :
    IsDiskRegion (lowerRegion T.faces (markedPairs T P)) := by
  classical
  let K := intrinsic T
  let M := markedPairs T P
  let D (v : ↥(used T)) := CyclicVertexRegions.vertexPiece K (M : Set (Finset T.Vertex)) (asVertex T v)
  have twoK : CyclicVertexRegions.TwoFacesPerEdge K := fun e => dual_edge_card T two e
  let e : K.realization ≃ₜ X := T.homeo
  let := e.symm.chartedSpace (H := EuclideanSpace ℝ (Fin 2))
  have disk (v : ↥(used T)) : IsDiskRegion (D v) := by
    obtain ⟨f,jf,r⟩ := CyclicVertexRegions.vertexPiece_disk K (M : Set (Finset T.Vertex)) (asVertex T v) twoK strong
    exact disk_from_param f jf r
  have meet (v w : ↥(used T)) (ne : v ≠ w) (hit : (D v ∩ D w).Nonempty) :
      ∃ e ∈ P, primalEnds T e = {v,w} := by
    have diff : asVertex T v ≠ asVertex T w := fun h => ne (Subtype.ext (congrArg (fun j : K.UsedVertex => j.val) h))
    obtain ⟨ce,pm⟩ := CyclicVertexRegions.edge_of_vertex_inter K (M : Set (Finset T.Vertex)) diff hit
    let edge : T.Edge := ⟨{v.val,w.val},ce⟩
    exact ⟨edge,(markedPairs_iff T P edge).mp pm,(primal_pair_iff T edge v w).mpr rfl⟩
  have arcs (e : T.Edge) (he : e ∈ P) (v w : ↥(used T)) (ne : v ≠ w) (pair : primalEnds T e = {v,w}) :
      Nonempty (unitInterval ≃ₜ ↑(D v ∩ D w)) := by
    have diff : asVertex T v ≠ asVertex T w := fun h => ne (Subtype.ext (congrArg (fun j : K.UsedVertex => j.val) h))
    have eq := (primal_pair_iff T e v w).mp pair
    obtain ⟨γ,j,r⟩ := CyclicVertexRegions.vertex_inter_arc K (M : Set (Finset T.Vertex)) twoK diff (eq ▸ e.property) (eq ▸ (markedPairs_iff T P e).mpr he)
    exact disk_from_param γ j r
  obtain ⟨d⟩ := union_along_tree D tree (fun v _ => disk v) (fun v _ w _ => meet v w) arcs
  let b := barycentricRealization T
  let h := b.subtype (p := (· ∈ lowerRegion T.faces M)) (q := (· ∈ ⋃ v ∈ (Finset.univ : Finset ↥(used T)), D v)) (by
    intro x
    rw [lower_by_vertices _ _ T.faces_card]
    constructor
    · intro hx
      obtain ⟨v,hv,xv⟩ := mem_iUnion₂.mp hx
      let v' : ↥(used T) := ⟨v,hv⟩
      exact mem_iUnion₂.mpr ⟨v',Finset.mem_univ _,(vertex_region_iff T M v' x).mp xv⟩
    · intro hx
      obtain ⟨v,_,xv⟩ := mem_iUnion₂.mp hx
      exact mem_iUnion₂.mpr ⟨v.val,v.property,(vertex_region_iff T M v x).mpr xv⟩)
  exact ⟨d.trans h.symm⟩

include T in
/-- A connected triangulated closed surface on which every two-sheeted cover
has a section is homeomorphic to the standard two-sphere. -/
theorem sphere_of_triangulated_sections [PlaneFacts] [ConnectedSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
    (split : DoubleCoverSections X) : Nonempty (X ≃ₜ ModelSphere) := by
  obtain ⟨P,primal,dual⟩ := trees_of_double_cover_sections T split
  obtain ⟨_,strong,two⟩ := closed_surface_incidence T
  let e := surface_realization T
  let := e.symm.chartedSpace (H := EuclideanSpace ℝ (Fin 2))
  obtain ⟨b⟩ := sphere_of_two_disks (upperRegion_disk T two P dual) (lowerRegion_disk T two strong P primal)
    (regions_cover _ _) (regions_overlap_interior _ _ T.faces_card)
  exact ⟨e.symm.trans b⟩

end Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.SphereLibrary.TriangulatedSurfaceSpheres
