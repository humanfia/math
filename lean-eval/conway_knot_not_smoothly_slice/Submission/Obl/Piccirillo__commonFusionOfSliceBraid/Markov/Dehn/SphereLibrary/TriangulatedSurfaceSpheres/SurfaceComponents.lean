-- Adapted from this LOT tree, o022/x0272 at 891cb6e, Submission/Lib/TriangulatedSurfaceSpheres/SurfaceComponents.lean.
-- Adapted from: here:o022
import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.SphereLibrary.TriangulatedSurfaceSpheres.PlaneFacts
import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.SphereLibrary.TriangulatedSurfaceSpheres.SurfaceStars

open Submission.Lib.LiftedPolyhedra Submission.Lib.LiftedPolyhedra.MarkedWeights

open Set Function Topology LeanEval.Topology.ClassificationOfSurfaces

open Submission.Lib
namespace Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.SphereLibrary.TriangulatedSurfaceSpheres

open MarkedWeights

variable {X : Type} [TopologicalSpace X] (T : GeometricTriangulation X)

/-- The abstract face realization uses the same standard barycentric coordinates. -/
theorem geometric_body {V : Type} [Fintype V] (C : Finset (Finset V)) :
    GeometricRealization V C = body C := GeometricRealization.eq_biUnion_geometricFace

noncomputable def surface_realization : body T.faces ≃ₜ X :=
  (Homeomorph.setCongr (geometric_body T.faces).symm).trans T.homeo

include T in
/-- Each connected component of a finite triangulation inherits a finite
triangulation on the same vertices, obtained by selecting its closed triangles. -/
theorem triangulation_of_component (x : X) : Nonempty (GeometricTriangulation (connectedComponent x)) := by
  classical
  let e := surface_realization T
  let D (t : Finset T.Vertex) : Set (body T.faces) := Subtype.val ⁻¹' face t
  have pre (t : Finset T.Vertex) (ht : t ∈ T.faces) : IsPreconnected (e '' D t) := by
    apply IsPreconnected.image _ e e.continuous.continuousOn
    apply IsInducing.subtypeVal.isPreconnected_image.mp
    have eq : Subtype.val '' D t = face t := by
      ext w
      constructor
      · rintro ⟨v,hv,rfl⟩
        exact hv
      · intro hw
        exact ⟨⟨w,mem_iUnion₂.mpr ⟨t,ht,hw⟩⟩,hw,rfl⟩
    rw [eq]
    exact (convex_face t).isPreconnected
  let F := T.faces.filter (fun t => e '' D t ⊆ connectedComponent x)
  have sub : body F ⊆ body T.faces := by
    intro w hw
    obtain ⟨t,ht,wt⟩ := mem_iUnion₂.mp hw
    exact mem_iUnion₂.mpr ⟨t,(Finset.mem_filter.mp ht).1,wt⟩
  have law (w : body T.faces) : w.val ∈ body F ↔ e w ∈ connectedComponent x := by
    constructor
    · intro h
      obtain ⟨t,ht,wt⟩ := mem_iUnion₂.mp h
      exact (Finset.mem_filter.mp ht).2 (mem_image_of_mem _ wt)
    · intro hw
      obtain ⟨t,ht,wt⟩ := mem_iUnion₂.mp w.property
      have inc := (pre t ht).subset_connectedComponent (mem_image_of_mem e (show w ∈ D t from wt))
      exact mem_iUnion₂.mpr ⟨t,Finset.mem_filter.mpr ⟨ht,(connectedComponent_eq hw).symm ▸ inc⟩,wt⟩
  let g := slice (e.trans (Homeomorph.Set.univ X).symm) sub (subset_univ (connectedComponent x)) law
  exact ⟨{ Vertex := T.Vertex, faces := F, faces_card := fun t ht => T.faces_card t (Finset.mem_filter.mp ht).1,
           homeo := (Homeomorph.setCongr (geometric_body F)).trans g }⟩

/-- Every triangulation of a connected plane-charted surface satisfies the
closed pseudomanifold incidence axioms and the stronger fixed-vertex star condition. -/
theorem closed_surface_incidence [PlaneFacts] [ConnectedSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] :
    T.SurfaceIncidence ∧ TriangleFamily.IsStrongVertexStarConnected T.faces ∧
      ∀ e ∈ T.edges, (T.faces.filter (fun t => e ⊆ t)).card = 2 := by
  classical
  let := (surface_realization T).symm.chartedSpace (H := EuclideanSpace ℝ (Fin 2))
  have star := strong_surface_stars T.faces_card
  have two (e : Finset T.Vertex) (he : e ∈ T.edges) : (T.faces.filter (fun t => e ⊆ t)).card = 2 := by
    obtain ⟨s,hs,hse⟩ := Finset.mem_biUnion.mp he
    obtain ⟨es,h2⟩ := Finset.mem_powersetCard.mp hse
    obtain ⟨a,b,ab,rfl⟩ := Finset.card_eq_two.mp h2
    have hs' := edge_two_triangles T.faces_card ab hs (es (by simp)) (es (by simp))
    simpa only [Finset.insert_subset_iff,Finset.singleton_subset_iff] using! hs'
  exact ⟨⟨T.faces_nonempty,fun e he => (two e he).le,T.faces_isDualConnected_of_isStrongVertexStarConnected star⟩,star,two⟩

end Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.SphereLibrary.TriangulatedSurfaceSpheres
