-- Adapted from o088, Piccirillo__plApproximationOnOpenSet/MarkedMeshSlab.lean.
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.MeshSlab

open Set Geometry LeanEval.KnotTheory
open Submission.Obl.Piccirillo__collarTriangulatedRegion
open Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Slicing
open scoped unitInterval
namespace Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Slab

/-- A single height-preserving chart between vertex heights is a product
chart separately for every triangular face of an arbitrary finite mesh. -/
theorem regular_marked_triangles (B : Mesh) (Q : R3 ≃ᵃ[ℝ] Space) (hB : B.faces.Finite)
    (h : AvoidsVertices B (AffineMap.snd.comp Q.toAffineMap)) :
    ∃ F : Space ≃ₜ R3, AffineCharts F ∧ (∀ p, (Q (F p)).2 = p.2) ∧
      (∀ v, F (v,0) = Q.symm (v,0)) ∧
      ∀ s ∈ B.faces, s.card = 3 → ∀ (v : ModelPlane) (t : ℝ), t ∈ Icc 0 1 →
        (F (v,t) ∈ convexHull ℝ (s : Set R3) ↔ Q.symm (v,0) ∈ convexHull ℝ (s : Set R3)) := by
  obtain ⟨n,m,patch,hm,_,he⟩ := mesh_triangle_graph Q h hB
  obtain ⟨F,hF,hz,h0,hgraph⟩ := graph_subfamily_cylinder m hm
  let J := Q.toContinuousAffineEquiv.toHomeomorph
  have hJ : AffineCharts J := ⟨Formulas.affine Q.toAffineMap,Formulas.affine Q.symm.toAffineMap⟩
  refine ⟨F.trans J.symm,hF.trans hJ.symm,fun p =>
    (congrArg Prod.snd (Q.apply_symm_apply (F p))).trans (hz p),fun v => congrArg J.symm (h0 v),?_⟩
  intro s hs h3 v t ht
  let w := F (v,t)
  have hw : ((w.1,t) : Space) = w := Prod.ext rfl (hz (v,t)).symm
  change Q.symm w ∈ convexHull ℝ (s : Set R3) ↔ _
  calc _ ↔ Q.symm (w.1,t) ∈ convexHull ℝ (s : Set R3) := by rw [hw]
       _ ↔ ∃ i, patch i = s ∧ ∃ u : unitInterval, (m i).point t u = w.1 := he s hs h3 ⟨t,ht⟩ w.1
       _ ↔ ∃ i, patch i = s ∧ ∃ u : unitInterval, (m i).point 0 u = v := hgraph {i | patch i = s} v ⟨t,ht⟩
       _ ↔ _ := (he s hs h3 0 v).symm

/-- A closed region with product frontier in the coordinates of a single
slab chart also has product membership in those coordinates. -/
theorem solid_in_coordinates (F : Space ≃ₜ R3) (Q : R3 ≃ᵃ[ℝ] Space)
    (h0 : ∀ v, F (v,0) = Q.symm (v,0)) {P : Set R3} (hc : IsClosed P)
    (h : ∀ v t, t ∈ Icc (0:ℝ) 1 → (F (v,t) ∈ frontier P ↔ Q.symm (v,0) ∈ frontier P)) :
    ∀ v t, t ∈ Icc (0:ℝ) 1 → (F (v,t) ∈ P ↔ Q.symm (v,0) ∈ P) := by
  let S := F ⁻¹' P
  have hS : IsClosed S := hc.preimage F.continuous
  have fr (v : ModelPlane) (t : ℝ) (ht : t ∈ Icc 0 1) :
      (v,t) ∈ frontier S ↔ (v,0) ∈ frontier S := by
    rw [← F.preimage_frontier P]
    change F (v,t) ∈ frontier P ↔ F (v,0) ∈ frontier P
    rw [h0]
    exact h v t ht
  intro v t ht
  have he := membership_of_cylindrical_frontier hS zero_le_one fr v t ht
  change F (v,t) ∈ P ↔ F (v,0) ∈ P at he
  rwa [h0] at he

end Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Slab
