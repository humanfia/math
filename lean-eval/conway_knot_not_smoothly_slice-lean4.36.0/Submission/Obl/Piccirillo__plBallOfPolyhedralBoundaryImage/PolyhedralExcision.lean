-- Adapted from o088, Piccirillo__plApproximationOnOpenSet/PolyhedralExcision.lean.
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.BallAbsorption

namespace Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage

open Set Geometry LeanEval.KnotTheory Submission.Lib.PolyhedralPairs Submission.Lib.PolyhedralTorus
open Submission.Obl.Piccirillo__collarTriangulatedRegion

/-- An intrinsic chart between compact subsets of three-space carries a
regular closed domain to a regular closed range. -/
theorem regular_chart_image {P Q : Set R3} (q : P ≃ₜ Q) (hc : IsCompact P)
    (hr : closure (interior P) = P) : closure (interior Q) = Q := by
  let _ : CompactSpace P := isCompact_iff_compactSpace.mp hc
  have hQ := isCompact_iff_compactSpace.mpr q.compactSpace
  apply Subset.antisymm (closure_minimal interior_subset hQ.isClosed)
  let U := (Subtype.val : P → R3) ⁻¹' interior P
  have him : (Subtype.val : P → R3) '' U = interior P := by
    ext y
    exact ⟨fun ⟨z,hz,he⟩ => he ▸ hz,fun hy => ⟨⟨y,interior_subset hy⟩,hy,rfl⟩⟩
  have hd : Dense U := Subtype.dense_iff.mpr (by rw [him,hr])
  let f (x : P) := (q x).val
  have hclosed : IsClosed (f ⁻¹' closure (interior Q)) :=
    isClosed_closure.preimage (continuous_subtype_val.comp q.continuous)
  have hs : U ⊆ f ⁻¹' closure (interior Q) := fun x hx => subset_closure (map_interior q x hx)
  have hall := closure_minimal hs hclosed
  rw [hd.closure_eq] at hall
  intro y hy
  let z : Q := ⟨y,hy⟩
  have h := hall (mem_univ (q.symm z))
  change (q (q.symm z)).val ∈ closure (interior Q) at h
  rwa [q.apply_symm_apply] at h

/-- A compact regular polyhedral region with surface frontier can absorb
a marked ball in either direction, with finite affine formulas both ways.
This permits a planar cutting disk on the exterior side in a sphere filling. -/
theorem polyhedral_ball_excision {E B : Set R3} (hc : IsCompact E) (hr : closure (interior E) = E)
    (K : SimplicialComplex ℝ R3) (hK : K.faces.Finite) (hs : K.space = frontier E)
    (hm : Nonempty (ChartedSpace ModelPlane (frontier E)))
    (b : AffineBasis (Fin 3) ℝ ModelPlane) (q : solid (Pyramid.basis b) ≃ₜ B)
    (hq : HasAffineFormulas q (solid (Pyramid.basis b))) (hD : E ∩ B ⊆ frontier E)
    (hmark : ∀ x : solid (Pyramid.basis b), (q x).val ∈ E ↔ (FacetRoof.coords b x.val).2 = 0) :
    ∃ g : E ≃ₜ (E ∪ B : Set R3), HasAffineFormulas g E ∧ HasAffineFormulas g.symm (E ∪ B) ∧
      ∀ x : E, x.val ∈ frontier E \ B → (g x).val = x.val := by
  let _ := hm.some
  have hcmp : IsCompact (solid (Pyramid.basis b)) := (finite_range (Pyramid.basis b)).isCompact_convexHull ℝ
  have hreg : closure (interior (solid (Pyramid.basis b))) = solid (Pyramid.basis b) :=
    ((convex_convexHull ℝ _).closure_interior_eq_closure_of_nonempty_interior
      ⟨_,(Pyramid.basis b).centroid_mem_interior_convexHull⟩).trans hcmp.isClosed.closure_eq
  obtain ⟨c⟩ := unfolding_of_patches hc (fun x hx => patch_of_planeGerm hr hx
    (frontier_planeGerm E K hr hm hK hs x hx))
  obtain ⟨g,hg,hfix⟩ := absorb_marked_ball hc c b q hq
    (inverse_formulas q hcmp (regular_chart_image q hcmp hreg) hq) hD hmark
  exact ⟨g,hg,inverse_formulas g hc (regular_chart_image g hc hr) hg,hfix⟩

end Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage
