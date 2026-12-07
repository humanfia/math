import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.DiskBoundaryMoves
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SpatialTriangleCoordinates
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Pyramid

open Set Function LeanEval.KnotTheory
open Submission.Lib.PolygonalMoves
open Submission.Obl.Piccirillo__collarTriangulatedRegion
open Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage
open Submission.Obl.Piccirillo__mapTriangleMoveThroughFinitePL
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.DiskSweep

private noncomputable def planeProjection : R3 →ᵃ[ℝ] LinkPlane :=
  AffineMap.fst.comp Pyramid.pack.symm.toAffineEquiv.toAffineMap

private theorem planeProjection_lift (z : LinkPlane) : planeProjection (linkLift z) = z :=
  congrArg Prod.fst (Pyramid.pack.symm_apply_apply (z,1))

/-- An embedded finite-affine filling of a planar polygon gives a compactly
supported PL ambient unknotting of its physical boundary. -/
theorem ambient_unknot_of_polygon (J : Moise.PolygonalCircle) (f : LinkPlane → R3)
    (cf : ContinuousOn f J.closedRegion) (inj : InjOn f J.closedRegion)
    (F : Finset (LinkPlane →ᵃ[ℝ] R3)) (sel : ∀ x ∈ J.closedRegion, ∃ A ∈ F, f x = A x) :
    ∃ (g : R3 ≃ₜ R3) (u v w : R3), FinitePL g ∧ Independent u v w ∧
      g '' (f '' J.carrier) = boundaryEdges {u,v,w} := by
  classical
  obtain ⟨q,qf,⟨T,⟨v,ind,eq⟩,rim,region⟩,-⟩ := J.polygonal_schoenflies_rel univ isOpen_univ (subset_univ _)
  let b : AffineBasis (Fin 3) ℝ LinkPlane := ⟨v,ind,ind.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by simp)⟩
  let a (i : Fin 3) := linkLift (b i)
  let D := disk (a 0) (a 1) (a 2)
  have df : linkLift '' convexHull ℝ (range b) = D := by
    change Pyramid.lift '' convexHull ℝ (range b) = _
    rw [Pyramid.lift.image_convexHull,← range_comp]
    have ra : range (Pyramid.lift ∘ b) = ({a 0,a 1,a 2} : Set R3) := by
      ext x
      constructor
      · rintro ⟨i,rfl⟩
        fin_cases i <;> simp [a,Pyramid.lift_apply]
      · rintro (rfl|rfl|rfl)
        exacts [⟨0,rfl⟩,⟨1,rfl⟩,⟨2,rfl⟩]
    exact congrArg (convexHull ℝ) ra
  have marked := DiskModel.triangleRim_image (a := a 0) (b := a 1) (c := a 2) b Pyramid.lift
    (fun i => by fin_cases i <;> rfl)
  have edge : linkLift '' frontier (convexHull ℝ (range b)) = boundaryEdges {a 0,a 1,a 2} := by
    rw [boundaryEdges_three]
    change Pyramid.lift '' _ = _
    rw [marked]
    change (side (a 0) (a 1) ∪ side (a 0) (a 2)) ∪ side (a 2) (a 1) = _
    rw [show side (a 2) (a 1) = side (a 1) (a 2) from segment_symm ..,
      show side (a 0) (a 2) = side (a 2) (a 0) from segment_symm ..]
    ac_rfl
  have ind3 : Independent (a 0) (a 1) (a 2) := by
    intro r s t
    let A := DiskModel.Meridian.interpolateVertices b (![r,s,t] : Fin 3 → ℝ)
    refine ⟨A.comp planeProjection,?_,?_,?_⟩
    all_goals simp only [AffineMap.comp_apply,a,planeProjection_lift,A,DiskModel.Meridian.interpolate_vertex]; rfl
  let p := q.symm ∘ planeProjection
  have eD : p '' D = J.closedRegion := by
    rw [← df,image_image]
    change (fun z => q.symm (planeProjection (linkLift z))) '' _ = _
    simp only [planeProjection_lift]
    change q.symm '' convexHull ℝ (range v) = _
    rw [← eq,← region]
    exact q.symm_image_image _
  have eR : p '' boundaryEdges {a 0,a 1,a 2} = J.carrier := by
    rw [← edge,image_image]
    change (fun z => q.symm (planeProjection (linkLift z))) '' _ = _
    simp only [planeProjection_lift]
    change q.symm '' frontier (convexHull ℝ (range v)) = _
    rw [← eq,← rim]
    exact q.symm_image_image _
  have sub : MapsTo p D J.closedRegion := image_subset_iff.mp eD.subset
  have cp : Continuous p := q.symm.continuous.comp planeProjection.continuous_of_finiteDimensional
  have ip : InjOn p D := by
    rw [← df]
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ he
    dsimp [p] at he
    rw [planeProjection_lift,planeProjection_lift] at he
    exact congrArg linkLift (q.symm.injective he)
  obtain ⟨G,hG⟩ := qf.backward.comp (Formulas.affine planeProjection)
  obtain ⟨g,u,v',w,pl,i,matchRim⟩ := ambient_unknot_of_disk ind3 (cf.comp cp.continuousOn sub) (inj.comp ip sub)
    (Finset.image₂ AffineMap.comp F G) (fun x hx => by
      obtain ⟨A,ha,ef⟩ := sel (p x) (sub hx)
      obtain ⟨B,hb,ep⟩ := hG x
      exact ⟨_,Finset.mem_image₂.mpr ⟨_,ha,_,hb,rfl⟩,ef.trans (congrArg A ep)⟩)
  refine ⟨g,u,v',w,pl,i,?_⟩
  rw [← eR]
  exact (congrArg (fun S : Set R3 => g '' S) (image_image f p _)).trans matchRim

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.DiskSweep
