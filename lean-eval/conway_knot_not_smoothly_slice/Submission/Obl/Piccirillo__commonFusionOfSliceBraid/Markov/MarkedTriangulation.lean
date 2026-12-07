import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.MotionSubdivision
import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.VertexGerms

namespace Submission.Obl.Piccirillo__commonFusionOfSliceBraid.PolygonClocks

open Set Geometry LeanEval.KnotTheory
open Lib.AffineArrangement Lib.PolyhedralRegions Lib.PolyhedralPairs

/-- A displacement on a partial domain has a globally continuous representative. -/
theorem ScaledDisplacementOn.continuous_rep {p : R3 → R3} {D : Set R3}
    (disp : ScaledDisplacementOn p D) : ∃ f : C(R3,R3), EqOn f p D := by
  obtain ⟨g,s,_,pos,eq⟩ := disp
  exact ⟨⟨fun x => s⁻¹ • (g x-x), by fun_prop⟩, fun x hx => by
    change s⁻¹ • (g x-x) = p x
    rw [eq x hx,add_sub_cancel_left,inv_smul_smul₀ pos.ne']⟩

/-- Triangulate the domain of a piecewise affine map, with each of finitely
many marked polyhedra represented by an actual subcomplex. -/
theorem ScaledDisplacementOn.triangulation {p : R3 → R3} {D : Set R3} (disp : ScaledDisplacementOn p D)
    (compact : IsCompact D) (poly : HasCutPlanes D) {ι : Type*} [Finite ι] (S : ι → Set R3)
    (sub : ∀ i, S i ⊆ D) (cuts : ∀ i, HasCutPlanes (S i)) :
    ∃ M : SimplicialComplex ℝ R3, M.faces.Finite ∧ M.space = D ∧
      (∀ u ∈ M.faces, ∃ A : R3 →ᵃ[ℝ] R3, EqOn p A (convexHull ℝ (u : Set R3))) ∧
      ∀ i, ∃ B : SimplicialComplex ℝ R3, B ≤ M ∧ B.space = S i := by
  classical
  obtain ⟨g,s,pl,pos,displ⟩ := disp
  obtain ⟨P,cover,forms⟩ := tetrahedra_of_germs g g.continuous compact (fun x _ => germ_of_PL pl x)
  obtain ⟨F,hF⟩ := HasCutPlanes.finite_family (fun d : P => solid d.val) (fun d => by
    simpa only [solid,Finset.coe_image,Finset.coe_univ,image_univ] using cuts_convexHull (Finset.univ.image d.val))
  obtain ⟨G,hG⟩ := HasCutPlanes.finite_family S cuts
  obtain ⟨H,hH⟩ := poly
  let T := ofForms ((F ∪ G) ∪ H)
  have tiles := hF T (fun _ h => mem_ofForms (Finset.mem_union_left _ (Finset.mem_union_left _ h)))
  have marks := hG T (fun _ h => mem_ofForms (Finset.mem_union_left _ (Finset.mem_union_right _ h)))
  have domain := hH T (fun _ h => mem_ofForms (Finset.mem_union_right _ h))
  refine ⟨complex T D,faces_finite ..,space_eq_of_cells compact.isBounded domain,?_,?_⟩
  · intro u hu
    obtain ⟨x,hx,inside⟩ := hull_subset_cell_of_face hu
    obtain ⟨d,hd,ht⟩ := mem_iUnion₂.mp (interior_subset (cover hx))
    obtain ⟨A,hA⟩ := (forms d hd).2
    have piece := hA.mono (inside.trans (tiles ⟨d,hd⟩ x ht))
    refine ⟨s⁻¹ • (A-AffineMap.id ℝ R3),fun y hy => ?_⟩
    change p y = s⁻¹ • (A y-y)
    rw [←piece hy,displ y (domain x hx (inside hy)),add_sub_cancel_left,inv_smul_smul₀ pos.ne']
  · intro i
    refine ⟨complex T (S i),?_,space_eq_of_cells (compact.isBounded.subset (sub i)) (marks i)⟩
    rintro u ⟨hn,hc,x,hx,within⟩
    exact ⟨hn,hc,x,sub i hx,within⟩

end Submission.Obl.Piccirillo__commonFusionOfSliceBraid.PolygonClocks
