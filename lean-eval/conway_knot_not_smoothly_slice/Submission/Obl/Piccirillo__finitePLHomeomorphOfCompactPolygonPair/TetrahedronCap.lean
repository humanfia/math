import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ChartedTriangle
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.FacetRoof
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.TrianglePolygon

open Set Function Filter Topology LeanEval.KnotTheory
open Submission.Lib.PolyhedralPairs Submission.Lib.RelativeDiskApproximation
open Submission.Obl.Piccirillo__collarTriangulatedRegion
open Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage
open FacetRoof

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ShellDisk
noncomputable section

private def roofShift (b : AffineBasis (Fin 3) ℝ ModelPlane) :
    (ModelPlane × ℝ) ≃ₜ (ModelPlane × ℝ) where
  toFun w := (w.1,w.2 + height b w.1)
  invFun w := (w.1,w.2 - height b w.1)
  left_inv _ :=  Prod.ext rfl (add_sub_cancel_right ..)
  right_inv _ :=  Prod.ext rfl (sub_add_cancel ..)
  continuous_toFun := continuous_fst.prodMk (continuous_snd.add ((continuous_height b).comp continuous_fst))
  continuous_invFun := continuous_fst.prodMk (continuous_snd.sub ((continuous_height b).comp continuous_fst))

private theorem roofShift_charts (b : AffineBasis (Fin 3) ℝ ModelPlane) : AffineCharts (roofShift b) :=
  let h := (formulas_height b).comp (Formulas.id (X := ModelPlane × ℝ)).fst
  ⟨Formulas.id.fst.pair (Formulas.id.snd.add h),Formulas.id.fst.pair (Formulas.id.snd.sub h)⟩

/-- The shear maps the base triangle onto the other three facets of the
tetrahedron. Its inverse subtracts the same barycentric height. -/
def capMap (b : AffineBasis (Fin 3) ℝ ModelPlane) : R3 ≃ₜ R3 :=
  let e := (coords b).toContinuousAffineEquiv.toHomeomorph
  e.trans ((roofShift b).trans e.symm)

theorem capMap_charts (b : AffineBasis (Fin 3) ℝ ModelPlane) : AffineCharts (capMap b) :=
  let e := (coords b).toContinuousAffineEquiv.toHomeomorph
  have he : AffineCharts e := ⟨Formulas.affine (coords b).toAffineMap,Formulas.affine (coords b).symm.toAffineMap⟩
  he.trans ((roofShift_charts b).trans he.symm)

theorem coords_capMap (b : AffineBasis (Fin 3) ℝ ModelPlane) (u : ModelPlane) :
    coords b (capMap b (linkLift u)) = (u,height b u) := by
  change coords b ((coords b).symm (roofShift b (coords b (linkLift u)))) = _
  rw [AffineEquiv.apply_symm_apply,coords_base]
  exact Prod.ext rfl (zero_add _)

private theorem face_image (b : AffineBasis (Fin 3) ℝ ModelPlane) :
    face ((Finset.univ : Finset (Fin 3)).image (fun i => linkLift (b i))) =
      linkLift '' convexHull ℝ (range b) := by
  change convexHull ℝ _ = Pyramid.lift '' convexHull ℝ (range b)
  rw [Pyramid.lift.image_convexHull,Finset.coe_image,Finset.coe_univ,image_univ,← range_comp]
  rfl

def capVertices (b : AffineBasis (Fin 3) ℝ ModelPlane) :=
  (Finset.univ : Finset (Fin 3)).image (fun i => linkLift (b i))

private theorem cap_independent (b : AffineBasis (Fin 3) ℝ ModelPlane) :
    AffineIndependent ℝ (fun i => linkLift (b i)) :=
  (Pyramid.basis b).ind.comp_embedding ⟨Fin.succ,Fin.succ_injective 3⟩

private theorem cap_card (b : AffineBasis (Fin 3) ℝ ModelPlane) : (capVertices b).card = 3 := by
  rw [capVertices,Finset.card_image_of_injective _ (cap_independent b).injective]
  decide

private theorem cap_subtype_independent (b : AffineBasis (Fin 3) ℝ ModelPlane) :
    AffineIndependent ℝ ((↑) : capVertices b → R3) := by
  change AffineIndepOn ℝ id (capVertices b : Set R3)
  rw [capVertices,Finset.coe_image,Finset.coe_univ,image_univ]
  exact (affineIndepOn_range_iff (cap_independent b).injective id).mpr (cap_independent b)

private theorem rim_image (b : AffineBasis (Fin 3) ℝ ModelPlane) :
    rim (capVertices b) = linkLift '' frontier (convexHull ℝ (range b)) := by
  classical
  let v (i : ZMod 3) := linkLift (b i)
  have each (i : ZMod 3) : face ((capVertices b).erase (v (i+2))) = segment ℝ (v i) (v (i+1)) := by
    change convexHull ℝ (((Finset.univ.image v).erase (v (i+2)) : Finset R3) : Set R3) = _
    rw [← Finset.image_erase (show Injective v from (cap_independent b).injective),
      (by decide : ∀ j : ZMod 3, Finset.univ.erase (j+2) = {j,j+1}) i]
    simp only [Finset.image_insert,Finset.image_singleton,Finset.coe_insert,Finset.coe_singleton,convexHull_pair]
  have spatial (i : ZMod 3) : linkLift '' (trianglePolygon b).edgeSegment i = segment ℝ (v i) (v (i+1)) :=
    image_segment ℝ Pyramid.lift _ _
  rw [← trianglePolygon_region,(trianglePolygon b).frontier_closedRegion]
  change (⋃ z ∈ capVertices b, face ((capVertices b).erase z)) =
    linkLift '' ⋃ i, (trianglePolygon b).edgeSegment i
  rw [image_iUnion]
  change (⋃ z ∈ capVertices b, face ((capVertices b).erase z)) = ⋃ i : ZMod 3, linkLift '' (trianglePolygon b).edgeSegment i
  simp_rw [spatial]
  ext x
  constructor
  · intro hx
    obtain ⟨z,hz,mem⟩ := mem_iUnion₂.mp hx
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨i,hi⟩ : ∃ i : ZMod 3, i+2 = j := ⟨(show ZMod 3 from j)-2,sub_add_cancel ..⟩
    change x ∈ face ((capVertices b).erase (v j)) at mem
    exact mem_iUnion.mpr ⟨i,(each i).subset (hi.symm ▸ mem)⟩
  · intro hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    exact mem_iUnion₂.mpr ⟨v (i+2),Finset.mem_image_of_mem _ (Finset.mem_univ _),(each i).symm.subset hi⟩

private theorem cap_rim (b : AffineBasis (Fin 3) ℝ ModelPlane) :
    EqOn (capMap b) id (rim (capVertices b)) := by
  rw [rim_image]
  rintro _ ⟨u,hu,rfl⟩
  apply (coords b).injective
  rw [coords_capMap]
  change _ = coords b (linkLift u)
  rw [coords_base]
  have inside := ((finite_range b).isCompact_convexHull ℝ).isClosed.frontier_subset hu
  rw [b.convexHull_eq_nonneg_coord] at inside
  exact Prod.ext rfl (le_antisymm (not_lt.mp (fun h => hu.2 ((height_pos b u).mp h))) ((le_height b u 0).mpr inside))

private theorem cap_body_disjoint (b : AffineBasis (Fin 3) ℝ ModelPlane) :
    Disjoint (capMap b '' (face (capVertices b) \ rim (capVertices b))) (face (capVertices b)) := by
  apply disjoint_left.mpr
  rintro _ ⟨x,hx,rfl⟩ hy
  obtain ⟨u,hu,rfl⟩ := (face_image b).subset hx.1
  obtain ⟨v,_,eq⟩ := (face_image b).subset hy
  have ev := congrArg (coords b) eq
  rw [coords_base,coords_capMap] at ev
  have high : height b u = 0 := (congrArg Prod.snd ev).symm
  apply hx.2
  rw [rim_image]
  apply mem_image_of_mem
  exact ⟨subset_closure hu,fun h => high.not_gt ((height_pos b u).mpr h)⟩

/-- The base and its sheared image cover the entire tetrahedral frontier. -/
theorem cap_covers (b : AffineBasis (Fin 3) ℝ ModelPlane) :
    frontier (solid (Pyramid.basis b)) ⊆ face (capVertices b) ∪ capMap b '' face (capVertices b) := by
  let e := (coords b).toContinuousAffineEquiv.toHomeomorph
  let D := solid (Pyramid.basis b)
  intro x hx
  have hxD : x ∈ D := ((finite_range (Pyramid.basis b)).isCompact_convexHull ℝ).isClosed.frontier_subset hx
  obtain ⟨bot,top⟩ := (mem_iff b x).mp hxD
  let u := (coords b x).1
  let z := (coords b x).2
  have hu : u ∈ convexHull ℝ (range b) := by
    rw [b.convexHull_eq_nonneg_coord]
    exact (le_height b u 0).mp (bot.trans top)
  have atBase : linkLift u ∈ face (capVertices b) := (face_image b).symm ▸ mem_image_of_mem linkLift hu
  have boundary : z = 0 ∨ z = height b u := by
    by_contra! other
    have op : IsOpen {y : R3 | 0 < (e y).2 ∧ (e y).2 < height b (e y).1} :=
      (isOpen_lt (continuous_const (y := (0:ℝ))) e.continuous.snd).inter
        (isOpen_lt e.continuous.snd ((continuous_height b).comp e.continuous.fst))
    have sub : {y : R3 | 0 < (e y).2 ∧ (e y).2 < height b (e y).1} ⊆ D :=
      fun y hy => (mem_iff b y).mpr ⟨hy.1.le,hy.2.le⟩
    exact hx.2 (op.subset_interior_iff.mpr sub ⟨lt_of_le_of_ne bot (Ne.symm other.1),
      lt_of_le_of_ne top other.2⟩)
  rcases boundary with flat|roof
  · left
    have eq : x = linkLift u := (coords b).injective ((coords_base b u).symm ▸ Prod.ext rfl flat)
    exact eq ▸ atBase
  · exact Or.inr ⟨_,atBase,(coords b).injective ((coords_capMap b u).trans (Prod.ext rfl roof.symm))⟩

/-- If the homeomorphism has affine germs on one face, a change supported
in any neighborhood of the opposite open cap gives affine germs on the
whole boundary and agrees with the original homeomorphism near the face. -/
theorem straighten_tetrahedron_shell (straighten : TriangleStraightening)
    (b : AffineBasis (Fin 3) ℝ ModelPlane) (h : R3 ≃ₜ R3) {U : Set R3}
    (op : IsOpen U)
    (near : capMap b '' (face (capVertices b) \ rim (capVertices b)) ⊆ U)
    (good : ∀ x ∈ linkLift '' convexHull ℝ (range b), Germ h x) :
    ∃ (g : R3 ≃ₜ R3) (K : Set R3), IsCompact K ∧
      K ⊆ U \ (linkLift '' convexHull ℝ (range b)) ∧ EqOn g h Kᶜ ∧
      ∀ x ∈ frontier (solid (Pyramid.basis b)), Germ g x := by
  let s := capVertices b
  have inFace : rim s ⊆ face s := iUnion₂_subset fun v _ => convexHull_mono (Finset.erase_subset v s)
  have body : capMap b '' (face s \ rim s) ⊆ U \ face s :=
    fun _ hx => ⟨near hx,fun hz => disjoint_left.mp (cap_body_disjoint b) hx hz⟩
  have base : ∀ x ∈ face s, Germ h x := fun x hx => good x ((face_image b).subset hx)
  have cb : IsClosed (face s) := (s.finite_toSet.isCompact_convexHull ℝ).isClosed
  obtain ⟨g,K,hK,sub,off,pl⟩ := charted_triangle_relative straighten s
    (cap_card b) (cap_subtype_independent b) (capMap b) (capMap_charts b) h op cb body (by
      rintro x (⟨z,hz,rfl⟩|hz)
      · exact (cap_rim b hz).symm ▸ base z (inFace hz)
      · exact base x hz)
  exact ⟨g,K,hK,(face_image b) ▸ sub,off,fun x hx => pl x (((cap_covers b hx).elim Or.inr Or.inl))⟩

end
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ShellDisk
