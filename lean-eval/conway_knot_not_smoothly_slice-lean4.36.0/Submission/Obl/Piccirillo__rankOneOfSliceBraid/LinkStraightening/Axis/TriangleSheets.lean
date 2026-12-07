-- Adapted from this LOT tree, o154/efd26ca at efd26ca, Submission/Obl/Piccirillo__approximateEdgeTubeRelativeToCaps/TriangleSheets.lean.
import ChallengeDeps
import LeanPool.ClassificationOfSurfaces.Moise.FreeTriangle
import Submission.Obl.Piccirillo__matchCollaredSolidTori.TorusCurves.Annular.SphereGraph.Theta

open Set Geometry LeanEval.KnotTheory
open Submission.Obl.Piccirillo__matchCollaredSolidTori.TorusCurves.Planar.Schoenflies
open Submission.Obl.Piccirillo__matchCollaredSolidTori.TorusCurves.Annular.SphereGraph (image_inside)
open scoped Topology

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis

private def splitThree : (Fin 3 → ℝ) ≃ₗ[ℝ] Plane × ℝ where
  toFun v := (!₂[v 0,v 1],v 2)
  invFun p := ![p.1 0,p.1 1,p.2]
  left_inv x := by ext i; fin_cases i <;> rfl
  right_inv x := by
    refine Prod.ext ?_ rfl
    ext i
    fin_cases i <;> rfl
  map_add' x y := by
    refine Prod.ext ?_ rfl
    ext i
    fin_cases i <;> rfl
  map_smul' t x := by
    refine Prod.ext ?_ rfl
    ext i
    fin_cases i <;> rfl

/-- An affine spatial chart flattens the three vertices and the whole of
their affine span into the horizontal coordinate plane. -/
theorem exists_triangle_frame (p : Fin 3 → R3) (ind : AffineIndependent ℝ p) :
    ∃ e : R3 ≃ᵃ[ℝ] Plane × ℝ, ∀ i, (e (p i)).2 = 0 := by
  let v (i : Fin 2) := p i.succ - p 0
  let idx (i : Fin 2) : {j : Fin 3 // j ≠ 0} := ⟨i.succ,Fin.succ_ne_zero _⟩
  have independent : LinearIndependent ℝ v := ((affineIndependent_iff_linearIndependent_vsub ℝ p 0).mp ind).comp idx
    (fun _ _ e => Fin.succ_injective _ (congrArg Subtype.val e))
  obtain ⟨w,hw⟩ := exists_linearIndependent_snoc_of_lt_finrank independent (by simp [R3])
  let b := basisOfLinearIndependentOfCardEqFinrank hw (by simp [R3])
  let e := (AffineEquiv.vaddConst ℝ (p 0)).symm.trans (b.equivFun.trans splitThree).toAffineEquiv
  refine ⟨e,fun i => ?_⟩
  cases i using Fin.cases with
  | zero => change b.equivFun (p 0 - p 0) 2 = 0; simp
  | succ j =>
    change b.equivFun (v j) 2 = 0
    have bj : b j.castSucc = v j := by
      change basisOfLinearIndependentOfCardEqFinrank hw _ j.castSucc = v j
      rw [coe_basisOfLinearIndependentOfCardEqFinrank, Fin.snoc_castSucc]
    rw [← bj,b.equivFun_self]
    fin_cases j <;> rfl

/-- The boundary of a compact planar convex body is a Jordan curve. Its
bounded complementary component is exactly the ordinary interior. -/
theorem convex_jordan_region {D : Set Plane} (compact : IsCompact D) (cv : Convex ℝ D)
    (nonempty : (interior D).Nonempty) : IsJordanCurve (frontier D) ∧ inside (frontier D) = interior D := by
  let Q := _root_.Schoenflies.Plane.closedSquare 0 1
  have qne : (interior Q).Nonempty := by
    rw [show interior Q = _ from interior_closedSquare_zero_one]
    exact ⟨0,by simp [mem_openSquare_zero_one,_root_.Schoenflies.Plane.supNorm]⟩
  obtain ⟨e,hi,_,hf⟩ := exists_homeomorph_image_eq (_root_.Schoenflies.Plane.convex_closedSquare 0 1) qne
    (NormedSpace.isVonNBounded_of_isBounded ℝ (Plane.isBounded_closedSquare 0 1)) cv nonempty
    (NormedSpace.isVonNBounded_of_isBounded ℝ compact.isBounded)
  have square : e '' modelCurve = frontier D := modelCurve_eq_frontier.symm ▸ hf
  constructor
  · obtain ⟨f,loop,image⟩ := isJordanCurve_modelCurve
    refine ⟨e ∘ f,⟨e.continuous.comp_continuousOn loop.continuousOn,congrArg e loop.closes,
      fun _ hx _ hy eq => loop.injOn hx hy (e.injective eq)⟩,?_⟩
    exact (Set.image_comp e f _).trans ((congrArg (fun C => e '' C) image).trans square)
  · rw [← square,← image_inside,inside_modelCurve,← interior_closedSquare_zero_one]
    exact hi

open LeanEval.Topology.ClassificationOfSurfaces.Moise (TriangleMesh affineBasisOfTriangle)

theorem planar_triangle_frontier (p : Fin 3 → Plane) (ind : AffineIndependent ℝ p) (z : Plane) :
    z ∈ frontier (convexHull ℝ (range p)) ↔ ∃ i j, i ≠ j ∧ z ∈ segment ℝ (p i) (p j) := by
  classical
  let M := TriangleMesh.single p ind
  have maxFace : (Finset.univ : Finset (Fin 3)) ∈ M.triangles := Finset.mem_singleton_self _
  have body : M.triangleCarrier Finset.univ = convexHull ℝ (range p) := by
    change convexHull ℝ (p '' ((Finset.univ : Finset (Fin 3)):Set _)) = _
    rw [Finset.coe_univ,Set.image_univ]
  have pair (i j : Fin 3) : convexHull ℝ (M.position '' (({i,j} : Finset (Fin 3)):Set (Fin 3))) =
      segment ℝ (p i) (p j) := by simp [M,TriangleMesh.single,convexHull_pair]
  constructor
  · intro hz
    obtain ⟨s,card,_,hit⟩ := M.exists_edge_of_mem_frontier_triangle maxFace (body ▸ hz)
    obtain ⟨i,j,ne,rfl⟩ := Finset.card_eq_two.mp card
    exact ⟨i,j,ne,(pair i j) ▸ hit⟩
  · rintro ⟨i,j,ne,seg⟩
    have bd : M.IsBoundaryEdge {i,j} := by
      constructor
      · apply Finset.mem_biUnion.mpr
        exact ⟨_,maxFace,Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,Finset.card_pair ne⟩⟩
      · change (({(Finset.univ : Finset (Fin 3))} : Finset _).filter
          (fun v => ({i,j} : Finset (Fin 3)) ⊆ v)).card = 1
        rw [Finset.filter_eq_self.mpr (fun v hv => (Finset.mem_singleton.mp hv) ▸ Finset.subset_univ _)]
        exact Finset.card_singleton _
    rw [← TriangleMesh.single_support p ind]
    exact M.boundaryEdgeCarrier_subset_frontier bd ((pair i j).symm ▸ seg)

/-- Planar coordinates on the original, physical, nondegenerate face. -/
structure TriangleSheet (s : Finset R3) where
  vertices : Fin 3 → R3
  independent : AffineIndependent ℝ vertices
  range_eq : range vertices = (s : Set R3)
  frame : R3 ≃ᵃ[ℝ] Plane × ℝ
  horizontal : ∀ i, (frame (vertices i)).2 = 0

theorem triangle_sheet {s : Finset R3} (card : s.card = 3) (ind : AffineIndependent ℝ ((↑) : s → R3)) :
    Nonempty (TriangleSheet s) := by
  let e := (Fintype.equivFinOfCardEq (show Fintype.card s = 3 by simpa using card)).symm
  let p := ((↑) : s → R3) ∘ e
  have hi := ind.comp_embedding e.toEmbedding
  obtain ⟨F,hF⟩ := exists_triangle_frame p hi
  exact ⟨⟨p,hi,by simp [p,Set.range_comp,e],F,hF⟩⟩

namespace TriangleSheet

variable {s : Finset R3} (T : TriangleSheet s)

noncomputable def project : R3 →ᵃ[ℝ] Plane := AffineMap.fst.comp T.frame.toAffineMap

noncomputable def place : Plane →ᵃ[ℝ] R3 :=
  T.frame.symm.toAffineMap.comp (LinearMap.inl ℝ Plane ℝ).toAffineMap

noncomputable def body := convexHull ℝ (range (T.project ∘ T.vertices))

theorem project_place (x : Plane) : T.project (T.place x) = x :=
  congrArg Prod.fst (T.frame.apply_symm_apply (x,0))

theorem place_project {x : R3} (h : x ∈ convexHull ℝ (s : Set R3)) : T.place (T.project x) = x := by
  let L : R3 →ᵃ[ℝ] ℝ := AffineMap.snd.comp T.frame.toAffineMap
  have incl : convexHull ℝ (s : Set R3) ⊆ L ⁻¹' {0} := by
    apply convexHull_min _ ((convex_singleton _).affine_preimage L)
    rw [← T.range_eq]
    exact range_subset_iff.mpr T.horizontal
  apply T.frame.injective
  change T.frame (T.frame.symm ((T.frame x).1,0)) = T.frame x
  exact (T.frame.apply_symm_apply _).trans (Prod.ext rfl (show L x = 0 from incl h).symm)

theorem image_hull : T.project '' convexHull ℝ (s : Set R3) = T.body := by
  rw [T.project.image_convexHull,← T.range_eq,← range_comp]
  rfl

theorem project_inj : InjOn T.project (convexHull ℝ (s : Set R3)) :=
  fun _ hx _ hy eq => (T.place_project hx).symm.trans ((congrArg T.place eq).trans (T.place_project hy))

theorem independent_flat : AffineIndependent ℝ (T.project ∘ T.vertices) := by
  apply AffineIndependent.of_comp T.place
  convert T.independent using 1
  funext i
  exact T.place_project (subset_convexHull ℝ _ (T.range_eq ▸ mem_range_self i))

theorem body_jordan : IsJordanCurve (frontier T.body) ∧ inside (frontier T.body) = interior T.body := by
  let b := affineBasisOfTriangle (T.project ∘ T.vertices) T.independent_flat
  exact convex_jordan_region ((finite_range _).isCompact_convexHull _) (convex_convexHull _ _)
    ⟨_,b.centroid_mem_interior_convexHull⟩

/-- Within the face, its planar Jordan rim consists exactly of its three
original physical edges, including their endpoints. -/
theorem on_frontier {x : R3} (hit : x ∈ convexHull ℝ (s : Set R3)) :
    T.project x ∈ frontier T.body ↔
      ∃ u ∈ s, ∃ v ∈ s, u ≠ v ∧ x ∈ segment ℝ u v := by
  rw [body,planar_triangle_frontier _ T.independent_flat]
  have vertex (i) : T.vertices i ∈ s := T.range_eq.subset (mem_range_self i)
  constructor
  · rintro ⟨i,j,ne,seg⟩
    refine ⟨_,vertex i,_,vertex j,T.independent.injective.ne ne,?_⟩
    simp only [Function.comp_apply] at seg
    rw [← image_segment ℝ T.project] at seg
    obtain ⟨y,hy,eq⟩ := seg
    have yh := (convex_convexHull ℝ (s:Set R3)).segment_subset
      (subset_convexHull ℝ _ (vertex i)) (subset_convexHull ℝ _ (vertex j)) hy
    exact T.project_inj yh hit eq ▸ hy
  · rintro ⟨u,hu,v,hv,ne,hx⟩
    obtain ⟨i,rfl⟩ := T.range_eq.symm.subset hu
    obtain ⟨j,rfl⟩ := T.range_eq.symm.subset hv
    exact ⟨i,j,fun eq => ne (congrArg _ eq),image_segment ℝ T.project _ _ ▸ mem_image_of_mem _ hx⟩

end TriangleSheet
end Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis
