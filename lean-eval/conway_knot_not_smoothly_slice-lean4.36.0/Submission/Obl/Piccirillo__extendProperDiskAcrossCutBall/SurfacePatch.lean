-- From this LOT tree, o157/x0400 at aaf2016, Submission/Obl/Piccirillo__extendProperDiskAcrossCutBall/SurfacePatch.lean.
-- Adapted from o150, session x0355, commit 4210663, Submission/Obl/Piccirillo__straightenTriangleRelativeToRim/SurfacePatch.lean.
import Submission.Obl.Piccirillo__extendProperDiskAcrossCutBall.SurfaceHeight
import Submission.Obl.Piccirillo__extendProperDiskAcrossCutBall.MeshImage

open Set Filter Function Topology Geometry LeanEval.KnotTheory
open Submission.Lib.AffineArrangement Submission.Lib.PolyhedralRegions
open Submission.Obl.Piccirillo__collarTriangulatedRegion

namespace Submission.Obl.Piccirillo__extendProperDiskAcrossCutBall

/-- A locally piecewise affine embedding of a polyhedral boundary patch into
a topological surface supplies a piecewise affine ambient plane chart there.
No description of the components of the target complement is needed. -/
theorem planeGerm_of_embedded_frontier_selection {E Z : Set R3} [ChartedSpace ModelPlane Z]
    (cmp : IsCompact E) (reg : closure (interior E) = E) (cut : HasCutPlanes (frontier E))
    (f : R3 → R3) (cont : ContinuousOn f (frontier E)) (inj : InjOn f (frontier E))
    (sub : f '' frontier E ⊆ Z) {p : R3} (hp : p ∈ frontier E)
    (F : Finset (R3 →ᵃ[ℝ] R3))
    (form : ∀ᶠ x in 𝓝 p, x ∈ frontier E → ∃ L ∈ F, f x = L x) : PlaneGerm Z (f p) := by
  classical
  have cmpS := cmp.of_isClosed_subset isClosed_frontier cmp.isClosed.frontier_subset
  obtain ⟨B,hB,bs,_⟩ := VertexShear.mesh_at_point cmpS.isBounded cut hp
  obtain ⟨T,hT,ts⟩ := Submission.Lib.PolyhedralBoundaryTriangles.frontier_triangle_family reg B hB bs
  obtain ⟨G,hG,zero,hpos⟩ := surface_image_height T (fun t ht => (hT t ht).1) ts f cont hp F form
  let g := G ∘ f
  obtain ⟨H,hH⟩ := hG.forward
  let JF := Finset.image₂ AffineMap.comp H F
  have formulas_near : ∀ᶠ y in 𝓝 p, y ∈ frontier E → (∃ L ∈ JF, g y = L y) ∧ (f y ≠ f p → 0 < g y 2) := by
    filter_upwards [form,hpos] with y hy pos
    intro hs
    obtain ⟨L,hL,eq⟩ := hy hs
    obtain ⟨M,hM,eq'⟩ := hH (f y)
    exact ⟨⟨M.comp L,Finset.mem_image₂.mpr ⟨M,hM,L,hL,rfl⟩,eq'.trans (congrArg M eq)⟩,pos hs⟩
  obtain ⟨N,hN,op,pN⟩ := _root_.mem_nhds_iff.mp formulas_near
  obtain ⟨C,r,_,hin,hsub,cc,_,_⟩ := Submission.Lib.CubicalNeighborhood.exists_boxRegion
    (isCompact_singleton (x := p)) op (singleton_subset_iff.mpr pN)
  let Q := Submission.Lib.CubicalNeighborhood.boxRegion C r
  let W := frontier E ∩ Q
  have pi : p ∈ interior Q := hin (mem_singleton p)
  have pw : p ∈ W := ⟨hp,interior_subset pi⟩
  obtain ⟨Qcuts,qkeep,_⟩ := Submission.Lib.CubicalNeighborhood.boxRegion_cuts C r
  obtain ⟨Scuts,skeep⟩ := cut
  have pc : HasCutPlanes ({p} : Set R3) := by simpa using cuts_convexHull ({p} : Finset R3)
  obtain ⟨Pcuts,pkeep⟩ := pc
  obtain ⟨fcuts,ftie⟩ := selection_planes JF
  let A := ofForms ((Scuts ∪ Qcuts) ∪ (Pcuts ∪ fcuts))
  have embed {U : Finset (R3 →ᵃ[ℝ] ℝ)} (h : U ⊆ (Scuts ∪ Qcuts) ∪ (Pcuts ∪ fcuts)) : U ⊆ A.forms :=
    fun _ hu => mem_ofForms (h hu)
  have hs := skeep A (embed (Finset.subset_union_left.trans Finset.subset_union_left))
  have hq : IsUnionOfCells A Q := fun x hx y hy => qkeep x hx y (fun L hL =>
    hy L (embed (Finset.subset_union_right.trans Finset.subset_union_left) hL))
  have pp := pkeep A (embed (Finset.subset_union_left.trans Finset.subset_union_right))
  have ties := ftie A (embed (Finset.subset_union_right.trans Finset.subset_union_right))
  let K := complex A (frontier E)
  let V := complex A W
  have hw : IsUnionOfCells A W := hs.inter hq
  have space : V.space = W := space_eq_of_cells (cmpS.isBounded.subset inter_subset_left) hw
  have vi : InjOn g V.space := space.symm ▸ G.injective.comp_injOn (inj.mono (inter_subset_left : W ⊆ _))
  have gc : ContinuousOn g W := G.continuous.comp_continuousOn (cont.mono inter_subset_left)
  have aff (s : Finset R3) (h : s ∈ V.faces) : ∃ L : R3 →ᵃ[ℝ] R3, EqOn g L (convexHull ℝ (s : Set R3)) := by
    obtain ⟨x,hx,ss⟩ := hull_subset_cell_of_face h
    obtain ⟨L,_,eq⟩ := formula_on_selection_cell (isClosed_frontier.inter cc.isClosed) g gc JF
      (fun y hy => (hN (hsub hy.2) hy.1).1) A hw ties x hx
    exact ⟨L,eq.mono ss⟩
  obtain ⟨J,jspace,faces⟩ := embedded_mesh_image V g vi aff
  have capture {s : Finset R3} (hf : s ∈ K.faces) (ps : p ∈ s) : s ∈ V.faces := by
    obtain ⟨x,hx,bounds⟩ := hf.2.2
    have lim := closed_cell_subset_closure A x (bounds ps)
    obtain ⟨y,hyi,hy⟩ := mem_closure_iff.mp lim _ isOpen_interior pi
    have inQ : x ∈ Q := hq y (interior_subset hyi) ((Dc_eq_of_mem_Cc hy).symm ▸ self_mem_Dc x)
    exact ⟨hf.1,hf.2.1,x,⟨hx,inQ⟩,bounds⟩
  obtain ⟨n,hn,v,iv,vne,fan⟩ := boundary_vertex_cycle reg K (faces_finite _ _)
    (space_eq_of_cells cmpS.isBounded hs) p (vertex_of_point_cell hp pp)
  have patch (i : Fin n) := capture (fan i) (by simp)
  have vw (i : Fin n) : v i ∈ W := space ▸ V.convexHull_subset_space (patch i)
    (subset_convexHull ℝ _ (by simp))
  have gv : Injective (g ∘ v) := fun i j he => iv (inj (vw i).1 (vw j).1 (G.injective he))
  have above (i : Fin n) : 0 < g (v i) 2 :=
    (hN (hsub (vw i).2) (vw i).1).2 (fun he => vne i (inj (vw i).1 hp he))
  have triangle (i : Fin n) : ({0,g (v i),g (v ⟨(i.val+1)%n,Nat.mod_lt _ (by omega)⟩)} : Finset R3) ∈ J.faces := by
    have gp : g p = 0 := zero
    simpa only [Finset.image_insert,Finset.image_singleton,gp] using faces _ (patch i)
  obtain ⟨v',_,ha,hs',hnon,b,hb,cone⟩ := polygon_of_triangle_cycle J hn (g ∘ v) gv above triangle
  let curve : Moise.PolygonalCircle := ⟨n,hn,v',ha,hs',hnon⟩
  have j0 : (0 : R3) ∈ J.space := jspace ▸ (show g p = 0 from zero) ▸ mem_image_of_mem g (space.symm ▸ pw)
  obtain ⟨k,kpl,k0,near⟩ := disk_of_polygon_cone curve j0 hb cone
  apply planeGerm_of_model_disk (k.trans G.symm) (kpl.trans hG.symm)
  · change G.symm (k 0) = f p
    rw [k0,← zero,G.symm_apply_apply]
  · filter_upwards [near] with w he
    obtain ⟨x,hx,eq⟩ := jspace ▸ he
    change G.symm (k (w,0)) ∈ Z
    rw [← eq,show g x = G (f x) from rfl,G.symm_apply_apply]
    exact sub ⟨x,(space ▸ hx : x ∈ W).1,rfl⟩

end Submission.Obl.Piccirillo__extendProperDiskAcrossCutBall
