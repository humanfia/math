-- From this LOT tree, o157/x0400 at aaf2016, Submission/Obl/Piccirillo__extendProperDiskAcrossCutBall/LocalFrontier.lean.
-- Adapted from o150, session x0355, commit 4210663, Submission/Obl/Piccirillo__straightenTriangleRelativeToRim/LocalFrontier.lean.
import Submission.Lib.PolyhedralRegions
import Submission.Obl.Piccirillo__collarTriangulatedRegion.Flatten

open Set Filter Topology Geometry LeanEval.KnotTheory
open Submission.Lib.AffineArrangement Submission.Lib.PolyhedralRegions
open Submission.Obl.Piccirillo__collarTriangulatedRegion

namespace Submission.Obl.Piccirillo__extendProperDiskAcrossCutBall

private theorem closure_cells {T : Arrangement} {V : Set R3}
    (h : ∀ x ∈ V, Cc T x ⊆ V) : IsUnionOfCells T (closure V) := by
  classical
  have hc (x : R3) : IsClosed (Dc T x) := by
    let I := {φ : T.forms // 0 ≤ φ.val x}
    have eq : Dc T x = ⋂ φ : I, {y | 0 ≤ φ.val.val y} := by
      ext y
      exact ⟨fun hy => mem_iInter.mpr fun φ => hy _ φ.val.2 φ.2,
        fun hy φ hφ hx => (mem_iInter.mp hy ⟨⟨φ,hφ⟩,hx⟩ : _)⟩
    rw [eq]
    exact isClosed_iInter fun φ => isClosed_le continuous_const φ.val.val.continuous_of_finiteDimensional
  let J := B T ∩ V
  have fj : J.Finite := finite_B.subset inter_subset_left
  let W := ⋃ x ∈ J, Dc T x
  have cw : IsClosed W := fj.isClosed_biUnion fun i _ => hc i
  have vw : V ⊆ W := by
    intro y hy
    change y ∈ ⋃ x ∈ J, Dc T x
    refine mem_iUnion₂.mpr ⟨rep T y,⟨rep_mem_B y,h y hy (rep_mem_Cc y)⟩,?_⟩
    rw [Dc_eq_of_mem_Cc (rep_mem_Cc y)]
    exact self_mem_Dc y
  have wv : W ⊆ closure V := iUnion₂_subset fun x (hx : x ∈ J) =>
    (closed_cell_subset_closure T x).trans (closure_mono (h x hx.2))
  have eq : closure V = W := Subset.antisymm (closure_minimal vw cw) wv
  rw [eq]
  intro x hx y hy
  obtain ⟨j,hj,hxj⟩ := mem_iUnion₂.mp hx
  exact mem_iUnion₂.mpr ⟨j,hj,Dc_subset_of_mem_Dc hxj hy⟩

/-- Use local cuts for a frontier to mesh a compact regular closed region that
agrees with the original region on the interior of a box about the marked point. -/
private theorem mesh_frontier_locally {E S : Set R3} {p : R3}
    (hr : closure (interior E) = E) (hc : HasCutPlanes S)
    (agree : ∀ᶠ x in 𝓝 p, x ∈ frontier E ↔ x ∈ S) :
    ∃ (D : Set R3) (K : SimplicialComplex ℝ R3), closure (interior D) = D ∧ K.faces.Finite ∧
      K.space = frontier D ∧ ∀ᶠ x in 𝓝 p, x ∈ frontier D ↔ x ∈ frontier E := by
  classical
  obtain ⟨N,hNS,ho,hp⟩ := _root_.mem_nhds_iff.mp agree
  obtain ⟨C,r,_,hin,hsub,hcomp,_,_⟩ := Submission.Lib.CubicalNeighborhood.exists_boxRegion
    (isCompact_singleton (x := p)) ho (singleton_subset_iff.mpr hp)
  let Q := Submission.Lib.CubicalNeighborhood.boxRegion C r
  obtain ⟨F,hQ,hFQ⟩ := Submission.Lib.CubicalNeighborhood.boxRegion_cuts C r
  obtain ⟨G,hS⟩ := hc
  let T := ofForms (F ∪ G)
  have hQ' : IsUnionOfCells T Q := fun x hx y hy => hQ x hx y
    (fun L hL => hy L (mem_ofForms (Finset.mem_union_left _ hL)))
  have hFQ' : IsUnionOfCells T (frontier Q) := fun x hx y hy => hFQ x hx y
    (fun L hL => hy L (mem_ofForms (Finset.mem_union_left _ hL)))
  have hS' := hS T (fun _ hL => mem_ofForms (Finset.mem_union_right _ hL))
  have hdE : IsClosed E := hr ▸ isClosed_closure
  let V := interior Q ∩ interior E
  have hV : ∀ x ∈ V, Cc T x ⊆ V := by
    intro x hx
    have hxy (y) (hy : y ∈ Cc T x) : x ∈ Dc T y := (Dc_eq_of_mem_Cc hy).symm ▸ self_mem_Dc x
    have inQ (y) (hy : y ∈ Cc T x) : y ∈ interior Q := by
      by_contra he
      have inq := hQ' x (interior_subset hx.1) (Cc_subset_Dc x hy)
      exact (hFQ' y ⟨subset_closure inq,he⟩ (hxy y hy)).2 hx.1
    have sub : Cc T x ⊆ interior E ∪ Eᶜ := by
      intro y hy
      by_cases he : y ∈ E
      · left
        by_contra hni
        have ys := (hNS (hsub (interior_subset (inQ y hy)))).mp ⟨subset_closure he,hni⟩
        have xs := hS' y ys (hxy y hy)
        exact ((hNS (hsub (interior_subset hx.1))).mpr xs).2 hx.2
      · exact Or.inr he
    rcases (convex_open_cell T x).isPreconnected.subset_or_subset isOpen_interior hdE.isOpen_compl
        (disjoint_compl_right.mono_left interior_subset) sub with all | none
    · exact fun y hy => ⟨inQ y hy,all hy⟩
    · exact (none (self_mem_Cc x) (interior_subset hx.2)).elim
  let D := closure V
  have hD : IsUnionOfCells T D := closure_cells hV
  have hDc : IsUnionOfCells T (closure Dᶜ) := closure_cells (fun x hx y hy h => hx
    (hD y h ((Dc_eq_of_mem_Cc hy).symm ▸ self_mem_Dc x)))
  have hfront : IsUnionOfCells T (frontier D) := by
    rw [frontier_eq_closure_inter_closure, show closure D = D from closure_closure]
    exact hD.inter hDc
  have dQ : D ⊆ Q := closure_minimal (inter_subset_left.trans interior_subset) hcomp.isClosed
  have dE : D ⊆ E := closure_minimal (inter_subset_right.trans interior_subset) hdE
  have vD : V ⊆ interior D := interior_maximal subset_closure (isOpen_interior.inter isOpen_interior)
  have rg : closure (interior D) = D := Subset.antisymm isClosed_closure.closure_interior_subset
    (closure_mono vD)
  have cmp : IsCompact D := hcomp.of_isClosed_subset isClosed_closure dQ
  refine ⟨D,complex T (frontier D),rg,faces_finite _ _,(triangulate_closed_region cmp hfront).2.1,?_⟩
  have hpin : p ∈ interior Q := hin (mem_singleton p)
  filter_upwards [isOpen_interior.mem_nhds hpin] with x hx
  rw [(isClosed_closure (s := V)).frontier_eq,hdE.frontier_eq]
  constructor
  · exact fun h => ⟨dE h.1,fun hi => h.2 (vD ⟨hx,hi⟩)⟩
  · exact fun h => ⟨isOpen_interior.inter_closure ⟨hx,hr.symm ▸ h.1⟩,fun hi => h.2 (interior_mono dE hi)⟩

/-- Finite affine cuts on just one frontier patch suffice for an ambient PL plane
chart at the center of the patch. The rest of the surface can be nonpolyhedral. -/
theorem planeGerm_of_local_cuts {E S : Set R3} [ChartedSpace ModelPlane (frontier E)]
    {p : R3} (hp : p ∈ frontier E) (hr : closure (interior E) = E)
    (hc : HasCutPlanes S) (agree : ∀ᶠ x in 𝓝 p, x ∈ frontier E ↔ x ∈ S) :
    PlaneGerm (frontier E) p := by
  obtain ⟨D,B,hD,hB,hBD,loc⟩ := mesh_frontier_locally hr hc agree
  have hpD : p ∈ frontier D := loc.self_of_nhds.mpr hp
  obtain ⟨G,K,zero,hG,hI,hK,hKD,hv,above⟩ :=
    VertexShear.positive_frontier_chart hD B hB hBD p hpD
  have reg : closure (interior (G '' D)) = G '' D := by
    rw [← G.image_interior,← G.image_closure,hD]
  obtain ⟨n,hn,v,hi,hne,faces⟩ := boundary_vertex_cycle reg K hK hKD 0 hv
  obtain ⟨q,_,ha,hs,hnon,r,hrpos,cone⟩ := polygon_of_triangle_cycle K hn v hi
    (fun i => above _ (faces i) (by simp) _ (by simp) (hne i)) faces
  let J : Moise.PolygonalCircle := ⟨n,hn,q,ha,hs,hnon⟩
  have space := hKD.trans (G.image_frontier D).symm
  obtain ⟨k,hk,h0,plane⟩ := disk_of_polygon_cone J (space.symm ▸ ⟨p,hpD,zero⟩) hrpos cone
  let a := k.trans G.symm
  have a0 : a 0 = p := by change G.symm (k 0) = p; rw [h0,← zero,G.symm_apply_apply]
  apply planeGerm_of_model_disk a (hk.trans (AffineCharts.symm ⟨hG,hI⟩)) a0
  have lim : Tendsto (fun w : ModelPlane => a (w,0)) (𝓝 0) (𝓝 p) :=
    a0 ▸ (a.continuous.comp (continuous_id.prodMk continuous_const)).continuousAt
  filter_upwards [lim loc,plane] with w hloc hw
  apply hloc.mp
  obtain ⟨x,hx,hxw⟩ := space ▸ hw
  change G.symm (k (w,0)) ∈ frontier D
  rwa [← hxw,G.symm_apply_apply]

end Submission.Obl.Piccirillo__extendProperDiskAcrossCutBall
