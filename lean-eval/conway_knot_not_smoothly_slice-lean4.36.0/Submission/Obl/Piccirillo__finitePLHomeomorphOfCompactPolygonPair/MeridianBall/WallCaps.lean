-- Adapted from this LOT tree, o156 (x0398, x0441), d1a9055, Submission/Obl/Piccirillo__plDiskSpanningTetrahedronMeridian/WallCaps.lean.
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.MeridianBall.WallDisk
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.MeridianBall.CapDepth
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.SphereDisks

open Set Function Topology LeanEval.KnotTheory
open Submission.Lib.PolyhedralPairs
open Submission.Obl.Piccirillo__collarTriangulatedRegion
open Submission.Obl.Piccirillo__collarTriangulatedRegion.Moise (PolygonalCircle)
open Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.MeridianBall

noncomputable section

/-- Extend a finite-affine parametrization of one planar polygonal rim by another. -/
theorem mark_polygon_to_polygon (J K : PolygonalCircle) (v : ModelPlane → ModelPlane)
    (hc : ContinuousOn v J.carrier) (hi : InjOn v J.carrier) (hm : v '' J.carrier = K.carrier)
    (F : Finset (ModelPlane →ᵃ[ℝ] ModelPlane)) (hf : ∀ x ∈ J.carrier, ∃ A ∈ F, v x = A x) :
    ∃ c : J.closedRegion ≃ₜ K.closedRegion, ChartFormulas c ∧ ChartFormulas c.symm ∧
      (∀ x : J.closedRegion, x.val ∈ J.carrier → (c x).val = v x.val) ∧
      ∀ x : J.closedRegion, x.val ∈ J.interiorRegion → (c x).val ∈ K.interiorRegion := by
  classical
  obtain ⟨g,hg,⟨T,hT,hC,hR⟩,_⟩ := K.polygonal_schoenflies_rel univ isOpen_univ (subset_univ _)
  obtain ⟨G,hG⟩ := hg.forward
  have hr : (g ∘ v) '' J.carrier = frontier T := by rw [image_comp,hm,hC]
  obtain ⟨d,hd,df,di⟩ := mark_plane_polygon J hT (g ∘ v) (g.continuous.comp_continuousOn hc)
    (g.injective.injOn.comp hi (mapsTo_univ ..)) hr (Finset.image₂ AffineMap.comp G F) (by
      intro x hx
      obtain ⟨L,hL,hl⟩ := hf x hx
      obtain ⟨A,hA,ha⟩ := hG (v x)
      exact ⟨A.comp L,Finset.mem_image₂.mpr ⟨A,hA,L,hL,rfl⟩,ha.trans (congrArg A hl)⟩)
  let m := (g.image K.closedRegion).trans (Homeomorph.setCongr hR)
  have mf : ChartFormulas m := .of_ambient hg.forward (fun _ => rfl)
  have mi : ChartFormulas m.symm := .of_ambient hg.backward (fun _ => rfl)
  let c := d.trans m.symm
  have rim (x : J.closedRegion) (hx : x.val ∈ J.carrier) : (c x).val = v x.val :=
    (congrArg g.symm (hd x hx)).trans (g.symm_apply_apply _)
  refine ⟨c,df.trans mi,mf.trans di,rim,fun x hx => ?_⟩
  have hmem : (c x).val ∈ K.interiorRegion ∪ K.carrier :=
    K.closedRegion_eq_union.subset (c x).2
  refine hmem.resolve_right (fun h => ?_)
  obtain ⟨y,hy,he⟩ := hm.symm ▸ h
  let y' : J.closedRegion := ⟨y,J.closedRegion_eq_union ▸ Or.inr hy⟩
  have eq : y' = x := c.injective (Subtype.ext ((rim y' hy).trans he))
  have hn : x.val ∈ J.carrierᶜ := J.interior_union_exterior ▸ Or.inl hx
  exact hn (eq ▸ hy : x.val ∈ J.carrier)

/-- Fill finitely many pairwise disjoint marked polygons in the boundary of a
tetrahedron by pairwise disjoint proper PL disks. All caps use one planar patch
on the sphere. Nested planar disks are placed at different collar depths. -/
theorem simultaneous_wall_caps {ι : Type*} [Fintype ι] (b : AffineBasis (Fin 4) ℝ R3)
    (J : ι → PolygonalCircle) (u : ι → ModelPlane → R3)
    (hu : ∀ i, ContinuousOn (u i) (J i).carrier) (hi : ∀ i, InjOn (u i) (J i).carrier)
    (hwall : (⋃ i, u i '' (J i).carrier) ⊂ frontier (solid b))
    (hdis : Pairwise fun i j => Disjoint (u i '' (J i).carrier) (u j '' (J j).carrier))
    (F : ι → Finset (ModelPlane →ᵃ[ℝ] R3))
    (hF : ∀ i x, x ∈ (J i).carrier → ∃ A ∈ F i, u i x = A x) :
    ∃ (P : ι → Set R3) (d : ∀ i, (J i).closedRegion ≃ₜ P i),
      (∀ i, ChartFormulas (d i)) ∧
      (∀ i (x : (J i).closedRegion), x.val ∈ (J i).carrier → (d i x).val = u i x.val) ∧
      (∀ i (x : (J i).closedRegion), x.val ∈ (J i).interiorRegion → (d i x).val ∈ interior (solid b)) ∧
      Pairwise fun i j => Disjoint (P i) (P j) := by
  classical
  obtain ⟨e,hs,hv⟩ := tetrahedron_convex_patch b
    (isCompact_iUnion (fun i => (J i).isCompact_carrier.image_of_continuousOn (hu i)))
    hwall.subset hwall.not_subset
  have hm (i : ι) : MapsTo (u i) (J i).carrier e.source := fun x hx =>
    hs (mem_iUnion.mpr ⟨i,mem_image_of_mem _ hx⟩)
  let v (i : ι) := e.toFun ∘ u i
  have vc i : ContinuousOn (v i) (J i).carrier := e.continuous_forward.comp_continuousOn (hu i)
  have vi i : InjOn (v i) (J i).carrier := e.toPartialEquiv.injOn.comp (hi i) (hm i)
  obtain ⟨G,hG⟩ := e.forward_formulas
  let A i := Finset.image₂ AffineMap.comp G (F i)
  have af i x (hx : x ∈ (J i).carrier) : ∃ L ∈ A i, v i x = L x := by
    obtain ⟨L,hL,hl⟩ := hF i x hx
    obtain ⟨M,hM,he⟩ := hG (u i x)
    exact ⟨M.comp L,Finset.mem_image₂.mpr ⟨M,hM,L,hL,rfl⟩,he.trans (congrArg M hl)⟩
  choose K him using fun i => polygon_image_of_formulas (J i) (vc i) (vi i) (A i) (af i)
  have hd : Pairwise fun i j => Disjoint (K i).carrier (K j).carrier := by
    intro i j hij
    rw [him i,him j]
    apply disjoint_left.mpr
    rintro z ⟨x,hx,rfl⟩ ⟨y,hy,he⟩
    have hxy : u j y = u i x := e.toPartialEquiv.injOn (hm j hy) (hm i hx) he
    exact disjoint_left.mp (hdis hij) (mem_image_of_mem _ hx) ⟨y,hy,hxy⟩
  have target (i : ι) : (K i).closedRegion ⊆ e.target :=
    compact_subset_convex_of_frontier (K i).isCompact_closedRegion hv (by
      rw [(K i).frontier_closedRegion,him i]
      exact image_subset_iff.mpr fun _ hx => e.map_source' (hm i hx))
  choose c cf _ cr ci using fun i => mark_polygon_to_polygon (J i) (K i) (v i)
    (vc i) (vi i) (him i).symm (A i) (af i)
  obtain ⟨depth,dc,dr,dp,dd⟩ := disjoint_polygon_depths K hd
  let z (i : ι) (x : ModelPlane) := (e.invFun x,depth i x)
  let cap (i : ι) := wallCollar b ∘ z i
  have zmem i {x} (hx : x ∈ (K i).closedRegion) : z i x ∈ frontier (solid b) ×ˢ Icc 0 (1/8 : ℝ) :=
    ⟨e.source_subset (e.map_target' (target i hx)),dr i x⟩
  have cc i : Continuous (cap i) :=
    (continuous_wallCollar b).comp (e.continuous_backward.prodMk (dc i).1)
  have cF i : Formulas (cap i) :=
    (formulas_wallCollar b).comp (e.backward_formulas.pair (dc i).2)
  have eq_coords {i j} {x y} (hx : x ∈ (K i).closedRegion) (hy : y ∈ (K j).closedRegion)
      (h : cap i x = cap j y) : x = y ∧ depth i x = depth j y := by
    have E := injOn_wallCollar b (zmem i hx) (zmem j hy) h
    exact ⟨(e.right_inv' (target i hx)).symm.trans
      ((congrArg e.toFun (congrArg Prod.fst E)).trans (e.right_inv' (target j hy))),congrArg Prod.snd E⟩
  let P (i : ι) := cap i '' (K i).closedRegion
  let m (i : ι) : (K i).closedRegion ≃ₜ P i := compactImageChart (K i).isCompact_closedRegion
    (cap i) (cc i).continuousOn (fun _ hx _ hy he => (eq_coords hx hy he).1) rfl
  have mF i : ChartFormulas (m i) := .of_ambient (cF i) (fun _ => rfl)
  have wall (i : ι) {x} (hx : x ∈ (K i).closedRegion) : e.invFun x ∈ solid b :=
    ((finite_range b).isCompact_convexHull ℝ).isClosed.frontier_subset (zmem i hx).1
  refine ⟨P,fun i => (c i).trans (m i),fun i => (cf i).trans (mF i),?_,?_,?_⟩
  · intro i x hx
    let y := c i x
    have hy : y.val ∈ (K i).carrier := him i ▸ ⟨x.val,hx,(cr i x hx).symm⟩
    have hn : y.val ∉ (K i).interiorRegion := fun hyi =>
      (show y.val ∈ (K i).carrierᶜ from (K i).interior_union_exterior ▸ Or.inl hyi) hy
    have h0 : depth i y.val = 0 := le_antisymm (not_lt.mp (fun h => hn ((dp i y.val).mp h))) (dr i y.val).1
    change wallCollar b (e.invFun y.val,depth i y.val) = u i x.val
    rw [h0,wallCollar_zero b (wall i y.2)]
    exact (congrArg e.invFun (cr i x hx)).trans (e.left_inv' (hm i hx))
  · intro i x hx
    exact wallCollar_interior b (wall i (c i x).2)
      ⟨(dp i _).mpr (ci i x hx),(dr i _).2⟩
  · intro i j hij
    apply disjoint_left.mpr
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,he⟩
    obtain ⟨rfl,hd'⟩ := eq_coords hy hx he
    exact dd i j hij _ ⟨hx,hy⟩ hd'.symm

end
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.MeridianBall
