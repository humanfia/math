-- Adapted from this LOT tree, o156 (x0398, x0441), d1a9055, Submission/Obl/Piccirillo__plDiskSpanningTetrahedronMeridian/BallCaps.lean.
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.MeridianBall.BallDepth
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.EmbeddedDisk
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.MarkedSurface

open Set Function Topology Metric LeanEval.KnotTheory
open Submission.Lib.PolyhedralPairs
open Submission.Obl.Piccirillo__collarTriangulatedRegion
open Submission.Obl.Piccirillo__collarTriangulatedRegion.Moise (PolygonalCircle)
open Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.MeridianBall

noncomputable section

private theorem loops_miss_sphere {ι : Type*} [Fintype ι] (b : AffineBasis (Fin 4) ℝ R3)
    (J : ι → PolygonalCircle) (u : ι → ModelPlane → R3)
    (uc : ∀ i, ContinuousOn (u i) (J i).carrier) (ui : ∀ i, InjOn (u i) (J i).carrier)
    (within : ∀ i, MapsTo (u i) (J i).carrier (frontier (solid b)))
    (dis : Pairwise fun i j => Disjoint (u i '' (J i).carrier) (u j '' (J j).carrier)) :
    (⋃ i, u i '' (J i).carrier) ⊂ frontier (solid b) := by
  classical
  let S := frontier (solid b)
  let L i := u i '' (J i).carrier
  have hL (i) : IsCompact (L i) := (J i).isCompact_carrier.image_of_continuousOn (uc i)
  have hsub : (⋃ i, L i) ⊆ S := iUnion_subset fun i => image_subset_iff.mpr (within i)
  refine ssubset_iff_subset_not_subset.mpr ⟨hsub,?_⟩
  intro cov
  obtain ⟨g,_,_,hsphere⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall
    (convex_convexHull ℝ (range b)) ⟨_,b.centroid_mem_interior_convexHull⟩ ((finite_range b).isCompact_convexHull ℝ).isBounded
  have sc : IsConnected S := by
    have hc := isConnected_sphere (Module.one_lt_rank_of_one_lt_finrank (by simp : 1 < Module.finrank ℝ R3))
      (0:R3) (zero_le_one)
    have e : g.symm '' sphere 0 1 = S := hsphere ▸ g.toEquiv.symm_image_image S
    exact e ▸ hc.image g.symm g.symm.continuous.continuousOn
  obtain ⟨z,hz⟩ := sc.nonempty
  obtain ⟨i,hiz⟩ := mem_iUnion.mp (cov hz)
  have full : L i = S := by
    refine (image_subset_iff.mpr (within i)).antisymm ?_
    let other := ⋃ j : {j : ι // j ≠ i}, L j.val
    have cl : IsClosed other := isClosed_iUnion_of_finite fun j => (hL j.val).isClosed
    have c : S ⊆ L i ∪ other := by
      intro x hx
      obtain ⟨j,hj⟩ := mem_iUnion.mp (cov hx)
      by_cases eq : j = i
      · exact Or.inl (eq ▸ hj)
      · exact Or.inr (mem_iUnion.mpr ⟨⟨j,eq⟩,hj⟩)
    intro x hx
    by_contra hn
    obtain ⟨y,_,hy,ho⟩ := isPreconnected_closed_iff.mp sc.isPreconnected _ _ (hL i).isClosed cl c
      ⟨z,hz,hiz⟩ ⟨x,hx,(c hx).resolve_left hn⟩
    obtain ⟨j,hj⟩ := mem_iUnion.mp ho
    exact disjoint_left.mp (dis j.2) hj hy
  let e := compactImageChart (J i).isCompact_carrier (u i) (uc i) (ui i) full
  let _ : CompactSpace S := isCompact_iff_compactSpace.mp (full ▸ hL i)
  let _ : Nonempty S := sc.nonempty.to_subtype
  let _ : ChartedSpace ModelPlane S := (charted_tetrahedron_boundary b).some
  exact compact_surface_no_plane (Subtype.val ∘ e.symm) (continuous_subtype_val.comp e.symm.continuous)
    (Subtype.val_injective.comp e.symm.injective)

/-- Disjoint compact PL disks capping finitely many marked rims on the
boundary of an intrinsically parametrized PL ball in three-space. -/
theorem simultaneous_ball_caps {ι : Type*} [Fintype ι] (b : AffineBasis (Fin 4) ℝ R3)
    {N : Set R3} (q : solid b ≃ₜ N) (qf : ChartFormulas q) (J : ι → PolygonalCircle)
    (u : ι → ModelPlane → R3) (uc : ∀ i, ContinuousOn (u i) (J i).carrier)
    (ui : ∀ i, InjOn (u i) (J i).carrier)
    (wall : ∀ i, MapsTo (u i) (J i).carrier (frontier N))
    (dis : Pairwise fun i j => Disjoint (u i '' (J i).carrier) (u j '' (J j).carrier))
    (F : ι → Finset (ModelPlane →ᵃ[ℝ] R3)) (hF : ∀ i x, x ∈ (J i).carrier → ∃ A ∈ F i, u i x = A x) :
    ∃ (P : ι → Set R3) (d : ∀ i, (J i).closedRegion ≃ₜ P i),
      (∀ i, ChartFormulas (d i)) ∧ (∀ i, P i ⊆ N) ∧
      (∀ i (x : (J i).closedRegion), x.val ∈ (J i).carrier → (d i x).val = u i x.val) ∧
      (∀ i (x : (J i).closedRegion), x.val ∈ (J i).interiorRegion → (d i x).val ∈ interior N) ∧
      Pairwise fun i j => Disjoint (P i) (P j) := by
  classical
  have cs := (finite_range b).isCompact_convexHull ℝ
  let _ : CompactSpace (solid b) := isCompact_iff_compactSpace.mp cs
  have cn := isCompact_iff_compactSpace.mpr q.compactSpace
  obtain ⟨f,hf⟩ := Slicing.extend_surface_chart cs.isClosed q
  obtain ⟨g,hg⟩ := Slicing.extend_surface_chart cn.isClosed q.symm
  have fi : InjOn f (solid b) := fun x hx y hy eq => congrArg Subtype.val (q.injective
    (Subtype.ext ((hf ⟨x,hx⟩).symm.trans (eq.trans (hf ⟨y,hy⟩)))))
  have gi : InjOn g N := fun x hx y hy eq => congrArg Subtype.val (q.symm.injective
    (Subtype.ext ((hg ⟨x,hx⟩).symm.trans (eq.trans (hg ⟨y,hy⟩)))))
  have un (i : ι) : MapsTo (u i) (J i).carrier N := (wall i).mono_right cn.isClosed.frontier_subset
  let v i := g ∘ u i
  have vc i : ContinuousOn (v i) (J i).carrier := g.continuous.comp_continuousOn (uc i)
  have vi i : InjOn (v i) (J i).carrier := gi.comp (ui i) (un i)
  have vw i : MapsTo (v i) (J i).carrier (frontier (solid b)) := by
    intro x hx
    let y : frontier N := ⟨u i x,wall i hx⟩
    change g (u i x) ∈ frontier (solid b)
    rw [hg ⟨_,un i hx⟩]
    exact ((onFrontier cn.isClosed cs.isClosed q.symm) y).2
  have vd : Pairwise fun i j => Disjoint (v i '' (J i).carrier) (v j '' (J j).carrier) := by
    intro i j hij
    apply disjoint_left.mpr
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,eq⟩
    exact disjoint_left.mp (dis hij) (mem_image_of_mem _ hx) ⟨y,hy,gi (un j hy) (un i hx) eq⟩
  obtain ⟨A,hA⟩ := inverse_ball_chart_formulas b q qf
  obtain ⟨Q,c,cf,cr,ci,cd⟩ := simultaneous_wall_caps b J v vc vi (loops_miss_sphere b J v vc vi vw vd)
    vd (fun i => Finset.image₂ AffineMap.comp A (F i)) (by
      intro i x hx
      obtain ⟨a,ha,ea⟩ := hA ⟨_,un i hx⟩
      obtain ⟨l,hl,el⟩ := hF i x hx
      exact ⟨a.comp l,Finset.mem_image₂.mpr ⟨a,ha,l,hl,rfl⟩,(hg ⟨_,un i hx⟩).trans (ea.trans (congrArg a el))⟩)
  have qs i : Q i ⊆ solid b := by
    intro y hy
    obtain ⟨x,eq⟩ := (c i).surjective ⟨y,hy⟩
    change (⟨y,hy⟩ : Q i).val ∈ solid b
    rw [← eq]
    rcases (J i).closedRegion_eq_union.subset x.2 with hin|hr
    · exact interior_subset (ci i x hin)
    · rw [cr i x hr]
      exact cs.isClosed.frontier_subset (vw i hr)
  have qc i : IsCompact (Q i) := by
    let _ : CompactSpace (J i).closedRegion := isCompact_iff_compactSpace.mp (J i).isCompact_closedRegion
    exact isCompact_iff_compactSpace.mpr (c i).compactSpace
  let d i := compactImageChart (qc i) f f.continuous.continuousOn (fi.mono (qs i)) rfl
  have df i : ChartFormulas (d i) := by
    obtain ⟨G,hG⟩ := qf
    refine ⟨G,fun x => ?_⟩
    obtain ⟨l,hl,eq⟩ := hG ⟨_,qs i x.2⟩
    exact ⟨l,hl,(hf ⟨_,qs i x.2⟩).trans eq⟩
  refine ⟨fun i => f '' Q i,fun i => (c i).trans (d i),fun i => (cf i).trans (df i),?_,?_,?_,?_⟩
  · rintro i _ ⟨y,hy,rfl⟩
    rw [hf ⟨_,qs i hy⟩]
    exact (q ⟨_,qs i hy⟩).2
  · intro i x hx
    change f (c i x).val = _
    rw [cr i x hx]
    change f (g (u i x.val)) = _
    rw [hg ⟨_,un i hx⟩,hf (q.symm ⟨_,un i hx⟩),q.apply_symm_apply]
  · intro i x hx
    change f (c i x).val ∈ interior N
    rw [hf ⟨_,qs i (c i x).2⟩]
    exact map_interior q _ (ci i x hx)
  · intro i j hij
    apply disjoint_left.mpr
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,eq⟩
    exact disjoint_left.mp (cd hij) hx (fi (qs j hy) (qs i hx) eq ▸ hy)

end
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.MeridianBall
