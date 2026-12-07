-- Adapted from this LOT tree, o156 (x0398, x0441), d1a9055, Submission/Obl/Piccirillo__plDiskSpanningTetrahedronMeridian/Exterior.lean.
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.MeridianBall.CapDepth
import Mathlib.Analysis.Convex.GaugeRescale

open Set Function Metric
open Submission.Obl.Piccirillo__collarTriangulatedRegion
open Submission.Obl.Piccirillo__collarTriangulatedRegion.Moise (PolygonalCircle)
open Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.MeridianBall

noncomputable section

/-- A closed subset of an open connected region can be removed if it has
an open neighborhood whose part outside the subset is connected. -/
private theorem remove_with_shell {E : Type*} [TopologicalSpace E] {X K W : Set E}
    (ox : IsOpen X) (cx : IsPreconnected X) (ck : IsClosed K)
    (ow : IsOpen W) (kw : K ⊆ W) (wx : W ⊆ X) (shell : IsPreconnected (W \ K)) :
    IsPreconnected (X \ K) := by
  intro U V ou ov cover nu nv
  by_contra hd
  let A := (X \ K) ∩ U
  let B := (X \ K) ∩ V
  have oa : IsOpen A := (ox.sdiff ck).inter ou
  have ob : IsOpen B := (ox.sdiff ck).inter ov
  have dis : Disjoint A B := disjoint_left.mpr fun x hx hy => hd ⟨x,hx.1,hx.2,hy.2⟩
  have cov : X \ K ⊆ A ∪ B := fun x hx => (cover hx).elim
    (fun hu => Or.inl ⟨hx,hu⟩) (fun hv => Or.inr ⟨hx,hv⟩)
  have extend {C D : Set E} (oc : IsOpen C) (od : IsOpen D)
      (cd : Disjoint C D) (cc : X \ K ⊆ C ∪ D) (dX : D ⊆ X \ K)
      (nc : (X ∩ C).Nonempty) (nd : (X ∩ D).Nonempty) (one : W \ K ⊆ C) : False := by
    have cov' : X ⊆ (C ∪ W) ∪ D := by
      intro x hx
      by_cases hk : x ∈ K
      · exact Or.inl (Or.inr (kw hk))
      · exact (cc ⟨hx,hk⟩).elim (fun hc => Or.inl (Or.inl hc)) Or.inr
    obtain ⟨x,_,(hc|hw),hd'⟩ := cx (C ∪ W) D (oc.union ow) od cov'
      (nc.mono (inter_subset_inter_right _ subset_union_left)) nd
    · exact disjoint_left.mp cd hc hd'
    · exact disjoint_left.mp cd (one ⟨hw,(dX hd').2⟩) hd'
  have na : (X ∩ A).Nonempty := nu.imp fun _ h => ⟨h.1.1,h⟩
  have nb : (X ∩ B).Nonempty := nv.imp fun _ h => ⟨h.1.1,h⟩
  rcases shell.subset_or_subset oa ob dis ((sdiff_subset_sdiff_left wx).trans cov) with ha|hb
  · exact extend oa ob dis cov inter_subset_left na nb ha
  · exact extend ob oa dis.symm (cov.trans_eq (union_comm ..)) inter_subset_left nb na hb

private theorem annulus_preconnected (r : ℝ) :
    IsPreconnected (ball (0 : ModelPlane) r \ closedBall 0 1) := by
  let m (z : ℝ × ModelPlane) := z.1 • z.2
  have eq : m '' (Ioo (1:ℝ) r ×ˢ sphere (0 : ModelPlane) 1) =
      ball 0 r \ closedBall 0 1 := by
    ext x
    constructor
    · rintro ⟨⟨s,z⟩,⟨hs,hz⟩,rfl⟩
      have hz' := mem_sphere_zero_iff_norm.mp hz
      have en : ‖m (s,z)‖ = s := by simp [m,norm_smul,hz',abs_of_pos (zero_lt_one.trans hs.1)]
      exact ⟨mem_ball_zero_iff.mpr (en.trans_lt hs.2),fun h => hs.1.not_ge (en.symm.le.trans (mem_closedBall_zero_iff.mp h))⟩
    · intro hx
      have hn : 1 < ‖x‖ := lt_of_not_ge (fun hn => hx.2 (mem_closedBall_zero_iff.mpr hn))
      have hp := zero_lt_one.trans hn
      refine ⟨(‖x‖,‖x‖⁻¹ • x),⟨⟨hn,mem_ball_zero_iff.mp hx.1⟩,mem_sphere_zero_iff_norm.mpr ?_⟩,?_⟩
      · simp [norm_smul,hp.ne']
      · simp [m,smul_smul,hp.ne']
  rw [← eq]
  have hs := isPreconnected_sphere (Module.one_lt_rank_of_one_lt_finrank (by simp : 1 < Module.finrank ℝ ModelPlane))
    (0:ModelPlane) (1:ℝ)
  exact (isPreconnected_Ioo.prod hs).image m (continuous_fst.smul continuous_snd).continuousOn

/-- Removing one polygonal closed disk from an open connected planar set
containing the entire disk preserves connectivity of the complement. -/
theorem polygon_excision {X : Set ModelPlane} (ox : IsOpen X) (cx : IsPreconnected X)
    (J : PolygonalCircle) (jx : J.closedRegion ⊆ X) : IsPreconnected (X \ J.closedRegion) := by
  obtain ⟨g,_,⟨T,hT,_,hR⟩,_⟩ := J.polygonal_schoenflies_rel univ isOpen_univ (subset_univ _)
  obtain ⟨e,_,hc,_⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall
    hT.convex hT.infinite_interior.nonempty hT.isCompact.isBounded
  rw [hT.isCompact.isClosed.closure_eq] at hc
  let k := g.trans e
  have target : k '' J.closedRegion = closedBall 0 1 := by
    change (e ∘ g) '' J.closedRegion = _
    rw [image_comp,hR,hc]
  have hx : closedBall (0:ModelPlane) 1 ⊆ k '' X := target.symm.subset.trans (image_mono jx)
  obtain ⟨δ,δp,hδ⟩ := (isCompact_closedBall (0:ModelPlane) 1).exists_thickening_subset_open (k.isOpenMap _ ox) hx
  rw [thickening_closedBall δp zero_le_one] at hδ
  let W := k ⁻¹' ball 0 (δ+1)
  have wb : k ⁻¹' closedBall 0 1 = J.closedRegion := by rw [← target,k.injective.preimage_image]
  have ow : IsOpen W := isOpen_ball.preimage k.continuous
  have kw : J.closedRegion ⊆ W := by
    intro x hx
    have kx : k x ∈ closedBall 0 1 := target.subset (mem_image_of_mem k hx)
    change k x ∈ ball (0 : ModelPlane) (δ+1)
    exact mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp kx).trans_lt (by linarith))
  have wx : W ⊆ X := by
    intro x hx
    have hm : k x ∈ k '' X := hδ hx
    exact k.injective.mem_set_image.mp hm
  apply remove_with_shell (X := X) (K := J.closedRegion) (W := W) ox cx J.isCompact_closedRegion.isClosed ow kw wx
  have hp := (annulus_preconnected (δ+1)).image k.symm k.symm.continuous.continuousOn
  change IsPreconnected (k.toEquiv.symm '' (ball 0 (δ+1) \ closedBall 0 1)) at hp
  rw [k.toEquiv.image_symm_eq_preimage,preimage_sdiff] at hp
  change IsPreconnected (W \ (k ⁻¹' closedBall 0 1)) at hp
  rw [wb] at hp
  exact hp

/-- The strict exterior of finitely many pairwise disjoint polygonal disks
is connected. -/
theorem exterior_polygon_family {ι : Type*} [Fintype ι] (J : ι → PolygonalCircle)
    (hd : Pairwise fun i j => Disjoint (J i).closedRegion (J j).closedRegion) :
    IsPreconnected (⋃ i, (J i).closedRegion)ᶜ := by
  classical
  have ind (s : Finset ι) : IsPreconnected (⋃ i ∈ s, (J i).closedRegion)ᶜ := by
    induction s using Finset.induction_on with
    | empty => simpa using (isPreconnected_univ : IsPreconnected (univ : Set ModelPlane))
    | insert i s hi ih =>
      let X := (⋃ j ∈ s, (J j).closedRegion)ᶜ
      have ox : IsOpen X := (s.finite_toSet.isClosed_biUnion (fun j _ => (J j).isCompact_closedRegion.isClosed)).isOpen_compl
      have hs : (J i).closedRegion ⊆ X := by
        intro x hx h
        obtain ⟨j,hj,hm⟩ := mem_iUnion₂.mp h
        exact disjoint_left.mp (hd (i := i) (j := j) (fun e => hi (e.symm ▸ hj))) hx hm
      have h := polygon_excision ox ih (J i) hs
      simpa [X,compl_union,Set.sdiff_eq,inter_comm] using h
  simpa using ind Finset.univ

end
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.MeridianBall
