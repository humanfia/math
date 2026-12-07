-- Adapted from this LOT tree, o154/x0444 at 7c84fb99dc, Submission/Obl/Piccirillo__approximateEdgeTubeRelativeToCaps/AffinePoleMotion.lean.
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.EdgeTube.KinkRemoval

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.EdgeTube

open Set Metric Filter LeanEval.KnotTheory
open scoped Topology
open Submission.Lib.PolyhedralRegions
open Submission.Obl.Piccirillo__collarTriangulatedRegion
open Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage (compact_inside_tetrahedron extend_level_motion)

private theorem polytope_in_germ {x : R3} {V : Set R3} (hx : V ∈ 𝓝 x) :
    ∃ F : Finset R3, x ∈ interior (convexHull ℝ (F : Set R3)) ∧ convexHull ℝ (F : Set R3) ⊆ V := by
  classical
  obtain ⟨b,inside,sub⟩ := exists_mem_interior_convexHull_affineBasis hx
  exact ⟨Finset.univ.image b,by simpa using inside,by simpa using sub⟩

set_option maxHeartbeats 185000 in
/-- A path of affine equivalences fixing the segment pointwise gives an
ambient PL change agreeing with its final affine map near the first pole and
with the identity near the second. -/
theorem affine_motion_at_pole (a b : R3) (ne : a ≠ b) (L : unitInterval → R3 ≃ᵃ[ℝ] R3)
    (continuous : Continuous (fun z : unitInterval × R3 => L z.1 z.2))
    (start : ∀ x, L 0 x = x) (axis : ∀ t, EqOn (L t) id (segment ℝ a b)) :
    ∃ G : R3 ≃ₜ R3, AffineCharts G ∧ EqOn G id (segment ℝ a b) ∧
      ⇑G =ᶠ[𝓝 a] ⇑(L 1) ∧ ⇑G =ᶠ[𝓝 b] id := by
  classical
  let r := dist a b / 3
  have hr : 0 < r := div_pos (dist_pos.mpr ne) (by norm_num)
  have dis : Disjoint (ball a r) (ball b r) := ball_disjoint_ball (by dsimp [r]; linarith [show 0 ≤ dist a b from dist_nonneg])
  obtain ⟨T₀,U,_,oU,all,ax,near⟩ := generalized_tube_lemma (isCompact_univ (X := unitInterval))
    (isCompact_singleton (x := a)) (isOpen_ball.preimage continuous (t := ball a r)) (by
      rintro ⟨t,x⟩ ⟨_,hx⟩
      have xa : x = a := hx
      subst x
      change L t a ∈ ball a r
      rw [axis t (left_mem_segment ..),id_eq]
      exact mem_ball_self hr)
  obtain ⟨A,aA,AU⟩ := polytope_in_germ (oU.mem_nhds (ax (mem_singleton a)))
  obtain ⟨B,bB,Bb⟩ := polytope_in_germ (ball_mem_nhds b hr)
  let C := convexHull ℝ (A : Set R3)
  let K := segment ℝ a b ∪ convexHull ℝ (B : Set R3)
  have cK : IsCompact K := by
    apply IsCompact.union _ (B.finite_toSet.isCompact_convexHull ℝ)
    rw [segment_eq_image_lineMap]
    exact isCompact_Icc.image (AffineMap.lineMap (k := ℝ) a b).continuous_of_finiteDimensional
  have cutsK : HasCutPlanes K := (segment_cut_planes a b).union (cuts_convexHull B)
  have images (t : unitInterval) {x : R3} (hx : x ∈ C) : L t x ∈ ball a r :=
    @near (t,x) ⟨@all t trivial,@AU x hx⟩
  have join (t u : unitInterval) {x : R3} (hx : x ∈ C) (hit : L t x ∈ K) : L t x = L u x := by
    rcases hit with onSeg | onB
    · have e : L t x = x := (L t).injective (axis t onSeg)
      exact e.trans (axis u (e ▸ onSeg)).symm
    · exact (Set.disjoint_left.mp dis (images t hx) (Bb onB)).elim
  let V : Bool → Set (R3 ⊕ R3)
    | false => Sum.inl '' K
    | true => Sum.inr '' C
  let e (t : unitInterval) : R3 ⊕ R3 → R3 := Sum.elim id (L t)
  let S := ⋃ i, V i
  have left (x : R3) : Sum.inl x ∈ S ↔ x ∈ K := by simp [S,V,Bool.exists_bool]
  have right (x : R3) : Sum.inr x ∈ S ↔ x ∈ C := by simp [S,V,Bool.exists_bool]
  have cC : IsCompact C := A.finite_toSet.isCompact_convexHull ℝ
  obtain ⟨T,inside⟩ := compact_inside_tetrahedron (cK.union ((isCompact_univ.prod cC).image continuous))
  obtain ⟨G,_,act,_,cG⟩ := extend_level_motion T (AffineMap.const ℝ R3 (0:ℝ)) V e
    (fun x _ => by cases x with
      | inl x => exact continuous_const
      | inr x => exact continuous.comp (continuous_id.prodMk continuous_const))
    (fun t => by
      rintro _ ⟨x,hx,rfl⟩
      cases x with
      | inl x => exact inside (Or.inl ((left _).mp hx))
      | inr x => exact inside (Or.inr ⟨(t,x),⟨trivial,(right _).mp hx⟩,rfl⟩))
    (by
      intro t u x hx y hy eq
      cases x with
      | inl x =>
        cases y with
        | inl y => exact eq
        | inr y =>
          change x = L t y at eq
          exact eq.trans (join t u ((right _).mp hy) (eq ▸ ((left _).mp hx)))
      | inr x =>
        cases y with
        | inl y =>
          change L t x = y at eq
          exact (join t u ((right _).mp hx) (eq.symm ▸ ((left _).mp hy))).symm.trans eq
        | inr y => exact congrArg (L u) ((L t).injective eq))
    (fun _ _ _ _ => rfl)
    (fun t i => by
      cases i
      · simpa [e,V,image_image] using cutsK
      · have cut : HasCutPlanes (L t '' C) := by
          rw [show L t '' C = convexHull ℝ ((L t) '' (A : Set R3)) from
            ((L t).toAffineMap.image_convexHull (A : Set R3))]
          simpa using cuts_convexHull (A.image (L t))
        simpa [V,e,image_image] using cut)
    (fun t u i => by
      cases i
      · exact ⟨AffineMap.id ℝ R3,fun x ⟨y,_,eq⟩ => eq ▸ rfl⟩
      · refine ⟨((L t).symm.trans (L u)).toAffineMap,?_⟩
        rintro _ ⟨x,_,rfl⟩
        exact congrArg (L u) ((L t).symm_apply_apply x).symm)
    (0:unitInterval) 1
  have fixed : EqOn G id K := fun x hx => act _ ((left _).mpr hx)
  have moved : EqOn G (L 1) C := by
    intro x hx
    simpa only [e,Sum.elim_inr,start] using act _ ((right _).mpr hx)
  exact ⟨G,cG,fixed.mono subset_union_left,moved.eventuallyEq_of_mem (mem_interior_iff_mem_nhds.mp aA),
    (fixed.mono subset_union_right).eventuallyEq_of_mem (mem_interior_iff_mem_nhds.mp bB)⟩

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.EdgeTube
