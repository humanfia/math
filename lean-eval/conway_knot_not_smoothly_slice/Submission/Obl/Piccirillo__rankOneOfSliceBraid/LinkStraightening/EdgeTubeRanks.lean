-- Adapted from this LOT tree, o149 on split/s053 at 6da5eb6, Submission/Obl/Piccirillo__straightenSegmentRelativeToEndpoints.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.FaceRanks
import Submission.Obl.Piccirillo__extendSmallEmbeddingOnEdgeTube

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening

open Set Metric Filter LeanEval.KnotTheory
open scoped Topology

/-- On two enlarged, disjoint end balls, the union of the endpoint families suffices. -/
private theorem endpoint_formula_balls {a b : R3} (hab : a ≠ b) (h : R3 → R3)
    (ha : ∃ F : Finset (R3 →ᵃ[ℝ] R3), ∀ᶠ y in 𝓝 a, ∃ L ∈ F, h y = L y)
    (hb : ∃ F : Finset (R3 →ᵃ[ℝ] R3), ∀ᶠ y in 𝓝 b, ∃ L ∈ F, h y = L y) :
    ∃ r : ℝ, 0 < r ∧ 4 * r < dist a b ∧ ∃ F : Finset (R3 →ᵃ[ℝ] R3),
      ∀ x ∈ ball a (2 * r) ∪ ball b (2 * r), ∃ L ∈ F, h x = L x := by
  classical
  obtain ⟨A, hA⟩ := ha
  obtain ⟨B, hB⟩ := hb
  obtain ⟨ra, hra, hballA⟩ := Metric.mem_nhds_iff.mp hA
  obtain ⟨rb, hrb, hballB⟩ := Metric.mem_nhds_iff.mp hB
  let m := min (min ra rb) (dist a b)
  have hm : 0 < m := lt_min (lt_min hra hrb) (dist_pos.mpr hab)
  have hmA : m ≤ ra := (min_le_left ..).trans (min_le_left ..)
  have hmB : m ≤ rb := (min_le_left ..).trans (min_le_right ..)
  have hmd : m ≤ dist a b := min_le_right ..
  refine ⟨m / 8, by positivity, by linarith, A ∪ B, ?_⟩
  intro x hx
  rcases hx with hx | hx
  · obtain ⟨L, hL, e⟩ := hballA (ball_subset_ball (by linarith : 2 * (m / 8) ≤ ra) hx)
    exact ⟨L, Finset.mem_union_left _ hL, e⟩
  · obtain ⟨L, hL, e⟩ := hballB (ball_subset_ball (by linarith : 2 * (m / 8) ≤ rb) hx)
    exact ⟨L, Finset.mem_union_right _ hL, e⟩

/-- A controlled embedding of a narrow segment tube, with its two endpoint caps fixed. -/
def EdgeTubeApproximation : Prop :=
  ∀ (a b : R3) (h : R3 ≃ₜ R3) (r s ε : ℝ), 0 < r → 4 * r < dist a b →
    0 < s → s < r → 0 < ε →
    (∃ F : Finset (R3 →ᵃ[ℝ] R3),
      ∀ x ∈ ball a (2*r) ∪ ball b (2*r), ∃ L ∈ F, h x = L x) →
    ∃ p : R3 → R3, ContinuousOn p (cthickening s (segment ℝ a b)) ∧
      InjOn p (cthickening s (segment ℝ a b)) ∧
      EqOn p h (cthickening s (segment ℝ a b) ∩ (ball a r ∪ ball b r)) ∧
      (∀ x ∈ cthickening s (segment ℝ a b), dist (h.symm (p x)) x < ε) ∧
      ∃ w : ℝ, 0 < w ∧ w ≤ s ∧ ∃ F : Finset (R3 →ᵃ[ℝ] R3),
        ∀ x ∈ cthickening w (segment ℝ a b), ∃ L ∈ F, p x = L x

theorem relative_edges_of_tube (tube : EdgeTubeApproximation) : Cells.RelativeEdges := by
  intro a b h U hab hU hInterior ha hb
  obtain ⟨r, hr, hsep, endFormulas⟩ := endpoint_formula_balls hab h ha hb
  let S := segment ℝ a b
  let E := ball a r ∪ ball b r
  have hS : IsCompact S := by
    change IsCompact (segment ℝ a b)
    rw [segment_eq_image_lineMap]
    exact isCompact_Icc.image AffineMap.lineMap_continuous
  have hE : IsOpen E := isOpen_ball.union isOpen_ball
  have hCover : S ⊆ U ∪ E := by
    change segment ℝ a b ⊆ U ∪ E
    rw [← insert_endpoints_openSegment ℝ a b, insert_subset_iff, insert_subset_iff]
    exact ⟨Or.inr (Or.inl (mem_ball_self hr)), Or.inr (Or.inr (mem_ball_self hr)),
      hInterior.trans subset_union_left⟩
  obtain ⟨t, ht, hTubeCover⟩ := hS.exists_cthickening_subset_open (hU.union hE) hCover
  let s := min t (r / 2)
  have hs : 0 < s := lt_min ht (half_pos hr)
  have hsr : s < r := (min_le_right ..).trans_lt (half_lt_self hr)
  let T := cthickening s S
  let C := T \ E
  have hT : IsCompact T := hS.cthickening
  have hC : IsCompact C := hT.diff hE
  have hCU : C ⊆ U := by
    intro x hx
    have hxCover := hTubeCover (cthickening_mono (min_le_left t (r / 2)) S hx.1)
    exact hxCover.resolve_right hx.2
  obtain ⟨η, hη, hDU⟩ := hC.exists_cthickening_subset_open hU hCU
  let D := cthickening η C

  -- The extension fixes its tolerance on this tube before we approximate h.
  obtain ⟨δ, hδ, extend⟩ :=
    Submission.Piccirillo.extendSmallEmbeddingOnEdgeTube a b s D U hs hC.cthickening hU hDU
  obtain ⟨p, hpContinuous, hpInjective, hpCaps, hpClose, w, hw, _, F, hpF⟩ :=
    tube a b h r s (min δ η)
      hr hsep hs hsr (lt_min hδ hη) endFormulas
  let j := h.symm ∘ p
  have hj : ContinuousOn j T := h.symm.continuous.comp_continuousOn hpContinuous
  have hjInj : InjOn j T := fun _ hx _ hy e => hpInjective hx hy (h.symm.injective e)
  have hjClose (x : R3) (hx : x ∈ T) : dist (j x) x < δ :=
    (hpClose x hx).trans_le (min_le_left ..)
  have moving (x : R3) (hx : x ∈ T) (hmove : j x ≠ x) : x ∈ D ∧ j x ∈ D := by
    have hxC : x ∈ C := by
      refine ⟨hx, fun hxE => hmove ?_⟩
      change h.symm (p x) = x
      rw [hpCaps ⟨hx, hxE⟩, h.symm_apply_apply]
    exact ⟨self_subset_cthickening C hxC, mem_cthickening_of_dist_le (j x) x η C hxC
      ((hpClose x hx).le.trans (min_le_right ..))⟩
  obtain ⟨u, K, hK, hKU, huFix, huInner⟩ := extend j hj hjInj hjClose moving
  refine ⟨u.trans h, K, hK, hKU, fun x hx => congrArg h (huFix hx), ?_⟩
  intro x hx
  refine ⟨F, ?_⟩
  filter_upwards [ball_mem_nhds x (half_pos hs), ball_mem_nhds x hw] with y hyHalf hyPL
  have hyInner := mem_cthickening_of_dist_le y x (s / 2) S hx (le_of_lt hyHalf)
  have hyAffine := mem_cthickening_of_dist_le y x w S hx (le_of_lt hyPL)
  obtain ⟨L, hL, heq⟩ := hpF y hyAffine
  refine ⟨L, hL, ?_⟩
  change h (u y) = L y
  rw [huInner hyInner]
  exact (h.apply_symm_apply (p y)).trans heq

/-- The fixed-width tube approximation and the triangular face replacement
suffice for the Lee rank statement. The extension of the tube is in lib. -/
theorem rankOne_of_tube_and_triangle (tube : EdgeTubeApproximation)
    (triangle : Cells.FullBoundaryStraightening 3) (b : Submission.Lib.BraidLee.KnotBraid)
    (hs : b.toPL.SmoothlySlice) : Submission.Lib.BraidLee.rankAtOne b = 1 :=
  rankOne_of_relative_faces (relative_edges_of_tube tube) triangle b hs

end Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening
