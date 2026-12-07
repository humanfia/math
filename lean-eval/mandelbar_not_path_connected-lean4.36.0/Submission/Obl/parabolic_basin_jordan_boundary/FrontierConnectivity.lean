import Submission.Port.RealIrreducible
import Mathlib
import Submission.Obl.parabolic_boundary_conjugacy_germs.JordanApproach

open Set Filter Topology Function Metric

namespace Submission.Obl.parabolic_basin_jordan_boundary

open parabolic_boundary_conjugacy_germs

/-- A segment from a point of a closed set to a nearest boundary point stays
inside the set. -/
lemma segment_nearest_frontier_subset {K : Set ℂ} (hK : IsClosed K) {w b : ℂ}
    (hw : w ∈ K) (hb : b ∈ frontier K)
    (hmin : ∀ v ∈ frontier K, dist w b ≤ dist w v) : segment ℝ w b ⊆ K := by
  by_cases hwb : w = b
  · subst b
    simpa only [segment_same] using singleton_subset_iff.mpr hw
  have hd : 0 < dist w b := dist_pos.mpr hwb
  have hwi : w ∈ interior K := by
    by_contra hni
    have hj : w ∈ frontier K := ⟨hK.closure_eq.symm ▸ hw, hni⟩
    have hh := hmin w hj
    rw [dist_self] at hh
    exact (not_le_of_gt hd) hh
  have hball : ball w (dist w b) ⊆ interior K := by
    apply preconnected_subset_of_avoids_frontier isOpen_interior (convex_ball _ _).isPreconnected
    · apply Set.disjoint_left.mpr
      intro v hv hvfr
      have hh := hmin v (frontier_interior_subset hvfr)
      have hlt := mem_ball.mp hv
      rw [dist_comm v w] at hlt
      exact (not_lt_of_ge hh) hlt
    · exact ⟨w, mem_ball_self hd, hwi⟩
  have hclosedball : closedBall w (dist w b) ⊆ K := by
    rw [← closure_ball w hd.ne']
    exact closure_minimal (hball.trans interior_subset) hK
  apply (convex_closedBall w (dist w b)).segment_subset
    (mem_closedBall_self hd.le) _ |>.trans hclosedball
  exact mem_closedBall.mpr (le_of_eq (dist_comm b w))

/-- A relative connected-neighborhood criterion phrased using ambient sets. -/
lemma locallyConnectedSpace_of_ambient_connected_neighborhoods {K : Set ℂ}
    (h : ∀ x ∈ K, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∃ C : Set ℂ, IsPreconnected C ∧ C ⊆ K ∩ ball x ε ∧ K ∩ ball x δ ⊆ C) :
    LocallyConnectedSpace K := by
  rw [locallyConnectedSpace_iff_connected_subsets]
  intro x U hU
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
  obtain ⟨δ, hδ, C, hCc, hCsub, hCnhds⟩ := h x x.property ε hε
  let V : Set K := (Subtype.val : K → ℂ) ⁻¹' C
  have hVnhds : V ∈ 𝓝 x := by
    apply Filter.mem_of_superset (ball_mem_nhds x hδ)
    intro y hy
    exact hCnhds ⟨y.property, hy⟩
  have hVc : IsPreconnected V := by
    rw [← Topology.IsEmbedding.subtypeVal.isInducing.isPreconnected_image]
    change IsPreconnected (Subtype.val '' ((Subtype.val : K → ℂ) ⁻¹' C))
    have hCrange : C ⊆ Set.range (Subtype.val : K → ℂ) := by
      intro w hw
      exact ⟨⟨w, (hCsub hw).1⟩, rfl⟩
    rw [image_preimage_eq_of_subset hCrange]
    exact hCc
  refine ⟨V, hVnhds, hVc, fun y hy => ?_⟩
  exact hball (hCsub hy).2

/-- For a compact planar set, local connectivity of the frontier implies local
connectivity of the filled set. Short segments attach nearby interior points
to a connected boundary neighborhood. -/
lemma locallyConnectedSpace_of_locallyConnected_frontier {K : Set ℂ}
    (hK : IsCompact K) (hJ : LocallyConnectedSpace (frontier K)) :
    LocallyConnectedSpace K := by
  apply locallyConnectedSpace_of_ambient_connected_neighborhoods
  intro x hx ε hε
  by_cases hxi : x ∈ interior K
  · obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hxi)
    let δ := min r ε
    refine ⟨δ, lt_min hr hε, ball x δ, (convex_ball _ _).isPreconnected, ?_, ?_⟩
    · intro w hw
      exact ⟨interior_subset (hball (ball_subset_ball (min_le_left _ _) hw)),
        ball_subset_ball (min_le_right _ _) hw⟩
    · exact inter_subset_right
  have hxJ : x ∈ frontier K := ⟨hK.isClosed.closure_eq.symm ▸ hx, hxi⟩
  let xJ : frontier K := ⟨x, hxJ⟩
  obtain ⟨V, hVn, hVc, hVball⟩ :=
    (locallyConnectedSpace_iff_connected_subsets.mp hJ) xJ
      (ball xJ (ε / 2)) (ball_mem_nhds _ (half_pos hε))
  obtain ⟨ρ, hρ, hρV⟩ := Metric.mem_nhds_iff.mp hVn
  let C : Set ℂ := Subtype.val '' V
  have hCc : IsPreconnected C := hVc.image _ continuous_subtype_val.continuousOn
  have hxC : x ∈ C := ⟨xJ, mem_of_mem_nhds hVn, rfl⟩
  have hCJ : C ⊆ frontier K := by rintro _ ⟨w, hw, rfl⟩; exact w.property
  have hCball : C ⊆ ball x (ε / 2) := by
    rintro _ ⟨w, hw, rfl⟩
    exact hVball hw
  have hJρ : frontier K ∩ ball x ρ ⊆ C := by
    intro w hw
    exact ⟨⟨w, hw.1⟩, hρV hw.2, rfl⟩
  let δ := min (ρ / 3) (ε / 4)
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  let A : Set ℂ := K ∩ ball x δ
  have hxA : x ∈ A := ⟨hx, mem_ball_self hδ⟩
  have hcompactJ : IsCompact (frontier K) := hK.of_isClosed_subset isClosed_frontier hK.isClosed.frontier_subset
  have hnearest : ∀ w : A, ∃ b ∈ frontier K, ∀ v ∈ frontier K, dist (w : ℂ) b ≤ dist (w : ℂ) v := by
    intro w
    exact hcompactJ.exists_isMinOn ⟨x, hxJ⟩ (continuous_const.dist continuous_id).continuousOn
  choose b hb hmin using hnearest
  have hbC : ∀ w : A, b w ∈ C := by
    intro w
    apply hJρ
    refine ⟨hb w, ?_⟩
    apply mem_ball.mpr
    have h₁ := hmin w x hxJ
    have h₂ := mem_ball.mp w.property.2
    have htri := dist_triangle (b w) (w : ℂ) x
    rw [dist_comm (b w) (w : ℂ)] at htri
    have hδρ : δ ≤ ρ / 3 := min_le_left _ _
    linarith
  let W : Set ℂ := ⋃ w : A, C ∪ segment ℝ (w : ℂ) (b w)
  have hWc : IsPreconnected W := by
    apply isPreconnected_iUnion ⟨x, mem_iInter.mpr (fun _ => Or.inl hxC)⟩
    intro w
    exact hCc.union (b w) (hbC w) (right_mem_segment ℝ _ _) (convex_segment (w : ℂ) (b w)).isPreconnected
  refine ⟨δ, hδ, W, hWc, ?_, ?_⟩
  · intro y hy
    obtain ⟨w, hy⟩ := mem_iUnion.mp hy
    rcases hy with hy | hy
    · exact ⟨hK.isClosed.frontier_subset (hCJ hy),
        ball_subset_ball (by linarith : ε / 2 ≤ ε) (hCball hy)⟩
    · have hsegK := segment_nearest_frontier_subset hK.isClosed w.property.1 (hb w) (hmin w)
      refine ⟨hsegK hy, ?_⟩
      apply (convex_ball x ε).segment_subset _ _ hy
      · exact ball_subset_ball ((min_le_right _ _).trans (by linarith : ε / 4 ≤ ε)) w.property.2
      · exact ball_subset_ball (by linarith : ε / 2 ≤ ε) (hCball (hbC w))
  · intro y hy
    exact mem_iUnion.mpr ⟨⟨y, hy⟩, Or.inr (left_mem_segment ℝ _ _)⟩

end Submission.Obl.parabolic_basin_jordan_boundary
