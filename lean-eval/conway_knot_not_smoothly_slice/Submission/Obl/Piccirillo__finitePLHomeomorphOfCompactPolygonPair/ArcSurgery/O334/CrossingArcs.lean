
import Mathlib
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.Basic
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.Collisions
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.CrossingConnected
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.CrossingCurves
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.Immersion
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.ImmersionCompact
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.NormalCrossings
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.OneManifoldBoundary
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.RayCharts
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.SheetTopology

noncomputable section

section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction
open Set Topology

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.halfCrossAxis, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/CrossingArcs.lean:14-27, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this workspace's o308 session x0564, commit 0e93026,
--     Submission/Obl/hs_double_cover_embedded_disk_descent/CrossingArcs.lean (namespace renamed).
/-- The constrained crossing axis is a half-line, with its endpoint at zero. -/
noncomputable def halfCrossAxis : Ici (0 : ℝ) ≃ₜ crossAxis True where
  toFun t := ⟨((-((t : ℝ) : ℂ)), 0), by simp [crossAxis]; exact t.property⟩
  invFun v := ⟨-v.1.1.re, neg_nonneg.mpr (v.property.2.2 trivial)⟩
  left_inv t := by ext; simp
  right_inv v := by
    apply Subtype.ext
    apply Prod.ext
    · apply Complex.ext
      · simp
      · simpa using v.property.1.symm
    · exact v.property.2.1.symm
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction
end

section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction
open Set Topology
variable {Y : Type*} [TopologicalSpace Y] [T2Space Y]
variable {q : Y → E} {ρ : E → ℝ} {d : C(Disk, Y)}

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.NormalCrossings.hasHalfChart_at, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/CrossingArcs.lean:32-59, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this workspace's o308 session x0564, commit 0e93026,
--     Submission/Obl/hs_double_cover_embedded_disk_descent/CrossingArcs.lean (namespace renamed).
/-- Boundary double points have centred half-line charts in the double locus. -/
theorem NormalCrossings.hasHalfChart_at
    (hn : NormalCrossings q ρ d) (hq : IsLocalHomeomorph q)
    (hd : GoodImmersion q ρ d) (zw : collisionPairs id d)
    (hz : ‖(zw.1.1 : ℂ)‖ = 1) : OneManifold.HasHalfChart zw := by
  obtain ⟨U, V, O, φ, hU, hV, hzU, hwV, hdis, hiU, hiV, hcover,
    hO, hzO, hqi, hsource, hzero, hφ, hφinv, hint, hbdry⟩ :=
    hn zw.1.1 zw.1.2 zw.2.1 zw.2.2
  have hSO : d '' U ∩ d '' V ⊆ O := by
    rintro _ ⟨⟨z, hz, rfl⟩, _⟩
    exact (show z ∈ d ⁻¹' O from hcover ▸ Or.inl hz)
  have hSC : ∀ y ∈ O, y ∈ d '' U ∩ d '' V ↔ φ (q y) ∈ crossAxis True := by
    intro y hy
    obtain ⟨h₁, h₂, h₃⟩ := hbdry hz y hy
    simp only [mem_inter_iff, h₁, h₂, crossAxis, mem_ofPred_eq, true_implies]
    tauto
  let e := (crossingPatchHomeomorph hd hV hdis hcover hiU).trans
    (coordinateLocusHomeomorph hq hO hqi φ hsource hSO hSC)
  have hinc : IsOpenEmbedding (Set.inclusion (inter_subset_right :
      φ.target ∩ crossAxis True ⊆ crossAxis True)) := by
    apply IsOpenEmbedding.inclusion
    simpa only [Set.preimage_inter, Subtype.coe_preimage_self, inter_univ] using
      φ.open_target.preimage (continuous_subtype_val : Continuous ((↑) : crossAxis True → ℂ × ℝ))
  have hf := halfCrossAxis.symm.isOpenEmbedding.comp (hinc.comp e.isOpenEmbedding)
  apply hasHalfChart_of_piece (isOpen_crossingPatch hU hV) hf ⟨zw, hzU, hwV⟩
  change -(φ (q (d zw.1.1))).1.re = 0
  rw [hzero]
  simp

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.NormalCrossings.component_local_charts, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/CrossingArcs.lean:61-74, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this workspace's o308 session x0564, commit 0e93026,
--     Submission/Obl/hs_double_cover_embedded_disk_descent/CrossingArcs.lean (namespace renamed).
/-- Every point in a double component has an ordinary or a boundary chart. -/
theorem NormalCrossings.component_local_charts
    (hn : NormalCrossings q ρ d) (hq : IsLocalHomeomorph q)
    (hd : GoodImmersion q ρ d) (zw : collisionPairs id d)
    (v : connectedComponent zw) :
    OneManifold.HasRealNhd v ∨ OneManifold.HasHalfChart v := by
  have : LocallyConnectedSpace (collisionPairs id d) :=
    hn.locallyConnected_collisionPairs hq hd
  have hv : ‖(v.1.1.1 : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.mp v.1.1.1.property
  rcases lt_or_eq_of_le hv with hlt | heq
  · exact Or.inl (exists_open_real_in_open isOpen_connectedComponent v
      (hn.exists_open_real_at hq hd v hlt))
  · exact Or.inr (hasHalfChart_in_open isOpen_connectedComponent v
      (hn.hasHalfChart_at hq hd v heq))

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.NormalCrossings.component_interval, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/CrossingArcs.lean:76-96, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this workspace's o308 session x0564, commit 0e93026,
--     Submission/Obl/hs_double_cover_embedded_disk_descent/CrossingArcs.lean (namespace renamed).
/-- A double component that meets the disk boundary is a closed interval. -/
theorem NormalCrossings.component_interval
    (hn : NormalCrossings q ρ d) (hq : IsLocalHomeomorph q)
    (hd : GoodImmersion q ρ d) (zw : collisionPairs id d)
    (hboundary : ∃ v ∈ connectedComponent zw, ‖(v.1.1 : ℂ)‖ = 1) :
    Nonempty (connectedComponent zw ≃ₜ Icc (0 : ℝ) 1) := by
  have : CompactSpace (collisionPairs id d) :=
    isCompact_iff_compactSpace.mp hd.2.2.2.isCompact_collisionPairs
  have : LocallyConnectedSpace (collisionPairs id d) :=
    hn.locallyConnected_collisionPairs hq hd
  have : CompactSpace (connectedComponent zw) :=
    isCompact_iff_compactSpace.mp isClosed_connectedComponent.isCompact
  have : ConnectedSpace (connectedComponent zw) :=
    isConnected_iff_connectedSpace.mp isConnected_connectedComponent
  apply OneManifold.nonempty_homeomorph_Icc_of_boundary
    (hn.component_local_charts hq hd zw)
  intro hall
  obtain ⟨v, hv, hnorm⟩ := hboundary
  exact not_hasRealNhd_of_hasHalfChart
    (hasHalfChart_in_open isOpen_connectedComponent ⟨v, hv⟩
      (hn.hasHalfChart_at hq hd v hnorm)) (hall ⟨v, hv⟩)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.NormalCrossings.component_interval_boundary_iff, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/CrossingArcs.lean:98-140, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this workspace's o308 session x0564, commit 0e93026,
--     Submission/Obl/hs_double_cover_embedded_disk_descent/CrossingArcs.lean (namespace renamed).
/-- Any interval parametrization of a double component takes exactly its
boundary double parameters to the two interval endpoints. -/
theorem NormalCrossings.component_interval_boundary_iff
    (hn : NormalCrossings q ρ d) (hq : IsLocalHomeomorph q)
    (hd : GoodImmersion q ρ d) (zw : collisionPairs id d)
    (e : connectedComponent zw ≃ₜ Icc (0 : ℝ) 1) (v : connectedComponent zw) :
    ‖(v.1.1.1 : ℂ)‖ = 1 ↔ e v = 0 ∨ e v = 1 := by
  have : LocallyConnectedSpace (collisionPairs id d) :=
    hn.locallyConnected_collisionPairs hq hd
  have hb : ‖(v.1.1.1 : ℂ)‖ = 1 ↔ ¬ OneManifold.HasRealNhd v := by
    constructor
    · intro hnorm
      exact not_hasRealNhd_of_hasHalfChart (hasHalfChart_in_open isOpen_connectedComponent v
        (hn.hasHalfChart_at hq hd v hnorm))
    · intro hnot
      have hv : ‖(v.1.1.1 : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.mp v.1.1.1.property
      rcases lt_or_eq_of_le hv with hlt | heq
      · exact False.elim (hnot (exists_open_real_in_open isOpen_connectedComponent v
          (hn.exists_open_real_at hq hd v hlt)))
      · exact heq
  rw [hb]
  constructor
  · intro hnot
    have hnot' : ¬ (0 < (e v : ℝ) ∧ (e v : ℝ) < 1) := by
      intro h
      apply hnot
      simpa only [e.symm_apply_apply] using
        hasRealNhd_map e.symm ((hasRealNhd_interval_iff (e v)).mpr h)
    by_cases hz : (e v : ℝ) = 0
    · exact Or.inl (Subtype.ext hz)
    · right
      apply Subtype.ext
      have hp : 0 < (e v : ℝ) := lt_of_le_of_ne (e v).property.1 (Ne.symm hz)
      have he := (e v).property.2
      by_contra hne
      exact hnot' ⟨hp, lt_of_le_of_ne he hne⟩
  · intro hend hr
    have h := (hasRealNhd_interval_iff (e v)).mp (hasRealNhd_map e hr)
    rcases hend with hzero | hone
    · rw [hzero] at h
      norm_num at h
    · rw [hone] at h
      norm_num at h

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction
end

end
