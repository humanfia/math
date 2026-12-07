
import Mathlib
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.Basic
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.Collisions
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.Immersion
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.ImmersionCompact
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.NormalCrossings
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.SheetTopology

noncomputable section

section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction
open Set Topology

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.crossAxis, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/CrossingConnected.lean:12-14, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this workspace's o308 session x0564, commit 0e93026,
--     Submission/Obl/hs_double_cover_embedded_disk_descent/CrossingConnected.lean (namespace renamed).
/-- A line or a half-line, according to whether the crossing is on the boundary. -/
def crossAxis (b : Prop) : Set (ℂ × ℝ) :=
  {v | v.1.im = 0 ∧ v.2 = 0 ∧ (b → v.1.re ≤ 0)}

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.convex_crossAxis, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/CrossingConnected.lean:16-25, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this workspace's o308 session x0564, commit 0e93026,
--     Submission/Obl/hs_double_cover_embedded_disk_descent/CrossingConnected.lean (namespace renamed).
theorem convex_crossAxis (b : Prop) : Convex ℝ (crossAxis b) := by
  intro x hx y hy a c ha hc hac
  refine ⟨?_, ?_, ?_⟩
  · simp [Complex.add_im, hx.1, hy.1]
  · simp [hx.2.1, hy.2.1]
  · intro hb
    change (a • x.1 + c • y.1).re ≤ 0
    simpa only [Complex.add_re, Complex.smul_re, smul_eq_mul] using
      add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha (hx.2.2 hb))
        (mul_nonpos_of_nonneg_of_nonpos hc (hy.2.2 hb))

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.locallyConnected_open_inter_convex, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/CrossingConnected.lean:27-32, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this workspace's o308 session x0564, commit 0e93026,
--     Submission/Obl/hs_double_cover_embedded_disk_descent/CrossingConnected.lean (namespace renamed).
theorem locallyConnected_open_inter_convex {C T : Set (ℂ × ℝ)}
    (hC : Convex ℝ C) (hT : IsOpen T) : LocallyConnectedSpace ↥(T ∩ C) := by
  have : LocallyPathConnectedSpace C := hC.locallyPathConnectedSpace
  apply (IsOpenEmbedding.inclusion (inter_subset_right : T ∩ C ⊆ C) ?_).locallyConnectedSpace
  simpa only [Set.preimage_inter, Subtype.coe_preimage_self, inter_univ] using
    hT.preimage (continuous_subtype_val : Continuous ((↑) : C → ℂ × ℝ))

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction
end

section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction
open Set Topology
variable {Y : Type*} [TopologicalSpace Y]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.coordinateLocusHomeomorph, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/CrossingConnected.lean:36-62, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this workspace's o308 session x0564, commit 0e93026,
--     Submission/Obl/hs_double_cover_embedded_disk_descent/CrossingConnected.lean (namespace renamed).
/-- A coordinate locus in an ambient chart is homeomorphic to the corresponding
part of the target. -/
noncomputable def coordinateLocusHomeomorph {q : Y → E} (hq : IsLocalHomeomorph q)
    {O S : Set Y} (hO : IsOpen O) (hqi : InjOn q O)
    (φ : OpenPartialHomeomorph E (ℂ × ℝ)) (hsource : q '' O = φ.source)
    (hSO : S ⊆ O) {C : Set (ℂ × ℝ)}
    (hSC : ∀ y ∈ O, y ∈ S ↔ φ (q y) ∈ C) : S ≃ₜ ↥(φ.target ∩ C) := by
  have hqo : IsOpenEmbedding (O.domRestrict q) :=
    (hq.comp hO.isOpenEmbedding_subtypeVal.isLocalHomeomorph).isOpenEmbedding_of_injective
      hqi.injective
  have hqS : IsEmbedding (fun y : S => q y) :=
    hqo.isEmbedding.comp (IsEmbedding.inclusion hSO)
  have hqsource : ∀ y : S, q y ∈ φ.source := fun y =>
    hsource ▸ mem_image_of_mem q (hSO y.property)
  let F : S → ℂ × ℝ := fun y => φ (q y)
  have hF : IsEmbedding F := φ.isOpenEmbedding_restrict.isEmbedding.comp
    (hqS.codRestrict φ.source hqsource)
  have hrange : range F = φ.target ∩ C := by
    ext v
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨φ.map_source (hqsource y), (hSC y (hSO y.property)).mp y.property⟩
    · rintro ⟨hvT, hvC⟩
      obtain ⟨y, hyO, hqy⟩ := hsource.symm ▸ φ.map_target hvT
      have heq : φ (q y) = v := by rw [hqy]; exact φ.right_inv hvT
      refine ⟨⟨y, (hSC y hyO).mpr (heq ▸ hvC)⟩, heq⟩
  exact hF.toHomeomorph.trans (Homeomorph.setCongr hrange)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.locallyConnected_coordinate_locus, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/CrossingConnected.lean:64-72, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this workspace's o308 session x0564, commit 0e93026,
--     Submission/Obl/hs_double_cover_embedded_disk_descent/CrossingConnected.lean (namespace renamed).
/-- A convex coordinate locus in an ambient chart is locally connected. -/
theorem locallyConnected_coordinate_locus {q : Y → E} (hq : IsLocalHomeomorph q)
    {O S : Set Y} (hO : IsOpen O) (hqi : InjOn q O)
    (φ : OpenPartialHomeomorph E (ℂ × ℝ)) (hsource : q '' O = φ.source)
    (hSO : S ⊆ O) {C : Set (ℂ × ℝ)} (hC : Convex ℝ C)
    (hSC : ∀ y ∈ O, y ∈ S ↔ φ (q y) ∈ C) : LocallyConnectedSpace S := by
  have : LocallyConnectedSpace ↥(φ.target ∩ C) :=
    locallyConnected_open_inter_convex hC φ.open_target
  exact (coordinateLocusHomeomorph hq hO hqi φ hsource hSO hSC).isOpenEmbedding.locallyConnectedSpace

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.locallyConnected_of_open_neighborhoods, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/CrossingConnected.lean:74-87, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this workspace's o308 session x0564, commit 0e93026,
--     Submission/Obl/hs_double_cover_embedded_disk_descent/CrossingConnected.lean (namespace renamed).
/-- Local connectedness can be checked on open neighborhoods. -/
theorem locallyConnected_of_open_neighborhoods {Z : Type*} [TopologicalSpace Z]
    (h : ∀ z : Z, ∃ U : Set Z, IsOpen U ∧ z ∈ U ∧ LocallyConnectedSpace U) :
    LocallyConnectedSpace Z := by
  rw [locallyConnectedSpace_iff_connected_subsets]
  intro z N hN
  obtain ⟨U, hU, hzU, hloc⟩ := h z
  have : LocallyConnectedSpace U := hloc
  obtain ⟨V, hV, hconn, hVN⟩ := locallyConnectedSpace_iff_connected_subsets.mp hloc
    (⟨z, hzU⟩ : U) (Subtype.val ⁻¹' N) (continuous_subtype_val.continuousAt hN)
  refine ⟨Subtype.val '' V, hU.isOpenEmbedding_subtypeVal.image_mem_nhds.mpr hV,
    hconn.image _ continuous_subtype_val.continuousOn, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  exact hVN hy

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction
end

section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction
open Set Topology
variable {Y : Type*} [TopologicalSpace Y]
variable [T2Space Y] {q : Y → E} {ρ : E → ℝ} {d : C(Disk, Y)}

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.NormalCrossings.locallyConnected_collisionPairs, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/CrossingConnected.lean:91-120, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this workspace's o308 session x0564, commit 0e93026,
--     Submission/Obl/hs_double_cover_embedded_disk_descent/CrossingConnected.lean (namespace renamed).
/-- The ordered double-point locus of a normal-crossing immersion is locally
connected, including at a boundary double point. -/
theorem NormalCrossings.locallyConnected_collisionPairs
    (hn : NormalCrossings q ρ d) (hq : IsLocalHomeomorph q)
    (hd : GoodImmersion q ρ d) : LocallyConnectedSpace (collisionPairs id d) := by
  apply locallyConnected_of_open_neighborhoods
  intro zw
  obtain ⟨U, V, O, φ, hU, hV, hzU, hwV, hdis, hiU, hiV, hcover,
    hO, hzO, hqi, hsource, hzero, hφ, hφinv, hint, hbdry⟩ :=
    hn zw.1.1 zw.1.2 zw.2.1 zw.2.2
  refine ⟨crossingPatch d U V, isOpen_crossingPatch hU hV, ⟨hzU, hwV⟩, ?_⟩
  have hSO : d '' U ∩ d '' V ⊆ O := by
    rintro _ ⟨⟨z, hz, rfl⟩, _⟩
    exact (show z ∈ d ⁻¹' O from hcover ▸ Or.inl hz)
  have hSC : ∀ y ∈ O, y ∈ d '' U ∩ d '' V ↔
      φ (q y) ∈ crossAxis (‖(zw.1.1 : ℂ)‖ = 1) := by
    intro y hy
    have hzle : ‖(zw.1.1 : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.mp zw.1.1.property
    rcases lt_or_eq_of_le hzle with hzlt | hzeq
    · obtain ⟨h₁, h₂⟩ := hint hzlt y hy
      simp only [mem_inter_iff, h₁, h₂, crossAxis, mem_ofPred_eq, hzlt.ne,
        false_implies, and_true]
      exact and_comm
    · obtain ⟨h₁, h₂, _⟩ := hbdry hzeq y hy
      simp only [mem_inter_iff, h₁, h₂, crossAxis, mem_ofPred_eq, hzeq,
        true_implies]
      tauto
  have : LocallyConnectedSpace ↥(d '' U ∩ d '' V) :=
    locallyConnected_coordinate_locus hq hO hqi φ hsource hSO (convex_crossAxis _) hSC
  exact (crossingPatchHomeomorph hd hV hdis hcover hiU).isOpenEmbedding.locallyConnectedSpace

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.NormalCrossings.finite_components, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/CrossingConnected.lean:122-130, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this workspace's o308 session x0564, commit 0e93026,
--     Submission/Obl/hs_double_cover_embedded_disk_descent/CrossingConnected.lean (namespace renamed).
/-- Compactness makes the number of normal double-curve components finite. -/
theorem NormalCrossings.finite_components
    (hn : NormalCrossings q ρ d) (hq : IsLocalHomeomorph q)
    (hd : GoodImmersion q ρ d) : Finite (ConnectedComponents (collisionPairs id d)) := by
  have : CompactSpace (collisionPairs id d) :=
    isCompact_iff_compactSpace.mp hd.2.2.2.isCompact_collisionPairs
  have : LocallyConnectedSpace (collisionPairs id d) :=
    hn.locallyConnected_collisionPairs hq hd
  infer_instance

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction
end

end
