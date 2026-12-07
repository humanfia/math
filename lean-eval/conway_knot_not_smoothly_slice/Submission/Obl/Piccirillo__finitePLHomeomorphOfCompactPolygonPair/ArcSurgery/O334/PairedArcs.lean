
import Mathlib
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.Basic
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.Collisions
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.Immersion
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.SheetTopology

noncomputable section

section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction
open Set Topology

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.exists_fixedPoint_interval, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/PairedArcs.lean:12-16, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this workspace's o308 session x0564, commit 0e93026,
--     Submission/Obl/hs_double_cover_embedded_disk_descent/PairedArcs.lean (namespace renamed).
theorem exists_fixedPoint_interval (f : C(unitInterval, unitInterval)) :
    ∃ t, f t = t := by
  obtain ⟨t, _, ht⟩ := exists_mem_Icc_isFixedPt (a := (0 : unitInterval)) (b := 1)
    f.continuous.continuousOn (by norm_num) (by exact bot_le) (by exact le_top)
  exact ⟨t, ht⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.not_mapsTo_arc_of_no_fixedPoint, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/PairedArcs.lean:18-32, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this workspace's o308 session x0564, commit 0e93026,
--     Submission/Obl/hs_double_cover_embedded_disk_descent/PairedArcs.lean (namespace renamed).
/-- A continuous fixed-point-free map cannot preserve an embedded closed arc. -/
theorem not_mapsTo_arc_of_no_fixedPoint {Z : Type*} [TopologicalSpace Z]
    (f : C(Z, Z)) (hfree : ∀ z, f z ≠ z) {A : Set Z} (e : A ≃ₜ unitInterval) :
    ¬ MapsTo f A A := by
  intro hmap
  let g : C(unitInterval, unitInterval) :=
    ⟨fun t => e ⟨f (e.symm t), hmap (e.symm t).property⟩,
      e.continuous.comp ((f.continuous.comp
        (continuous_subtype_val.comp e.symm.continuous)).subtype_mk _)⟩
  obtain ⟨t, ht⟩ := exists_fixedPoint_interval g
  have heq : (⟨f (e.symm t), hmap (e.symm t).property⟩ : A) = e.symm t := by
    apply e.injective
    change e ⟨f (e.symm t), hmap (e.symm t).property⟩ = t at ht
    exact ht.trans (e.apply_symm_apply t).symm
  exact hfree (e.symm t) (congrArg Subtype.val heq)

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction
end

section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction
open Set Topology
variable {Y : Type*} [TopologicalSpace Y] {d : C(Disk, Y)}

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.collisionSwap_component_ne_of_interval, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/PairedArcs.lean:36-48, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this workspace's o308 session x0564, commit 0e93026,
--     Submission/Obl/hs_double_cover_embedded_disk_descent/PairedArcs.lean (namespace renamed).
/-- An interval component of the ordered double-point locus is exchanged with
a different component by the branch involution. -/
theorem collisionSwap_component_ne_of_interval (v : collisionPairs id d)
    (e : connectedComponent v ≃ₜ unitInterval) :
    connectedComponent (collisionSwap v) ≠ connectedComponent v := by
  intro heq
  let f : C(collisionPairs id d, collisionPairs id d) :=
    ⟨collisionSwap, collisionSwap.continuous⟩
  apply not_mapsTo_arc_of_no_fixedPoint
    f (fun z => collisionSwap_ne z) e
  intro w hw
  rw [← heq]
  exact collisionSwap.continuous.mapsTo_connectedComponent v hw

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.collisionSwap_component_disjoint_of_interval, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/PairedArcs.lean:50-54, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this workspace's o308 session x0564, commit 0e93026,
--     Submission/Obl/hs_double_cover_embedded_disk_descent/PairedArcs.lean (namespace renamed).
/-- Distinct interval components also give disjoint parameter arcs. -/
theorem collisionSwap_component_disjoint_of_interval (v : collisionPairs id d)
    (e : connectedComponent v ≃ₜ unitInterval) :
    Disjoint (connectedComponent (collisionSwap v)) (connectedComponent v) :=
  connectedComponent_disjoint (collisionSwap_component_ne_of_interval v e)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.componentFirstArc, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/PairedArcs.lean:56-61, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this workspace's o308 session x0564, commit 0e93026,
--     Submission/Obl/hs_double_cover_embedded_disk_descent/PairedArcs.lean (namespace renamed).
/-- The first source arc of an interval component. -/
noncomputable def componentFirstArc {v : collisionPairs id d}
    (e : connectedComponent v ≃ₜ unitInterval) : C(unitInterval, Disk) :=
  ⟨fun t => (e.symm t).1.1.1,
    (continuous_fst.comp continuous_subtype_val).comp
      (continuous_subtype_val.comp e.symm.continuous)⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.componentSecondArc, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/PairedArcs.lean:63-68, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this workspace's o308 session x0564, commit 0e93026,
--     Submission/Obl/hs_double_cover_embedded_disk_descent/PairedArcs.lean (namespace renamed).
/-- The second source arc of an interval component. -/
noncomputable def componentSecondArc {v : collisionPairs id d}
    (e : connectedComponent v ≃ₜ unitInterval) : C(unitInterval, Disk) :=
  ⟨fun t => (e.symm t).1.1.2,
    (continuous_snd.comp continuous_subtype_val).comp
      (continuous_subtype_val.comp e.symm.continuous)⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.paired_component_arcs, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/PairedArcs.lean:70-100, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this workspace's o308 session x0564, commit 0e93026,
--     Submission/Obl/hs_double_cover_embedded_disk_descent/PairedArcs.lean (namespace renamed).
/-- The two canonical parameter arcs are disjoint, embedded, and have the same
embedded image arc downstairs. -/
theorem paired_component_arcs [T2Space Y] {q : Y → E} {ρ : E → ℝ}
    (hd : GoodImmersion q ρ d) (v : collisionPairs id d)
    (e : connectedComponent v ≃ₜ unitInterval) :
    Function.Injective (componentFirstArc e) ∧ Function.Injective (componentSecondArc e) ∧
      Disjoint (range (componentFirstArc e)) (range (componentSecondArc e)) ∧
      (∀ t, d (componentFirstArc e t) = d (componentSecondArc e t)) ∧
      Function.Injective (d.comp (componentFirstArc e)) := by
  let a := componentFirstArc e
  let b := componentSecondArc e
  have hi : Function.Injective (fun w : collisionPairs id d => w.1.1) :=
    hd.collision_fst_isEmbedding.injective
  have hai : Function.Injective a := hi.comp (Subtype.val_injective.comp e.symm.injective)
  have hbi : Function.Injective b :=
    (hi.comp collisionSwap.injective).comp (Subtype.val_injective.comp e.symm.injective)
  have hdis : Disjoint (range a) (range b) := by
    apply disjoint_left.mpr
    rintro _ ⟨s, rfl⟩ ⟨t, hts⟩
    have heq : collisionSwap (e.symm t).1 = (e.symm s).1 := hi hts
    have hsw := collisionSwap.continuous.mapsTo_connectedComponent v (e.symm t).property
    rw [heq] at hsw
    exact disjoint_left.mp (collisionSwap_component_disjoint_of_interval v e)
      hsw (e.symm s).property
  have heq (t) : d (a t) = d (b t) := (e.symm t).1.property.2
  refine ⟨hai, hbi, hdis, heq, ?_⟩
  intro s t hst
  rcases hd.1 (a s) (b s) (a t) (heq s) hst with h | h | h
  · exact (disjoint_left.mp hdis (mem_range_self s) ⟨s, h.symm⟩).elim
  · exact hai h
  · exact (disjoint_left.mp hdis (mem_range_self t) ⟨s, h⟩).elim

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction
end

end
