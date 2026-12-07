
import Mathlib
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.Basic
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.Collisions
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.CrossingArcs
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.Immersion
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.InnermostCollision
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.NormalCrossings
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.PairedArcs
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.SheetTopology

noncomputable section

section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction
open Set Topology
variable {Y : Type*} [TopologicalSpace Y] [T2Space Y]
variable {q : Y → E} {ρ : E → ℝ} {d : C(Disk, Y)}

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.indexedSource, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/ArcFamily.lean:16-18, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this workspace's o308 session x0564, commit 0e93026,
--     Submission/Obl/hs_double_cover_embedded_disk_descent/ArcFamily.lean (namespace renamed).
/-- First source parameters in one component of the ordered double locus. -/
def indexedSource (d : C(Disk, Y)) (i : ComponentIndex d) : Set Disk :=
  (fun v : collisionPairs id d => v.1.1) '' (ConnectedComponents.mk ⁻¹' {i})

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.componentFirstArc_range, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/ArcFamily.lean:21-33, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this workspace's o308 session x0564, commit 0e93026,
--     Submission/Obl/hs_double_cover_embedded_disk_descent/ArcFamily.lean (namespace renamed).
omit [T2Space Y] in
theorem componentFirstArc_range {v : collisionPairs id d}
    (e : connectedComponent v ≃ₜ unitInterval) :
    range (componentFirstArc e) = indexedSource d (ConnectedComponents.mk v) := by
  unfold indexedSource
  rw [connectedComponents_preimage_singleton]
  ext z
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨(e.symm t).1, (e.symm t).2, rfl⟩
  · rintro ⟨w, hw, rfl⟩
    refine ⟨e ⟨w, hw⟩, ?_⟩
    change (e.symm (e ⟨w, hw⟩)).1.1.1 = w.1.1
    rw [e.symm_apply_apply]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.indexedSource_disjoint, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/ArcFamily.lean:35-41, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this workspace's o308 session x0564, commit 0e93026,
--     Submission/Obl/hs_double_cover_embedded_disk_descent/ArcFamily.lean (namespace renamed).
theorem indexedSource_disjoint (hd : GoodImmersion q ρ d) {i j : ComponentIndex d}
    (hij : i ≠ j) : Disjoint (indexedSource d i) (indexedSource d j) := by
  apply disjoint_left.mpr
  rintro _ ⟨v, hv, rfl⟩ ⟨w, hw, h⟩
  have hvw := hd.collision_fst_isEmbedding.injective h
  subst w
  exact hij (hv.symm.trans hw)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.iUnion_indexedSource, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/ArcFamily.lean:44-54, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this workspace's o308 session x0564, commit 0e93026,
--     Submission/Obl/hs_double_cover_embedded_disk_descent/ArcFamily.lean (namespace renamed).
omit [T2Space Y] in
theorem iUnion_indexedSource :
    (⋃ i : ComponentIndex d, indexedSource d i) =
      {z : Disk | ∃ w : Disk, z ≠ w ∧ d z = d w} := by
  ext z
  constructor
  · intro hz
    obtain ⟨i, v, hv, rfl⟩ := mem_iUnion.mp hz
    exact ⟨v.1.2, v.property⟩
  · rintro ⟨w, hne, heq⟩
    let v : collisionPairs id d := ⟨(z, w), hne, heq⟩
    exact mem_iUnion.mpr ⟨ConnectedComponents.mk v, v, rfl, rfl⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.NormalCrossings.exists_indexed_proper_arcs, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/ArcFamily.lean:56-94, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this workspace's o308 session x0564, commit 0e93026,
--     Submission/Obl/hs_double_cover_embedded_disk_descent/ArcFamily.lean (namespace renamed).
/-- If there are no entirely interior double components, all source double
parameters form a finite disjoint family of proper embedded arcs. -/
theorem NormalCrossings.exists_indexed_proper_arcs
    (hn : NormalCrossings q ρ d) (hq : IsLocalHomeomorph q)
    (hd : GoodImmersion q ρ d)
    (hno : ¬ ∃ zw : collisionPairs id d,
      ∀ v ∈ connectedComponent zw, ‖(v.1.1 : ℂ)‖ < 1) :
    ∃ a : ComponentIndex d → C(unitInterval, Disk),
      (∀ i, Function.Injective (a i)) ∧
      (∀ i, Function.Injective (d.comp (a i))) ∧
      (∀ i t, ‖(a i t : ℂ)‖ = 1 ↔ t = 0 ∨ t = 1) ∧
      (∀ i, range (a i) = indexedSource d i) ∧
      (∀ i j, i ≠ j → Disjoint (range (a i)) (range (a j))) ∧
      (⋃ i, range (a i)) = {z : Disk | ∃ w : Disk, z ≠ w ∧ d z = d w} := by
  classical
  have hex (i : ComponentIndex d) : ∃ a : C(unitInterval, Disk),
      Function.Injective a ∧ Function.Injective (d.comp a) ∧
        (∀ t, ‖(a t : ℂ)‖ = 1 ↔ t = 0 ∨ t = 1) ∧
        range a = indexedSource d i := by
    obtain ⟨v, rfl⟩ := ConnectedComponents.surjective_coe i
    have hnot : ¬ ∀ w ∈ connectedComponent v, ‖(w.1.1 : ℂ)‖ < 1 :=
      fun h => hno ⟨v, h⟩
    push Not at hnot
    obtain ⟨w, hw, hnorm⟩ := hnot
    have hnorm' : ‖(w.1.1 : ℂ)‖ = 1 :=
      le_antisymm (mem_closedBall_zero_iff.mp w.1.1.property) hnorm
    obtain ⟨e⟩ := hn.component_interval hq hd v ⟨w, hw, hnorm'⟩
    refine ⟨componentFirstArc e, (paired_component_arcs hd v e).1,
      (paired_component_arcs hd v e).2.2.2.2, ?_, componentFirstArc_range e⟩
    intro t
    change ‖((e.symm t).1.1.1 : ℂ)‖ = 1 ↔ t = 0 ∨ t = 1
    simpa only [e.apply_symm_apply] using
      hn.component_interval_boundary_iff hq hd v e (e.symm t)
  choose a ha hai hb hr using hex
  refine ⟨a, ha, hai, hb, hr, ?_, ?_⟩
  · intro i j hij
    rw [hr i, hr j]
    exact indexedSource_disjoint hd hij
  · simpa only [hr] using (iUnion_indexedSource (d := d))

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction
end

end
