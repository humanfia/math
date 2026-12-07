import Mathlib
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery.O333.Basic
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery.O333.CrossingConnected
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery.O333.ImmersionCompact
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery.O333.OneManifold
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery.O333.SheetTopology

noncomputable section

section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery
open Set Topology

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.realCrossAxis, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/CrossingCurves.lean:12-25, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree, o308 session x0564 (branch x0564 of o308, commit e8eb59c),
--     Submission/Obl/hs_double_cover_embedded_disk_descent/CrossingCurves.lean.
/-- The unconstrained coordinate axis is a copy of the real line. -/
noncomputable def realCrossAxis : ℝ ≃ₜ crossAxis False where
  toFun t := ⟨((t : ℂ), 0), by simp [crossAxis]⟩
  invFun v := v.1.1.re
  left_inv t := by simp
  right_inv v := by
    apply Subtype.ext
    apply Prod.ext
    · apply Complex.ext
      · rfl
      · exact v.property.1.symm
    · exact v.property.2.1.symm
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.exists_open_real_of_piece, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/CrossingCurves.lean:27-42, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree, o308 session x0564 (branch x0564 of o308, commit e8eb59c),
--     Submission/Obl/hs_double_cover_embedded_disk_descent/CrossingCurves.lean.
/-- An open coordinate piece of a space supplies a real neighbourhood of each
of its points. -/
theorem exists_open_real_of_piece {Z : Type*} [TopologicalSpace Z]
    {P : Set Z} (hP : IsOpen P) {f : P → ℝ} (hf : IsOpenEmbedding f)
    (x : Z) (hx : x ∈ P) :
    ∃ U : Set Z, IsOpen U ∧ x ∈ U ∧ Nonempty (U ≃ₜ ℝ) := by
  have : Nonempty P := ⟨⟨x, hx⟩⟩
  letI : ChartedSpace ℝ P := hf.singletonChartedSpace
  obtain ⟨V, hV, hxV, ⟨e⟩⟩ :=
    OneManifold.exists_open_homeomorph_real (⟨x, hx⟩ : P)
  let F : V → Z := fun z => z.1.1
  have hF : IsEmbedding F := IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal
  refine ⟨Subtype.val '' V, hP.isOpenEmbedding_subtypeVal.isOpenMap V hV,
    ⟨⟨x, hx⟩, hxV, rfl⟩, ⟨?_⟩⟩
  have hrange : range F = Subtype.val '' V := by ext z; simp [F]
  exact (Homeomorph.setCongr hrange.symm).trans (hF.toHomeomorph.symm.trans e)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.exists_open_real_in_open, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/CrossingCurves.lean:44-69, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree, o308 session x0564 (branch x0564 of o308, commit e8eb59c),
--     Submission/Obl/hs_double_cover_embedded_disk_descent/CrossingCurves.lean.
/-- A real neighbourhood can be shrunk into any open subspace. -/
theorem exists_open_real_in_open {Z : Type*} [TopologicalSpace Z]
    {C : Set Z} (hC : IsOpen C) (x : C)
    (hx : ∃ U : Set Z, IsOpen U ∧ x.val ∈ U ∧ Nonempty (U ≃ₜ ℝ)) :
    ∃ U : Set C, IsOpen U ∧ x ∈ U ∧ Nonempty (U ≃ₜ ℝ) := by
  obtain ⟨U, hU, hxU, ⟨e⟩⟩ := hx
  let P : Set C := Subtype.val ⁻¹' U
  have hP : IsOpen P := hU.preimage continuous_subtype_val
  let f : P → U := fun z => ⟨z.1.1, z.2⟩
  have hf : IsOpenEmbedding f := by
    apply IsOpenEmbedding.of_continuous_injective_isOpenMap
    · exact (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
    · intro a b hab
      exact Subtype.ext (Subtype.ext (congrArg (fun y : U => (y : Z)) hab))
    · intro W hW
      have heq : f '' W = Subtype.val ⁻¹' (Subtype.val '' (Subtype.val '' W)) := by
        ext y
        constructor
        · rintro ⟨z, hz, rfl⟩
          exact ⟨z.1, ⟨z, hz, rfl⟩, rfl⟩
        · rintro ⟨z, ⟨w, hw, rfl⟩, hwy⟩
          exact ⟨w, hw, Subtype.ext hwy⟩
      rw [heq]
      exact (hC.isOpenEmbedding_subtypeVal.isOpenMap _
        (hP.isOpenEmbedding_subtypeVal.isOpenMap W hW)).preimage continuous_subtype_val
  exact exists_open_real_of_piece hP (e.isOpenEmbedding.comp hf) x hxU

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery
end

section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery
open Set Topology
variable {Y : Type*} [TopologicalSpace Y] [T2Space Y]
variable {q : Y → E} {ρ : E → ℝ} {d : C(Disk, Y)}

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.NormalCrossings.exists_open_real_at, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/CrossingCurves.lean:74-100, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree, o308 session x0564 (branch x0564 of o308, commit e8eb59c),
--     Submission/Obl/hs_double_cover_embedded_disk_descent/CrossingCurves.lean.
/-- A double point with interior parameters has a neighbourhood homeomorphic
to the real line in the ordered double-point locus. -/
theorem NormalCrossings.exists_open_real_at
    (hn : NormalCrossings q ρ d) (hq : IsLocalHomeomorph q)
    (hd : GoodImmersion q ρ d) (zw : collisionPairs id d)
    (hz : ‖(zw.1.1 : ℂ)‖ < 1) :
    ∃ W : Set (collisionPairs id d), IsOpen W ∧ zw ∈ W ∧ Nonempty (W ≃ₜ ℝ) := by
  obtain ⟨U, V, O, φ, hU, hV, hzU, hwV, hdis, hiU, hiV, hcover,
    hO, hzO, hqi, hsource, hzero, hφ, hφinv, hint, hbdry⟩ :=
    hn zw.1.1 zw.1.2 zw.2.1 zw.2.2
  have hSO : d '' U ∩ d '' V ⊆ O := by
    rintro _ ⟨⟨z, hz, rfl⟩, _⟩
    exact (show z ∈ d ⁻¹' O from hcover ▸ Or.inl hz)
  have hSC : ∀ y ∈ O, y ∈ d '' U ∩ d '' V ↔ φ (q y) ∈ crossAxis False := by
    intro y hy
    obtain ⟨h₁, h₂⟩ := hint hz y hy
    simp only [mem_inter_iff, h₁, h₂, crossAxis, mem_ofPred_eq, false_implies, and_true]
    exact and_comm
  let e := (crossingPatchHomeomorph hd hV hdis hcover hiU).trans
    (coordinateLocusHomeomorph hq hO hqi φ hsource hSO hSC)
  have hinc : IsOpenEmbedding (Set.inclusion (inter_subset_right :
      φ.target ∩ crossAxis False ⊆ crossAxis False)) := by
    apply IsOpenEmbedding.inclusion
    simpa only [Set.preimage_inter, Subtype.coe_preimage_self, inter_univ] using
      φ.open_target.preimage (continuous_subtype_val : Continuous ((↑) : crossAxis False → ℂ × ℝ))
  have hf := realCrossAxis.symm.isOpenEmbedding.comp (hinc.comp e.isOpenEmbedding)
  exact exists_open_real_of_piece (isOpen_crossingPatch hU hV) hf zw ⟨hzU, hwV⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.NormalCrossings.component_circle, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/CrossingCurves.lean:102-119, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree, o308 session x0564 (branch x0564 of o308, commit e8eb59c),
--     Submission/Obl/hs_double_cover_embedded_disk_descent/CrossingCurves.lean.
/-- A component containing no boundary parameters is a circle. -/
theorem NormalCrossings.component_circle
    (hn : NormalCrossings q ρ d) (hq : IsLocalHomeomorph q)
    (hd : GoodImmersion q ρ d) (zw : collisionPairs id d)
    (hint : ∀ v ∈ connectedComponent zw, ‖(v.1.1 : ℂ)‖ < 1) :
    Nonempty (connectedComponent zw ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
  have : CompactSpace (collisionPairs id d) :=
    isCompact_iff_compactSpace.mp hd.2.2.isCompact_collisionPairs
  have : LocallyConnectedSpace (collisionPairs id d) :=
    hn.locallyConnected_collisionPairs hq hd
  have : CompactSpace (connectedComponent zw) :=
    isCompact_iff_compactSpace.mp isClosed_connectedComponent.isCompact
  have : ConnectedSpace (connectedComponent zw) :=
    isConnected_iff_connectedSpace.mp isConnected_connectedComponent
  apply OneManifold.nonempty_homeomorph_sphere_of_locally_real
  intro v
  exact exists_open_real_in_open isOpen_connectedComponent v
    (hn.exists_open_real_at hq hd v (hint v v.property))

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery
end
end
